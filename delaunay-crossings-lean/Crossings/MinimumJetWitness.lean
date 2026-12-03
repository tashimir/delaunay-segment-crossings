-- A supporting contact failing ordinary curvature yields a unit vector in the Hessian kernel on which the third-order differential vanishes.
import Crossings.MinimumJet
import Crossings.ChartInvariance
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

namespace Crossings.MinimumJetWitness

open Set Filter Metric Crossings.MinimumJet Crossings.OrdinaryPower Crossings.FiniteContacts
open Crossings.OrdinaryLocus Crossings.SphereSupport Crossings.SupportSlopes
open scoped Topology ContDiff

theorem scalar_second_nonneg {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMin f x) : 0 ≤ iteratedDeriv 2 f x := by
  obtain ⟨r,hr,hG⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by norm_num))
  let U := ball x r
  have hU : IsOpen U := isOpen_ball
  have hx : x ∈ U := mem_ball_self hr
  have hs : ContDiffOn ℝ 2 f U := fun z hz => (show ContDiffAt ℝ 2 f z from hG hz).contDiffWithinAt
  let c := iteratedDeriv 2 f x / 2
  have hpoly (z : ℝ) : taylorWithinEval f 2 U x z = f x + (z-x)^2*c := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ,iteratedDerivWithin_of_isOpen hU hx,hm.deriv_eq_zero,c]
    ring
  have hO := taylor_isLittleO (convex_ball x r) hx hs
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hO
  have hlim := hO.tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have hc : Tendsto (fun z => (f z-f x)/(z-x)^2) (𝓝[≠] x) (𝓝 c) := by
    have H := hlim.add (tendsto_const_nhds (x := c))
    rw [zero_add] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (f z-taylorWithinEval f 2 U x z)/(z-x)^2+c = _
    rw [hpoly]
    field_simp [sub_ne_zero.mpr (show z ≠ x from hz)]
    ring
  have hm' : ∀ᶠ z in 𝓝[≠] x, f x ≤ f z := (show ∀ᶠ z in 𝓝 x, f x ≤ f z from hm).filter_mono nhdsWithin_le_nhds
  have Hpos : ∀ᶠ z in 𝓝[≠] x, 0 ≤ (f z-f x)/(z-x)^2 := hm'.mono fun z hz => div_nonneg (sub_nonneg.mpr hz) (sq_nonneg _)
  have hpos : 0 ≤ c := ge_of_tendsto hc Hpos
  dsimp [c] at hpos
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quadratic_nonneg {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMin f x) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let l := fun t : ℝ => x+t • v
  have hl : ContDiff ℝ 2 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hlz : l 0 = x := by simp [l]
  have H : Tendsto l (𝓝 0) (𝓝 x) := hlz ▸ hl.continuous.continuousAt.tendsto
  have hm' : IsLocalMin (f ∘ l) 0 := by
    change ∀ᶠ t in 𝓝 0, f (l 0) ≤ f (l t)
    rw [hlz]
    exact H.eventually hm
  have h := scalar_second_nonneg ((hlz.symm ▸ hf).comp 0 hl.contDiffAt) hm'
  change 0 ≤ iteratedDeriv 2 (fun t : ℝ => f (x+t • v)) 0 at h
  simpa [deriv_on_line v (n := 2) hf le_rfl,iteratedFDeriv_two_apply] using h

theorem kernel_of_isotropic {f : E → ℝ} {x v : E} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMin f x) (hv : fderiv ℝ (fderiv ℝ f) x v v = 0) :
    fderiv ℝ (fderiv ℝ f) x v = 0 := by
  let B := fderiv ℝ (fderiv ℝ f) x
  apply ContinuousLinearMap.ext
  intro w
  have hw : B w v = B v w := (hf.isSymmSndFDerivAt (by norm_num)).eq w v
  have hq (t : ℝ) : 0 ≤ B w w*(t*t)+(2*B v w)*t+0 := by
    have h : 0 ≤ B (v+t • w) (v+t • w) := quadratic_nonneg hf hm _
    have hv' : B v v = 0 := hv
    simp only [map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul,hv',hw] at h
    linarith
  have h := discrim_le_zero hq
  change B v w = 0
  simp [discrim] at h
  nlinarith [sq_nonneg (B v w)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {V : Set F}

theorem nonordinary_witness (e : OpenPartialHomeomorph E V) (B : F × ℝ) (p : V)
    (hp : p ∈ e.target) (touch : (p:F) ∈ ballContacts V B)
    (supp : IsSupport V height (powerPlane B.1 (B.2^2)))
    (smooth : ContDiffAt ℝ 3 (fun x => (e x:F)) (e.symm p))
    (bad : ¬ ChartOrdinary e B p) :
    let f := fun x => chartPower (fun z => (e z:F)) (B,x)
    let a := e.symm p
    fderiv ℝ f a = 0 ∧ ∃ v : E, ‖v‖ = 1 ∧ fderiv ℝ (fderiv ℝ f) a v = 0 ∧
      iteratedFDeriv ℝ 3 f a (fun _ => v) = 0 := by
  let φ := fun z : E => (e z:F)
  let f := fun x : E => chartPower φ (B,x)
  let a := e.symm p
  have h0 : f a = 0 := by
    change chartPower id (B,(e (e.symm p):F)) = 0
    rw [e.right_inv hp]
    exact (mem_ballContacts.mp touch).2
  have hm : IsLocalMin f a := by
    apply Filter.Eventually.of_forall
    intro z
    rw [h0]
    change 0 ≤ ‖(e z:F)-B.1‖^2-B.2^2
    rw [← gap_eq_power]
    exact sub_nonneg.mpr (supp _ (e z).2)
  have hf : ContDiffAt ℝ 3 f a := by
    change ContDiffAt ℝ 3 (fun z => ‖(e z:F)-B.1‖^2-B.2^2) (e.symm p)
    exact ((smooth.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const
  have hφ : ContDiffAt ℝ 2 φ a := smooth.of_le (by norm_num)
  have hf2 : ContDiffAt ℝ 2 f a := hf.of_le (by norm_num)
  have hn : ¬ ∀ v : E, ‖v‖=1 → 0 < curvature f a v := by
    intro h
    apply bad
    refine ⟨hp,fun v hv => ?_⟩
    rw [← Crossings.ChartInvariance.fibre_curvature (chartPower_contDiffAt B a hφ)]
    exact h v hv
  push Not at hn
  obtain ⟨v,hu,hv⟩ := hn
  have hz : fderiv ℝ (fderiv ℝ f) a v v = 0 := le_antisymm hv (quadratic_nonneg hf2 hm v)
  exact ⟨hm.fderiv_eq_zero,v,hu,kernel_of_isotropic hf2 hm hz,third_zero hf hm hz⟩

end Crossings.MinimumJetWitness
