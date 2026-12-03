-- Third-order constraints at a minimum of the squared-distance gap.
import Crossings.CircleGeometry
import Crossings.OrdinaryLocus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section

namespace Crossings.MinimumJet

open Set Filter Metric Crossings.CircleGeometry
open scoped Topology ContDiff

theorem scalar_third_zero {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x)
    (hmin : IsLocalMin f x) (h2 : iteratedDeriv 2 f x = 0) :
    iteratedDeriv 3 f x = 0 := by
  let g : ℝ → ℝ := fun z => -f x + f z
  have hg : ContDiffAt ℝ 3 g x := contDiffAt_const.add hf
  obtain ⟨r,hr,hG⟩ := Metric.mem_nhds_iff.mp (hg.eventually (by norm_num))
  have hs : ContDiffOn ℝ 3 g (ball x r) := fun z hz => (show ContDiffAt ℝ 3 g z from hG hz).contDiffWithinAt
  have he (k : ℕ) (hk : 0 < k) : iteratedDeriv k g x = iteratedDeriv k f x :=
    iteratedDeriv_const_add hk _
  have hz : ∀ j < 3, iteratedDeriv j g x = 0 := by
    intro j hj
    interval_cases j
    · simp [g]
    · rw [he 1 (by decide),iteratedDeriv_one]
      exact hmin.deriv_eq_zero
    · exact (he 2 (by decide)).trans h2
  by_contra h3
  have hn : {z : ℝ | f x ≤ f z} ∈ 𝓝 x := hmin
  obtain ⟨w,hw,hwg⟩ := (cubic_crosses isOpen_ball (convex_ball _ _)
    (mem_ball_self hr) hs hz (fun h => h3 ((he 3 (by decide)).symm.trans h)) hn).2
  change f x ≤ f w at hw
  change -f x + f w < 0 at hwg
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem deriv_on_line {f : E → ℝ} {x : E} (v : E) {k n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hk : k ≤ n) :
    iteratedDeriv k (fun t : ℝ => f (x+t • v)) 0 =
      iteratedFDeriv ℝ k f x (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g := fun z : E => f (x+z)
  have hg : ContDiffAt ℝ n g 0 := by
    have hfx : ContDiffAt ℝ n f (x+(0:E)) := by simpa using hf
    exact hfx.comp 0 (contDiffAt_const.add contDiffAt_id)
  obtain ⟨r,hr,hG⟩ := Metric.mem_nhds_iff.mp (hg.eventually (by simp))
  let U := ball (0:E) r
  have ho : IsOpen U := isOpen_ball
  have hp : IsOpen (L ⁻¹' U) := ho.preimage L.continuous
  have hL : L 0 ∈ U := by simpa [U] using hr
  have hs : ContDiffOn ℝ n g U := fun z hz => (show ContDiffAt ℝ n g z from hG hz).contDiffWithinAt
  have H := L.iteratedFDerivWithin_comp_right hs ho.uniqueDiffOn hp.uniqueDiffOn hL
    (i := k) (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k hp hL,iteratedFDerivWithin_of_isOpen k ho hL] at H
  change iteratedDeriv k (g ∘ L) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,H]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,L,g,iteratedFDeriv_comp_add_left]

theorem third_zero {f : E → ℝ} {x v : E} (hf : ContDiffAt ℝ 3 f x)
    (hmin : IsLocalMin f x) (hz : fderiv ℝ (fderiv ℝ f) x v v = 0) :
    iteratedFDeriv ℝ 3 f x (fun _ => v) = 0 := by
  let l := fun t : ℝ => x+t • v
  have hl : ContDiff ℝ 3 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hlz : l 0 = x := by simp [l]
  have hs : ContDiffAt ℝ 3 (f ∘ l) 0 := (hlz.symm ▸ hf).comp 0 hl.contDiffAt
  have hm : IsLocalMin (f ∘ l) 0 := by
    have H : Tendsto l (𝓝 0) (𝓝 x) := hlz ▸ hl.continuous.continuousAt.tendsto
    change ∀ᶠ t in 𝓝 0, f (l 0) ≤ f (l t)
    rw [hlz]
    exact H.eventually hmin
  have h2 : iteratedDeriv 2 (f ∘ l) 0 = 0 := by
    rw [show iteratedDeriv 2 (f ∘ l) 0 = _ from deriv_on_line v (n := 3) hf (by decide)]
    simpa [iteratedFDeriv_two_apply] using hz
  rw [← deriv_on_line v (n := 3) hf (by decide)]
  exact scalar_third_zero hs hm h2

open Crossings.OrdinaryPower Crossings.SphereSupport Crossings.SupportSlopes

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {V : Set F}

theorem supporting_contact {φ : E → F} {x v : E} (B : F × ℝ)
    (hs : IsSupport V height (powerPlane B.1 (B.2^2))) (hV : ∀ᶠ z in 𝓝 x, φ z ∈ V)
    (ht : chartPower φ (B,x) = 0) (hφ : ContDiffAt ℝ 3 φ x)
    (hv : fderiv ℝ (fderiv ℝ (fun z => chartPower φ (B,z))) x v = 0) :
    fderiv ℝ (fun z => chartPower φ (B,z)) x = 0 ∧
      iteratedFDeriv ℝ 3 (fun z => chartPower φ (B,z)) x (fun _ => v) = 0 := by
  have hm : IsLocalMin (fun z => chartPower φ (B,z)) x := by
    filter_upwards [hV] with z hz
    rw [ht]
    change 0 ≤ ‖φ z-B.1‖^2-B.2^2
    rw [← gap_eq_power]
    exact sub_nonneg.mpr (hs _ hz)
  have hf : ContDiffAt ℝ 3 (fun z => chartPower φ (B,z)) x := by
    change ContDiffAt ℝ 3 (fun z => ‖φ z-B.1‖^2-B.2^2) x
    exact ((hφ.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const
  exact ⟨hm.fderiv_eq_zero,third_zero hf hm (by simp [hv])⟩

end Crossings.MinimumJet
