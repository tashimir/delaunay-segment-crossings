-- Quadratic growth of squared distance in the ambient metric implies ordinary contact.
import Crossings.EmbeddedMinima
import Crossings.RegularManifold
import Crossings.MinimumJetWitness

noncomputable section

namespace Crossings.SoCG.TransverseCellCount

open Set Filter Metric Crossings.ChartMass Crossings.OrdinaryPower Crossings.OrdinaryLocus
open Crossings.RegularManifold
open scoped Topology ContDiff

variable {D E ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Set E}

theorem ordinary_of_ambient_growth (atlas : EmbeddedAtlas D V ι) (b : E × ℝ) (p : V)
    {η : ℝ} (hη : 0 < η)
    (growth : ∀ᶠ q : V in 𝓝 p, η * ‖(q : E) - (p : E)‖^2 ≤
      dist (q:E) b.1 ^ 2 - dist (p:E) b.1 ^ 2) : Ordinary atlas.chart b p := by
  obtain ⟨i,hi⟩ := atlas.cover p
  let e := atlas.chart i
  let z := e.symm p
  have hp : p ∈ e.target := hi
  have hz : z ∈ e.source := e.map_target hp
  have sm : ContDiffAt ℝ 2 (fun x => (e x:E)) z :=
    (atlas.smooth i).contDiffAt (e.open_source.mem_nhds hz)
  obtain ⟨k,hk,he,hsub⟩ := regular_parametrization_chart e p hp
    (sm.of_le (by norm_num)) (atlas.immersion i z hz)
  let u := k.parametrization
  have ueq (x : D) : u x = e x := congrFun he x
  have uinv : u.symm p = z := by
    have hh := e.left_inv (hsub (u.map_target hk))
    rw [← ueq, u.right_inv hk] at hh
    exact hh.symm
  have uz : z ∈ u.source := uinv ▸ u.map_target hk
  let J : ℝ := (k.inverseConstant : ℝ) + 1
  have hJ : 0 < J := by dsimp [J]; positivity
  let c := η / J^2
  have ch : 0 < c := div_pos hη (sq_pos_of_pos hJ)
  let f := fun x : D => chartPower (fun y => (e y:E)) (b,x)
  have fs : ContDiffAt ℝ 2 f z := by
    change ContDiffAt ℝ 2 (fun x => ‖(e x:E) - b.1‖^2 - b.2^2) z
    exact ((sm.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const
  refine ⟨i,hp,?_⟩
  intro v hv
  let l := fun t : ℝ => z + t • v
  have sl : ContDiff ℝ 2 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have l0 : l 0 = z := by simp [l]
  have lim : Tendsto l (𝓝 0) (𝓝 z) := l0 ▸ sl.continuous.continuousAt.tendsto
  have ul : Tendsto (fun t => u (l t)) (𝓝 0) (𝓝 p) := by
    have h := (u.continuousAt uz).tendsto.comp lim
    simpa only [Function.comp_def,ueq,e.right_inv hp,z] using h
  have p0 : e z = p := e.right_inv hp
  let F := f ∘ l
  have sf : ContDiffAt ℝ 2 F 0 := (l0.symm ▸ fs).comp 0 sl.contDiffAt
  let g := fun t : ℝ => c * t^2
  have sg : ContDiffAt ℝ 2 g 0 := contDiffAt_const.mul (contDiffAt_id.pow 2)
  have hm : IsLocalMin (F - g) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), F 0 - g 0 ≤ F t - g t
    filter_upwards [lim.eventually (u.open_source.mem_nhds uz),ul.eventually growth] with t ht h
    have hh := k.backward.dist_le_mul (u (l t)) (u.map_source ht) p hk
    change dist (u.symm (u (l t))) (u.symm p) ≤ _ at hh
    rw [u.left_inv ht,uinv] at hh
    have hh' : |t| ≤ J * dist (u (l t)) p := by
      have left : dist (l t) z = |t| := by simp [l,dist_eq_norm,norm_smul,hv,Real.norm_eq_abs]
      rw [left] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) dist_nonneg)
    have sq : t^2 ≤ (J * dist (u (l t)) p)^2 := by
      have aux := (sq_le_sq₀ (abs_nonneg t) (mul_nonneg hJ.le dist_nonneg)).2 hh'
      simpa only [sq_abs] using aux
    have bound : c*t^2 ≤ η * (dist (u (l t)) p)^2 := by
      dsimp [c]
      rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hJ)]
      nlinarith [mul_nonneg hη.le (sub_nonneg.mpr sq)]
    rw [ueq] at bound h
    change f (l 0) - c * 0^2 ≤ f (l t) - c * t^2
    simp only [l0,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,sub_zero,f,chartPower,p0]
    rw [dist_eq_norm,dist_eq_norm] at h
    change c*t^2 ≤ η*(dist (e (l t):E) (p:E))^2 at bound
    rw [dist_eq_norm] at bound
    linarith
  have fin := Crossings.MinimumJetWitness.scalar_second_nonneg (sf.sub sg) hm
  rw [iteratedDeriv_fun_sub sf sg] at fin
  have dg : iteratedDeriv 2 g 0 = 2*c := by
    dsimp [g]
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
    norm_num
    ring
  rw [dg] at fin
  change 0 ≤ iteratedDeriv 2 (fun t : ℝ => f (z + t • v)) 0 - 2*c at fin
  rw [Crossings.MinimumJet.deriv_on_line v fs le_rfl,iteratedFDeriv_two_apply] at fin
  rw [← Crossings.ChartInvariance.fibre_curvature (chartPower_contDiffAt b z sm)]
  change 0 < fderiv ℝ (fderiv ℝ f) z v v
  linarith

end Crossings.SoCG.TransverseCellCount
