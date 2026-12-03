-- Ordinary curvature of both sheets along the experimental query.
import Crossings.MovingProfileContacts
import Crossings.MinimumJetWitness

noncomputable section
namespace Crossings.MovingProfileHessian
open Set Filter Metric Real MovingProfilePower MovingProfileGeometry
open scoped Topology InnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem hessian_of_growth {f : U → ℝ} {q : U} {c : ℝ} (smooth : ContDiffAt ℝ 2 f q)
    (growth : ∀ᶠ u in 𝓝 q, c*‖u-q‖^2 ≤ f u-f q) (h : U) :
    2*c*‖h‖^2 ≤ fderiv ℝ (fderiv ℝ f) q h h := by
  let l (t : ℝ) := q+t • h
  have ld : ContDiff ℝ 2 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have l0 : l 0=q := by simp [l]
  have t : Tendsto l (𝓝 0) (𝓝 q) := l0 ▸ ld.continuous.continuousAt.tendsto
  have sf : ContDiffAt ℝ 2 (fun t => f (l t)) 0 := (l0.symm ▸ smooth).comp 0 ld.contDiffAt
  let b := c*‖h‖^2
  have sq : ContDiffAt ℝ 2 (fun t : ℝ => b*t^2) 0 := by fun_prop
  have min' : IsLocalMin (fun t => f (l t)-b*t^2) 0 := by
    filter_upwards [t.eventually growth] with x hx
    change _ ≤ f (l x)-b*x^2
    simp only [l0,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,sub_zero]
    simp only [l,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hx
    dsimp [b]
    linarith
  have hq := MinimumJetWitness.scalar_second_nonneg (sf.sub sq) min'
  rw [iteratedDeriv_fun_sub sf sq,iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero] at hq
  have jd : iteratedDeriv 2 (fun t => f (l t)) 0 = fderiv ℝ (fderiv ℝ f) q h h := by
    simpa [l,iteratedFDeriv_two_apply] using MinimumJet.deriv_on_line h (n:=2) smooth le_rfl
  rw [jd] at hq
  norm_num [Nat.factorial,b] at hq
  linarith

def sheet (P : U →L[ℝ] Z) (k sign : ℝ) (u : U) := site P (sign*sqrt (level k (‖u‖^2))) u

omit [InnerProductSpace ℝ U] in
private theorem sheet_sq {v : U} {k sign : ℝ} (s : sign^2=1) (pos : 0<level k (‖v‖^2)) :
    ∀ᶠ u in 𝓝 v, (sign*sqrt (level k (‖u‖^2)))^2=level k (‖u‖^2) := by
  have cont : ContinuousAt (fun u : U => level k (‖u‖^2)) v := by unfold level; fun_prop
  filter_upwards [cont.eventually (Ioi_mem_nhds pos)] with u hu
  rw [mul_pow,s,sq_sqrt (le_of_lt hu),one_mul]

private theorem smooth_distance (P : U →L[ℝ] Z) (k sign b : ℝ) (v : U)
    (sgn : sign^2=1) (pos : 0<level k (‖v‖^2)) :
    ContDiffAt ℝ 2 (fun u => dist (sheet P k sign u) (center (Z:=Z) b v)^2) v := by
  let c := center (Z:=Z) b v
  let poly := fun u : U => level k (‖u‖^2)+4*‖u‖^2+level k (‖u‖^2)*‖P u‖^2-
    2*(b*⟪u,v⟫_ℝ)+‖c‖^2
  have sm : ContDiff ℝ 2 poly := by
    have ns : ContDiff ℝ 2 (fun u : U => ‖u‖^2) := contDiff_id.norm_sq ℝ
    have ps : ContDiff ℝ 2 (fun u : U => ‖P u‖^2) := P.contDiff.norm_sq ℝ
    have ips : ContDiff ℝ 2 (fun u : U => ⟪u,v⟫_ℝ) := contDiff_id.inner ℝ contDiff_const
    have lv : ContDiff ℝ 2 (fun u : U => level k (‖u‖^2)) :=
      (contDiff_const.sub ns).sub ((contDiff_const.mul (ns.pow 2)).div_const 2)
    exact (((lv.add (contDiff_const.mul ns)).add (lv.mul ps)).sub
      (contDiff_const.mul (contDiff_const.mul ips))).add contDiff_const
  apply sm.contDiffAt.congr_of_eventuallyEq
  filter_upwards [sheet_sq sgn pos] with u hu
  simp only [dist_eq_norm,norm_sub_sq_real,sheet,site_sq,center_dot,hu,poly,c]

theorem projected {k sign : ℝ} (sgn : sign^2=1) (P : U →L[ℝ] Z) {v : U}
    (k0 : 0≤k) (k1 : k≤1) (vs : ‖v‖^2≤5/256)
    (ip : ∀ u, ⟪P u,P v⟫_ℝ=⟪u,v⟫_ℝ) (h : U) :
    let c := center (Z:=Z) (slope k (‖v‖^2)) v
    let f := fun u => dist (sheet P k sign u) c^2
    (3/5:ℝ)*‖h‖^2 ≤ fderiv ℝ (fderiv ℝ f) v h h := by
  have pos := MovingProfileContacts.pole_pos k1 vs
  have normv := ip v
  simp only [real_inner_self_eq_norm_sq] at normv
  have ev := sheet_sq sgn pos
  have pole := ev.self_of_nhds
  apply le_trans (b := 2*(3/10)*‖h‖^2) (by norm_num)
  apply hessian_of_growth (smooth_distance _ _ _ _ _ sgn pos)
  filter_upwards [ev] with u hu
  by_cases eq : u=v
  · simp [eq]
  · exact (power_lower P k0 k1 vs pole hu normv (ip u) eq).le

theorem flat {sign : ℝ} (sgn : sign^2=1) {v : U} (vs : ‖v‖^2≤5/256) (h : U) :
    let P : U →L[ℝ] Z := 0
    let c := center (Z:=Z) 3 v
    let f := fun u => dist (sheet P 0 sign u) c^2
    6*‖h‖^2 ≤ fderiv ℝ (fderiv ℝ f) v h h := by
  have pos := MovingProfileContacts.pole_pos (k:=0) (by norm_num) vs
  have ev := sheet_sq sgn pos
  have pole := ev.self_of_nhds
  apply le_trans (b := 2*3*‖h‖^2) (by norm_num)
  apply hessian_of_growth (smooth_distance _ _ _ _ _ sgn pos)
  filter_upwards [ev] with u hu
  exact (flat_power (Z:=Z) (by simpa [level] using pole) (by simpa [level] using hu)).ge

end Crossings.MovingProfileHessian
