-- Nondegeneracy of each moving contact in any smooth immersed atlas of the measured surface.
import Crossings.MovingProfileCoordinates
import Crossings.RegularManifold
import Crossings.ChartInvariance

noncomputable section
namespace Crossings.MovingProfileOrdinary
open Real Set Filter Metric MovingProfileGeometry MovingProfilePower MovingProfileHessian
open MovingProfileCoordinates OrdinaryLocus OrdinaryPower RegularManifold
open scoped Topology InnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private theorem lift_ordinary {ι : Type*} [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    (P : U →L[ℝ] Z) {k sign : ℝ} {v : U} (sgn : sign^2=1) (pos : 0<level k (‖v‖^2))
    (atlas : EmbeddedAtlas U (surface k P) ι) (p : surface k P) (eqp : p.val=sheet P k sign v)
    (c : Space U Z) (r : ℝ) (minimum : IsLocalMin (fun u => dist (sheet P k sign u) c^2) v)
    (positive : ∀ w : U, w≠0 → 0<fderiv ℝ (fderiv ℝ (fun u => dist (sheet P k sign u) c^2)) v w w) :
    Ordinary atlas.chart (c,r) p := by
  obtain ⟨i,hi⟩ := atlas.cover p
  let e := atlas.chart i
  let z := e.symm p
  let φ (w : U) : Space U Z := e w
  let τ := (param U Z) ∘ φ
  let f (u : U) := dist (sheet P k sign u) c^2
  have hv : φ z=sheet P k sign v := (congrArg Subtype.val (e.right_inv hi)).trans eqp
  have hτ : τ z=v := by change param U Z (φ z)=v; rw [hv]; exact param_site _ _ _
  have hz : z∈e.source := e.map_target hi
  have sm : ContDiffAt ℝ 2 φ z := (atlas.smooth i z hz).contDiffAt (e.open_source.mem_nhds hz)
  have tm : ContDiffAt ℝ 2 τ z := (param U Z).contDiff.contDiffAt.comp z sm
  have ons : ∀ᶠ y in 𝓝 z, φ y∈surface k P := .of_forall (fun y => (e y).property)
  have dt := sm.differentiableAt (by norm_num)
  have fact := factor P sgn pos sm.continuousAt hv ons
  have inj := param_deriv_injective P sgn pos dt hv ons (atlas.immersion i z hz)
  have sf : ContDiffAt ℝ 2 f (τ z) := by
    rw [hτ]
    have sheet2 : ContDiffAt ℝ 2 (sheet P k sign) v := (sheet_smooth P k sign v pos).of_le (by simp)
    simpa only [f,dist_eq_norm] using (sheet2.sub (contDiffAt_const (c:=c))).norm_sq ℝ
  have crit : fderiv ℝ f (τ z)=0 := hτ ▸ minimum.fderiv_eq_zero
  have changePower : (fun y => chartPower φ ((c,r),y)) =ᶠ[𝓝 z] (fun y => (f ∘ τ) y-r^2) := by
    filter_upwards [fact] with y hy
    change ‖φ y-c‖^2-r^2 = dist (sheet P k sign (τ y)) c^2-r^2
    rw [dist_eq_norm,hy]
    rfl
  have diffEq := (changePower.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
  have subeq : fderiv ℝ (fun y => (f ∘ τ) y-r^2)=fderiv ℝ (f ∘ τ) :=
    funext (fun _ => fderiv_sub_const _)
  rw [subeq] at diffEq
  refine ⟨i,hi,?_⟩
  intro h hh
  change 0<curvature (chartPower φ) ((c,r),z) (0,h)
  rw [←ChartInvariance.fibre_curvature (chartPower_contDiffAt (c,r) z sm)]
  unfold curvature
  rw [diffEq,ChartInvariance.hessian_comp_at_critical sf tm crit,hτ]
  apply positive
  intro nh
  have zero : h=0 := inj ((show fderiv ℝ τ z h=0 from nh).trans (map_zero _).symm)
  simp [zero] at hh

omit [InnerProductSpace ℝ U] in
private theorem near_sheet {v : U} {k sign : ℝ} (sgn : sign^2=1) (pos : 0<level k (‖v‖^2)) :
    ∀ᶠ u in 𝓝 v, (sign*sqrt (level k (‖u‖^2)))^2=level k (‖u‖^2) := by
  have cont : ContinuousAt (fun u : U => level k (‖u‖^2)) v := by unfold level; fun_prop
  filter_upwards [cont.eventually (Ioi_mem_nhds pos)] with u hu
  rw [mul_pow,sgn,sq_sqrt (le_of_lt hu),one_mul]

theorem projected {ι : Type*} [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    (P : U →L[ℝ] Z) {k sign : ℝ} {v : U} (sgn : sign^2=1) (k0 : 0≤k) (k1 : k≤1)
    (vs : ‖v‖^2≤5/256) (ip : ∀ u, ⟪P u,P v⟫_ℝ=⟪u,v⟫_ℝ)
    (atlas : EmbeddedAtlas U (surface k P) ι) (p : surface k P) (eqp : p.val=sheet P k sign v)
    (r : ℝ) : Ordinary atlas.chart (center (Z:=Z) (slope k (‖v‖^2)) v,r) p := by
  have pos := MovingProfileContacts.pole_pos k1 vs
  have nrm := ip v
  simp only [real_inner_self_eq_norm_sq] at nrm
  have ev := near_sheet sgn pos
  apply lift_ordinary P sgn pos atlas p eqp _ r
  · filter_upwards [ev] with u hu
    by_cases same : u=v
    · simp [same]
    have g := power_lower P k0 k1 vs ev.self_of_nhds hu nrm (ip u) same
    change _ ≤ dist (site P (sign*√(level k (‖u‖^2))) u) _ ^2
    dsimp only at g
    dsimp only [sheet]; nlinarith [sq_nonneg ‖u-v‖]
  · intro w ne
    exact lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr ne)))
      (MovingProfileHessian.projected sgn P k0 k1 vs ip w)

theorem flat {ι : Type*} [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    {sign : ℝ} {v : U} (sgn : sign^2=1) (vs : ‖v‖^2≤5/256)
    (atlas : EmbeddedAtlas U (surface 0 (0:U →L[ℝ] Z)) ι) (p : surface 0 (0:U →L[ℝ] Z))
    (eqp : p.val=sheet (0:U →L[ℝ] Z) 0 sign v) (r : ℝ) :
    Ordinary atlas.chart (center (Z:=Z) 3 v,r) p := by
  have pos := MovingProfileContacts.pole_pos (k:=0) (by norm_num) vs
  have ev := near_sheet sgn pos
  apply lift_ordinary (0:U →L[ℝ] Z) sgn pos atlas p eqp _ r
  · filter_upwards [ev] with u hu
    have g := flat_power (Z:=Z) (by simpa [level] using ev.self_of_nhds) (by simpa [level] using hu)
    simp only [sheet,level,zero_mul,zero_div,sub_zero]; dsimp only at g
    nlinarith [sq_nonneg ‖u-v‖]
  · intro w ne
    exact lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr ne)))
      (MovingProfileHessian.flat (Z:=Z) sgn vs w)

end Crossings.MovingProfileOrdinary
