-- The three physical screw arcs yield local smooth radius and slope functions on the angular plane.
import Crossings.HelicalPolarCoordinates

noncomputable section
namespace Crossings.HelicalPolarCharts
open Real Set Filter CircleGeometry HelicalContact HelicalAngularCharts
open scoped Topology ContDiff

private theorem projected_origin (i : Fin 3) : axial i (projected (helix i 0))=2 ∧
    transverse i (projected (helix i 0))=0 := by
  rw [base_projections]
  fin_cases i <;> norm_num [axial,transverse]

theorem angle_zero (i : Fin 3) : angle i 0=0 := by
  rw [← phase_projected]
  simp [phase,(projected_origin i).2]

theorem angle_smooth {n : WithTop ℕ∞} (i : Fin 3) : ContDiffAt ℝ n (angle i) 0 := by
  have hp : axial i (projected (helix i 0))≠0 := by rw [(projected_origin i).1]; norm_num
  have cp := projected_smooth (n:=n) i
  exact contDiff_arctan.contDiffAt.comp 0
    (((transverse_smooth i).comp cp).contDiffAt.div ((axial_smooth i).comp cp).contDiffAt hp)

private theorem inverse_exists (i : Fin 3) :
    ∃ v : ℝ → ℝ, v 0=0 ∧ ContDiffAt ℝ ω v 0 ∧
    (∀ᶠ u in 𝓝 0, v (angle i u)=u) ∧ (∀ᶠ x in 𝓝 0, angle i (v x)=x) := by
  have hz := angle_zero i
  have hs := angle_smooth (n:=ω) i
  have pos : 0<√(2:ℝ)/2 := by positivity
  let e : ℝ ≃L[ℝ] ℝ := .unitsEquivAut ℝ (.mk0 _ pos.ne')
  have hd : HasFDerivAt (angle i) (e : ℝ→L[ℝ]ℝ) 0 := angle_derivative i
  let v := hs.localInverse hd (by simp)
  have smooth : ContDiffAt ℝ ω v 0 := hz ▸ hs.to_localInverse hd (by simp)
  have orig : v 0=0 := by simpa only [hz] using hs.localInverse_apply_image hd (by simp)
  exact ⟨v,orig,smooth,(hs.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse,
    hz ▸ (hs.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse⟩

private def inverse (i : Fin 3) := (inverse_exists i).choose

def parameter (i : Fin 3) (q : ℝ × ℝ) := inverse i (phase i q)

theorem parameter_zero (i : Fin 3) : parameter i (pole i)=0 := by
  simpa only [parameter,inverse,phase_zero] using (inverse_exists i).choose_spec.1

private theorem parameter_analytic (i : Fin 3) : ContDiffAt ℝ ω (parameter i) (pole i) := by
  apply ContDiffAt.comp _ _ (phase_smooth i)
  simpa only [inverse,phase_zero] using (inverse_exists i).choose_spec.2.1

theorem parameter_continuousAt (i : Fin 3) : ContinuousAt (parameter i) (pole i) :=
  (parameter_analytic i).continuousAt

private theorem parameter_tendsto (i : Fin 3) : Tendsto (parameter i) (𝓝 (pole i)) (𝓝 0) :=
  parameter_zero i ▸ (parameter_continuousAt i).tendsto

private theorem direction_tendsto (i : Fin 3) : Tendsto (direction i) (𝓝 0) (𝓝 (pole i)) :=
  direction_zero i ▸ (direction_continuousAt i).tendsto

theorem recover_local (i : Fin 3) : ∀ᶠ u in 𝓝 0, parameter i (direction i u)=u := by
  filter_upwards [projected_pos i,(inverse_exists i).choose_spec.2.2.1] with u hp hu
  simpa only [parameter,direction,phase_normalized i hp,phase_projected,inverse] using hu

private theorem axial_pos (i : Fin 3) : ∀ᶠ q in 𝓝 (pole i), 0<axial i q :=
  (axial_smooth (n:=∞) i).continuous.continuousAt.eventually
    (lt_mem_nhds (show 0<axial i (pole i) by rw [(pole_data i).2.1]; norm_num))

private theorem direction_parameter (i : Fin 3) :
    ∀ᶠ q in 𝓝 (pole i), unit q → direction i (parameter i q)=q := by
  have tend := parameter_tendsto i
  have phaseT : Tendsto (phase i) (𝓝 (pole i)) (𝓝 0) :=
    phase_zero i ▸ (phase_smooth (n:=∞) i).continuousAt.tendsto
  filter_upwards [axial_pos i,tend.eventually (direction_unit i),
    tend.eventually ((direction_tendsto i).eventually (axial_pos i)),
    tend.eventually (projected_pos i),phaseT.eventually (inverse_exists i).choose_spec.2.2.2]
    with q aq ud ad pp right
  intro uq
  apply unit_phase_injective i ud uq ad aq
  exact (phase_normalized i pp).trans right

def radius (i : Fin 3) (q : ℝ × ℝ) : ℝ :=
  radialAt (helix i (parameter i q)) + extensionError q

def slope (i : Fin 3) (q : ℝ × ℝ) : ℝ := slopeAt (helix i (parameter i q))

private theorem height_smooth (i : Fin 3) : ContDiff ℝ ω (fun u => height (helix i u)) := by
  change ContDiff ℝ ω (fun u : ℝ => ((base i).1*sin u+(base i).2*cos u-((base i).2+u))/√2)
  fun_prop

private theorem slope_smooth_zero (i : Fin 3) :
    ContDiffAt ℝ ω (fun u => slopeAt (helix i u)) 0 :=
  (height_smooth i).contDiffAt.div (len_smooth i) (by rw [len_proj_zero]; norm_num)

private theorem radial_smooth_zero (i : Fin 3) :
    ContDiffAt ℝ ω (fun u => radialAt (helix i u)) 0 := by
  apply (len_smooth i).mul
  apply (contDiffAt_const.add ((slope_smooth_zero i).pow 2)).sqrt
  positivity

theorem fields_smooth (i : Fin 3) : ∀ᶠ q in 𝓝 (pole i),
    ContDiffAt ℝ ∞ (radius i) q ∧ ContDiffAt ℝ ∞ (slope i) q := by
  have rad : ContDiffAt ℝ ω (radius i) (pole i) := by
    apply ContDiffAt.add
    · apply ContDiffAt.comp (g:=fun u => radialAt (helix i u)) _ _ (parameter_analytic i)
      rw [parameter_zero]
      exact radial_smooth_zero i
    · unfold extensionError; fun_prop
  have sl : ContDiffAt ℝ ω (slope i) (pole i) := by
    apply ContDiffAt.comp (g:=fun u => slopeAt (helix i u)) _ _ (parameter_analytic i)
    rw [parameter_zero]
    exact slope_smooth_zero i
  filter_upwards [rad.eventually (by simp),sl.eventually (by simp)] with q hr hs
  exact ⟨hr.of_le (by simp),hs.of_le (by simp)⟩

theorem realize_local (i : Fin 3) : ∀ᶠ q in 𝓝 (pole i), unit q →
    direction i (parameter i q)=q ∧
    point q (radius i q) (slope i q)=helix i (parameter i q) := by
  filter_upwards [direction_parameter i,(parameter_tendsto i).eventually (projected_pos i)]
    with q eq hp
  intro uq
  have er : extensionError q=0 := by simp [extensionError,show q.1^2+q.2^2=1 from uq]
  refine ⟨eq uq,?_⟩
  simp only [radius,er,add_zero,slope]
  nth_rw 1 [← eq uq]
  exact reconstruct hp

theorem realize_helix (i : Fin 3) : ∀ᶠ u in 𝓝 0,
    point (direction i u) (radius i (direction i u)) (slope i (direction i u))=helix i u := by
  filter_upwards [(direction_tendsto i).eventually (realize_local i),direction_unit i,recover_local i]
    with u hh hu rec using ((hh hu).2.trans (congrArg (helix i) rec))

private theorem power_zero (i : Fin 3) : power 0 (helix i 0)=0 := by
  have rt := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  fin_cases i
  · change power 0 (screw 0 1 0 0)=0
    rw [front_power]; simp [front]
  · change power 0 (screw 0 (-1) (√2) (√2))=0
    rw [rear_power rt]; simp [rear]
  · change power 0 (screw 0 (-1) (-√2) (-√2))=0
    rw [rear_power (z:=-√2) (by simpa only [neg_sq] using rt)]; simp [rear]

private theorem power_strict (i : Fin 3) : ∀ᶠ u in 𝓝 0, u≠0 → 0<power 0 (helix i u) := by
  obtain ⟨η,hη,frontest⟩ := front_bounds
  have small (r : ℝ) (hr : 0<r) : ∀ᶠ u : ℝ in 𝓝 0, |u|<r := by
    exact (continuous_abs.continuousAt (x:=0)).eventually (gt_mem_nhds (by simpa using hr))
  have rt := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  filter_upwards [small η hη,small 1 zero_lt_one] with u hu hu' un
  fin_cases i
  · change 0<power 0 (screw u 1 0 0)
    rw [front_power,sub_zero]
    exact lt_of_lt_of_le (by positivity) (frontest u hu).1
  · change 0<power 0 (screw u (-1) (√2) (√2))
    rw [rear_power rt,sub_zero]
    exact (sq_pos_of_ne_zero un).trans_le (rear_bounds rt hu'.le).1
  · change 0<power 0 (screw u (-1) (-√2) (-√2))
    have hn : (-√(2:ℝ))^2=2 := by simpa only [neg_sq] using rt
    rw [rear_power hn,sub_zero]
    exact (sq_pos_of_ne_zero un).trans_le (rear_bounds hn hu'.le).1

private theorem radial_zero (i : Fin 3) : radialAt (helix i 0)=2 := by
  have hp : 0<lengthXY (projected (helix i 0)) := by rw [len_proj_zero]; norm_num
  have h := radial_squares hp
  rw [power_zero] at h
  have hn : 0≤radialAt (helix i 0) := mul_nonneg hp.le (sqrt_nonneg _)
  nlinarith

theorem radius_pole (i : Fin 3) : radius i (pole i)=2 := by
  simp [radius,parameter_zero,radial_zero,extensionError,show (pole i).1^2+(pole i).2^2=1 from (pole_data i).1]

theorem radius_strict (i : Fin 3) : ∀ᶠ q in 𝓝 (pole i), q≠pole i → 2<radius i q := by
  have tend := parameter_tendsto i
  filter_upwards [tend.eventually (power_strict i),tend.eventually (projected_pos i),
    direction_parameter i] with q hp hl dir ne
  let u := parameter i q
  have er : 0≤extensionError q := sq_nonneg _
  change 2 < radialAt (helix i u)+extensionError q
  by_cases z : u=0
  · rw [z,radial_zero]
    have nu : ¬ unit q := by
      intro uq
      have h := dir uq
      change direction i u=q at h
      exact ne (h.symm.trans (by rw [z,direction_zero]))
    have nz : q.1^2+q.2^2-1≠0 := fun h => nu (by unfold unit; linarith)
    exact lt_add_of_pos_right _ (sq_pos_of_ne_zero nz)
  · have h := radial_squares hl
    have pos := hp z
    have hn : 0 ≤ radialAt (helix i u) := mul_nonneg hl.le (sqrt_nonneg _)
    change radialAt (helix i u)^2=power 0 (helix i u)+4 at h
    change 0<power 0 (helix i u) at pos
    nlinarith

def offset (i : Fin 3) : ℝ := ![0,π/2,-(π/2)] i

theorem offset_mem (i : Fin 3) : offset i ∈ Ioo (-π) π := by
  fin_cases i <;> constructor <;> norm_num [offset] <;> linarith [Real.pi_pos]

private theorem rotated (i : Fin 3) (x : ℝ) :
    axial i (cos (offset i+x), sin (offset i+x))=cos x ∧
    transverse i (cos (offset i+x), sin (offset i+x))=sin x := by
  fin_cases i <;> simp [offset,axial,transverse,cos_add,sin_add]

theorem direction_eq (i : Fin 3) : ∀ᶠ u in 𝓝 0,
    direction i u = (cos (offset i+angle i u),sin (offset i+angle i u)) := by
  filter_upwards [projected_pos i,direction_unit i,
    (direction_tendsto i).eventually (axial_pos i)] with u hp hu ha
  let x := angle i u
  have hx : x ∈ Ioo (-(π/2)) (π/2) := arctan_mem_Ioo _
  have rot := rotated i x
  apply unit_phase_injective i hu _ ha
  · rw [rot.1]
    exact cos_pos_of_mem_Ioo hx
  · rw [show phase i (direction i u)=x from phase_normalized i hp]
    unfold phase
    rw [rot.1,rot.2,← Real.tan_eq_sin_div_cos,arctan_tan hx.1 hx.2]
  · exact (cos_sq_add_sin_sq _)

end Crossings.HelicalPolarCharts
