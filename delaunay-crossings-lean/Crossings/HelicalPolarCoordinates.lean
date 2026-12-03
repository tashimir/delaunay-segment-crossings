-- Cylindrical coordinates adapted to the three screw germs and to the sphere at time zero.
import Crossings.HelicalAngularCharts
import Crossings.AnalyticLinkStereography
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Crossings.HelicalPolarCharts
open Real Set Filter CircleGeometry HelicalContact HelicalAngularCharts AnalyticLinkStereography
open scoped Topology ContDiff

def pole (i : Fin 3) : ℝ × ℝ := ![((1:ℝ),0),(0,1),(0,-1)] i

def unit (q : ℝ × ℝ) : Prop := q.1^2 + q.2^2 = 1

def axial (i : Fin 3) (q : ℝ × ℝ) : ℝ := ![q.1,q.2,-q.2] i

def transverse (i : Fin 3) (q : ℝ × ℝ) : ℝ := ![q.2,-q.1,q.1] i

def phase (i : Fin 3) (q : ℝ × ℝ) : ℝ := arctan (transverse i q / axial i q)

def lengthXY (q : ℝ × ℝ) : ℝ := √(q.1^2 + q.2^2)

def normalized (q : ℝ × ℝ) : ℝ × ℝ := (q.1 / lengthXY q, q.2 / lengthXY q)

def direction (i : Fin 3) (u : ℝ) : ℝ × ℝ := normalized (projected (helix i u))

def extensionError (q : ℝ × ℝ) := (q.1^2 + q.2^2 - 1)^2

theorem pole_injective : Function.Injective pole := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [pole] at *

theorem pole_data (i : Fin 3) : unit (pole i) ∧ axial i (pole i)=1 ∧ transverse i (pole i)=0 := by
  fin_cases i <;> norm_num [pole,unit,axial,transverse]

theorem axial_smooth {n : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ n (axial i) := by
  fin_cases i <;> first | exact contDiff_fst | exact contDiff_snd | exact contDiff_snd.neg

theorem transverse_smooth {n : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ n (transverse i) := by
  fin_cases i <;> first | exact contDiff_fst | exact contDiff_snd | exact contDiff_fst.neg

theorem phase_zero (i : Fin 3) : phase i (pole i)=0 := by simp [phase,(pole_data i).2.2]

theorem phase_smooth {n : WithTop ℕ∞} (i : Fin 3) : ContDiffAt ℝ n (phase i) (pole i) :=
  contDiff_arctan.contDiffAt.comp _ ((transverse_smooth i).contDiffAt.div
    (axial_smooth i).contDiffAt (by rw [(pole_data i).2.1]; norm_num))

theorem phase_projected (i : Fin 3) (u : ℝ) :
    phase i (projected (helix i u)) = angle i u := rfl

theorem axial_sq (i : Fin 3) (q : ℝ × ℝ) :
    axial i q ^ 2 + transverse i q ^ 2 = q.1^2 + q.2^2 := by
  fin_cases i <;> simp [axial,transverse] <;> ring

private theorem coordinates_injective (i : Fin 3) {q r : ℝ × ℝ}
    (h : axial i q=axial i r) (h' : transverse i q=transverse i r) : q=r := by
  fin_cases i <;> simp [axial,transverse] at h h' <;> apply Prod.ext <;> assumption

theorem unit_phase_injective (i : Fin 3) {q r : ℝ × ℝ} (uq : unit q) (ur : unit r)
    (aq : 0<axial i q) (ar : 0<axial i r) (e : phase i q = phase i r) : q=r := by
  have es := Real.arctan_injective e
  have cross := (div_eq_div_iff aq.ne' ar.ne').mp es
  have qsq := (axial_sq i q).trans uq
  have rsq := (axial_sq i r).trans ur
  have eqsq : axial i q ^ 2 = axial i r ^ 2 := by
    linear_combination (axial i r)^2 * qsq - (axial i q)^2 * rsq -
      (transverse i q * axial i r + transverse i r * axial i q) * cross
  have eq := (sq_eq_sq₀ aq.le ar.le).mp eqsq
  apply coordinates_injective i eq
  rw [eq] at cross
  exact mul_right_cancel₀ ar.ne' cross

theorem len_proj_zero (i : Fin 3) : lengthXY (projected (helix i 0))=2 := by
  rw [base_projections]
  fin_cases i <;> norm_num [lengthXY] <;> nlinarith [Real.sq_sqrt (show (0:ℝ)≤4 by norm_num),Real.sqrt_nonneg (4:ℝ)]

theorem direction_zero (i : Fin 3) : direction i 0 = pole i := by
  unfold direction normalized
  rw [len_proj_zero,base_projections]
  fin_cases i <;> norm_num [pole]

theorem projected_smooth {n : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ n (fun u => projected (helix i u)) := by
  unfold projected helix screw
  change ContDiff ℝ n (fun u : ℝ => ((base i).1*cos u-(base i).2*sin u+1,
    ((base i).1*sin u+(base i).2*cos u+((base i).2+u))/√2))
  fun_prop

theorem projected_pos (i : Fin 3) : ∀ᶠ u in 𝓝 0, 0<lengthXY (projected (helix i u)) := by
  have c : Continuous (fun q : ℝ×ℝ => lengthXY q) := by unfold lengthXY; fun_prop
  exact ((c.comp (projected_smooth (n:=∞) i).continuous).continuousAt).eventually
    (lt_mem_nhds (show 0<lengthXY (projected (helix i 0)) by rw [len_proj_zero]; norm_num))

theorem len_smooth {n : WithTop ℕ∞} (i : Fin 3) : ContDiffAt ℝ n (fun u => lengthXY (projected (helix i u))) 0 := by
  let f := fun u => projected (helix i u)
  have hs := projected_smooth (n:=n) i
  have hx := (contDiff_fst.comp hs).contDiffAt (x:=0)
  have hy := (contDiff_snd.comp hs).contDiffAt (x:=0)
  apply ((hx.pow 2).add (hy.pow 2)).sqrt
  change (projected (helix i 0)).1^2+(projected (helix i 0)).2^2 ≠ 0
  rw [base_projections]
  fin_cases i <;> norm_num

theorem direction_continuousAt (i : Fin 3) : ContinuousAt (direction i) 0 := by
  have c := (projected_smooth (n:=∞) i).continuous.continuousAt (x:=0)
  have d := (len_smooth (n:=∞) i).continuousAt
  have pos : lengthXY (projected (helix i 0)) ≠ 0 := by rw [len_proj_zero]; norm_num
  exact (c.fst.div d pos).prodMk (c.snd.div d pos)

theorem normalized_unit {q : ℝ × ℝ} (h : 0<lengthXY q) : unit (normalized q) := by
  have eq := Real.sq_sqrt (show 0≤q.1^2+q.2^2 by positivity)
  change (q.1/lengthXY q)^2 + (q.2/lengthXY q)^2 = 1
  field_simp [h.ne']
  nlinarith [show lengthXY q^2=q.1^2+q.2^2 from eq]

theorem direction_unit (i : Fin 3) : ∀ᶠ u in 𝓝 0, unit (direction i u) := by
  filter_upwards [projected_pos i] with u hu using normalized_unit hu

theorem phase_normalized (i : Fin 3) {q : ℝ × ℝ} (h : 0<lengthXY q) :
    phase i (normalized q) = phase i q := by
  apply congrArg arctan
  fin_cases i <;> simp [axial,transverse,normalized,← neg_div,div_div_div_cancel_right₀,h.ne']

def height (p : Space) : ℝ := (p 1 - p 2)/√2

def slopeAt (p : Space) : ℝ := height p / lengthXY (projected p)

def radialAt (p : Space) : ℝ := lengthXY (projected p)*√(1+slopeAt p^2)

def point (q : ℝ × ℝ) (R S : ℝ) : Space :=
  let r := R / √(1+S^2)
  vec (r*q.1-1) ((r*q.2+r*S)/√2) ((r*q.2-r*S)/√2)

theorem reconstruct {p : Space} (h : 0<lengthXY (projected p)) :
    point (normalized (projected p)) (radialAt p) (slopeAt p) = p := by
  have rt : √(2:ℝ) ≠ 0 := by positivity
  have rt2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have a : √(1+slopeAt p^2)≠0 := by positivity
  have len := h.ne'
  have recover (x : ℝ) : lengthXY (projected p)*(x/lengthXY (projected p)) = x := by field_simp
  unfold point radialAt
  dsimp only
  rw [mul_div_cancel_right₀ _ a]
  simp only [normalized,slopeAt,recover]
  ext j
  fin_cases j
  · change (p 0 + 1)-1=p 0
    ring
  · change ((p 1+p 2)/√2 + (p 1-p 2)/√2)/√2=p 1
    field_simp
    nlinarith [congrArg (fun t : ℝ => p 1*t) rt2]
  · change ((p 1+p 2)/√2 - (p 1-p 2)/√2)/√2=p 2
    field_simp
    nlinarith [congrArg (fun t : ℝ => p 2*t) rt2]

theorem radial_squares {p : Space} (h : 0<lengthXY (projected p)) :
    radialAt p ^ 2 = power 0 p + 4 := by
  have rt : √(2:ℝ) ≠ 0 := by positivity
  have rt2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have s := Real.sq_sqrt (show 0≤1+slopeAt p^2 by positivity)
  have sq : lengthXY (projected p)^2=(projected p).1^2+(projected p).2^2 :=
    Real.sq_sqrt (by positivity)
  have eh : lengthXY (projected p) * slopeAt p = height p := by unfold slopeAt; field_simp [h.ne']
  calc
    radialAt p^2 = lengthXY (projected p)^2 + (lengthXY (projected p)*slopeAt p)^2 := by
      simp only [radialAt,mul_pow,s]; ring
    _ = (projected p).1^2+(projected p).2^2+height p ^2 := by rw [sq,eh]
    _ = power 0 p+4 := by
      simp only [power,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
      change (p 0+1)^2+((p 1+p 2)/√2)^2+((p 1-p 2)/√2)^2 =
        ((p 0-(-1*cos 0-0*sin 0))^2+
        (p 1-(-1*sin 0+0*cos 0))^2+(p 2-(0+0))^2-4)+4
      simp only [cos_zero,sin_zero,mul_zero,mul_one,sub_zero,zero_add,sub_neg_eq_add]
      field_simp
      nlinarith [congrArg (fun t : ℝ => (p 1^2+p 2^2)*t) rt2]

end Crossings.HelicalPolarCharts
