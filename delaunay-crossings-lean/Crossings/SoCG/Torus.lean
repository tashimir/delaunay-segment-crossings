-- An empty sphere supports every horizontal query in the measured torus series.
import Crossings.SphereSupport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Crossings.SupportFamily
import Mathlib.Tactic

noncomputable section
namespace Crossings.SoCG.Torus
open Set

abbrev Space := EuclideanSpace ℝ (Fin 3)
def point (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
def radial (p : Space) : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
def surface : Set Space := {p | (radial p - 2)^2 + p 2 ^ 2 = 1/4}
def latitude : ℝ := 53/1000
def offset : ℝ := Real.sqrt (1/4 - latitude^2)
def innerRadius : ℝ := 2-offset
def centerHeight : ℝ := 2*latitude/offset
def center : Space := point 0 0 centerHeight
def radiusSq : ℝ := innerRadius^2 + (latitude-centerHeight)^2
def circle : Set Space := {p | radial p = innerRadius ∧ p 2 = latitude}

private theorem offset_pos : 0 < offset := Real.sqrt_pos.2 (by norm_num [latitude])
private theorem offset_sq : offset^2 = 1/4-latitude^2 :=
  Real.sq_sqrt (by norm_num [latitude])
private theorem inner_gt : 1 < innerRadius := by
  have h := offset_sq
  unfold innerRadius
  norm_num [latitude] at h
  nlinarith [offset_pos]
private theorem center_mul : offset * centerHeight = 2*latitude := by
  unfold centerHeight
  field_simp [ne_of_gt offset_pos]

private theorem power_identity (p : Space) (hp : p ∈ surface) :
    offset * (‖p-center‖^2 - radiusSq) =
      2*((radial p-innerRadius)^2 + (p 2-latitude)^2) := by
  change (radial p-2)^2 + p 2^2 = 1/4 at hp
  have hr : (radial p)^2 = p 0^2 + p 1^2 := Real.sq_sqrt (by positivity)
  have hn : ‖p-center‖^2 = (radial p)^2 + (p 2-centerHeight)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hr]
    change (p 0-0)^2 + (p 1-0)^2 + (p 2-centerHeight)^2 = _
    ring
  rw [hn]; unfold radiusSq innerRadius
  linear_combination (offset-2)*hp + (2-offset)*offset_sq + (2*latitude-2*p 2)*center_mul

theorem empty_and_contacts : (∀ p ∈ surface, radiusSq ≤ ‖p-center‖^2) ∧
    {p ∈ surface | ‖p-center‖^2 = radiusSq} = circle := by
  constructor
  · intro p hp
    have h := power_identity p hp
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [h]; positivity) offset_pos)
  · ext p
    constructor
    · rintro ⟨hp, heq⟩
      have h := power_identity p hp
      rw [heq,sub_self,mul_zero] at h
      exact ⟨by nlinarith [sq_nonneg (p 2-latitude),sq_nonneg (radial p-innerRadius)],
        by nlinarith [sq_nonneg (radial p-innerRadius),sq_nonneg (p 2-latitude)]⟩
    · rintro ⟨hr,hz⟩
      have hp : p ∈ surface := by
        change (radial p-2)^2 + p 2^2 = 1/4
        rw [hr,hz]; unfold innerRadius; nlinarith [offset_sq]
      refine ⟨hp, ?_⟩
      have h := power_identity p hp
      rw [hr,hz] at h
      simp only [sub_self,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,add_zero,mul_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt offset_pos))

private theorem diameter_ends (r : ℝ) (hr : |r| = innerRadius) :
    point r 0 latitude ∈ circle := by
  change Real.sqrt (r^2+0^2) = innerRadius ∧ latitude=latitude
  simpa [Real.sqrt_sq_eq_abs] using And.intro hr (rfl : latitude = latitude)

theorem query_in_contact_hull (x : ℝ) (hx : |x-71/1000| ≤ 3/10) :
    point x 0 latitude ∈ convexHull ℝ circle := by
  have hL := (abs_le.mp hx).1
  have hU := (abs_le.mp hx).2
  have hR := inner_gt
  have hr : 0 < innerRadius := by linarith
  have hleft := diameter_ends (-innerRadius) (by rw [abs_neg,abs_of_pos hr])
  have hright := diameter_ends innerRadius (abs_of_pos hr)
  let w := (x+innerRadius)/(2*innerRadius)
  have hw : 0 ≤ w := div_nonneg (by linarith) (by positivity)
  have hw1 : w ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hj := (convex_convexHull ℝ circle) (subset_convexHull ℝ _ hleft)
    (subset_convexHull ℝ _ hright) (sub_nonneg.mpr hw1) hw (sub_add_cancel 1 w)
  convert hj using 1
  ext i
  fin_cases i <;>
    simp [point,w,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp [ne_of_gt hr] <;> ring

theorem measured_segment_support (x : ℝ) (hx : |x-71/1000| ≤ 3/10) :
    (point x 0 latitude, center, Real.sqrt radiusSq) ∈
      Crossings.SupportFamily.family surface Set.univ ∧
    surface ∩ Metric.sphere center (Real.sqrt radiusSq) = circle := by
  have hr : 0 ≤ radiusSq := by unfold radiusSq; positivity
  have eqs : surface ∩ Metric.sphere center (Real.sqrt radiusSq) = circle := by
    rw [← empty_and_contacts.2]
    ext p
    change (_ ∧ dist p center = Real.sqrt radiusSq) ↔ (_ ∧ ‖p-center‖^2 = radiusSq)
    rw [dist_eq_norm]
    exact and_congr_right (fun _ => ⟨fun e => by rw [e,Real.sq_sqrt hr],
      fun e => by rw [←e,Real.sqrt_sq (norm_nonneg _)]⟩)
  refine ⟨⟨mem_univ _,Real.sqrt_nonneg _,?_,eqs.symm ▸ query_in_contact_hull x hx⟩,eqs⟩
  apply Set.disjoint_left.mpr
  intro p hp hb
  have lt : ‖p-center‖ < Real.sqrt radiusSq := by simpa [dist_eq_norm] using hb
  have := empty_and_contacts.1 p hp
  nlinarith [sq_lt_sq' (by linarith [norm_nonneg (p-center),Real.sqrt_nonneg radiusSq] :
    -(Real.sqrt radiusSq) < ‖p-center‖) lt,Real.sq_sqrt hr]

end Crossings.SoCG.Torus
