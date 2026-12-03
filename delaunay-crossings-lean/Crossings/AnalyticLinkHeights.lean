-- The two explicit closed parametrizations on the three-sphere and their support heights.
import Crossings.HelicalContact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace Crossings.AnalyticLinkHeights
open Real Set
abbrev Four := ℝ × ℝ × ℝ × ℝ
def a : ℝ := √(14/15)
def b : ℝ := 1/√15
def X (u : ℝ) : Four := (a*cos u,a*sin u,b*cos (2*u),b*sin (2*u))
def Y (u : ℝ) : Four := (a/4*(cos u-3*sin u),a/4*(sin u+3*cos u),
  b/2*(-4*cos (2*u)-3*sin (2*u)),b/2*(-4*sin (2*u)+3*cos (2*u)))
def norm4 (p : Four) := p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2
def height (t : ℝ) (p : Four) := 3-4/a*(p.1*cos t+p.2.1*sin t)+
    (p.2.2.1*cos (2*t)+p.2.2.2*sin (2*t))/b
def phase : ℝ := π+arctan (3/4)
def front (w : ℝ) := 2*(1-cos w)^2
def rear (w : ℝ) := 5*(1-cos w)*(1-cos (w-phase))

theorem axes : 0<a ∧ 0<b ∧ a^2=14/15 ∧ b^2=1/15 := by
  refine ⟨by unfold a; positivity,by unfold b; positivity,Real.sq_sqrt (by norm_num),?_⟩
  simp [b,Real.sq_sqrt (by norm_num : (0:ℝ)≤15)]

theorem unit_front (u : ℝ) : norm4 (X u)=1 := by
  dsimp [norm4,X]
  linear_combination a^2*(sin_sq_add_cos_sq u) + b^2*(sin_sq_add_cos_sq (2*u)) + axes.2.2.1 + axes.2.2.2

theorem unit_rear (u : ℝ) : norm4 (Y u)=1 := by
  dsimp [norm4,Y]
  linear_combination (10/16:ℝ)*a^2*(sin_sq_add_cos_sq u) + (25/4:ℝ)*b^2*(sin_sq_add_cos_sq (2*u)) + (10/16:ℝ)*axes.2.2.1 + (25/4:ℝ)*axes.2.2.2

theorem radial_separation (u v : ℝ) : (X u).1^2+(X u).2.1^2 > (Y v).1^2+(Y v).2.1^2 := by
  have hx : (X u).1^2+(X u).2.1^2=a^2 := by
    dsimp [X]; linear_combination a^2*(sin_sq_add_cos_sq u)
  have hy : (Y v).1^2+(Y v).2.1^2=(10/16:ℝ)*a^2 := by
    dsimp [Y]; linear_combination (10/16:ℝ)*a^2*(sin_sq_add_cos_sq v)
  rw [hx,hy,axes.2.2.1]; norm_num

theorem phase_trig : cos phase= -4/5 ∧ sin phase= -3/5 := by
  have sq : √(1+(3/4:ℝ)^2)=5/4 := Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.mpr (by norm_num)
  simp only [phase,cos_add,sin_add,cos_pi,sin_pi,sin_arctan,cos_arctan,sq]
  norm_num

theorem front_height (t u : ℝ) : height t (X u)=front (u-t) := by
  have eq : height t (X u)=3-4*cos (u-t)+cos (2*(u-t)) := by
    dsimp [height,X]
    rw [mul_sub 2 u t,cos_sub,cos_sub]
    field_simp [axes.1.ne',axes.2.1.ne']
  rw [eq,cos_two_mul]
  unfold front
  ring

theorem rear_height (t u : ℝ) : height t (Y u)=rear (u-t) := by
  have eq : height t (Y u)=3-cos (u-t)+3*sin (u-t)-2*cos (2*(u-t))-3/2*sin (2*(u-t)) := by
    dsimp [height,Y]
    rw [mul_sub 2 u t,cos_sub,sin_sub,cos_sub,sin_sub]
    field_simp [axes.1.ne',axes.2.1.ne']; ring
  rw [eq,cos_two_mul,sin_two_mul]
  unfold rear
  rw [show cos (u-t-phase)=cos (u-t)*cos phase+sin (u-t)*sin phase from cos_sub ..,phase_trig.1,phase_trig.2]
  ring

theorem front_nonneg (w : ℝ) : 0≤front w := by unfold front; positivity
theorem rear_nonneg (w : ℝ) : 0≤rear w :=
  mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one w))) (sub_nonneg.mpr (cos_le_one (w-phase)))

theorem front_contacts (w : ℝ) : front w=0 ↔ ∃ n : ℤ, (n:ℝ)*(2*π)=w := by
  rw [← cos_eq_one_iff]
  unfold front
  constructor
  · intro h; nlinarith [sq_nonneg (cos w-1)]
  · intro h; rw [h]; norm_num

theorem rear_contacts (w : ℝ) : rear w=0 ↔
    (∃ n : ℤ, (n:ℝ)*(2*π)=w) ∨ (∃ n : ℤ, (n:ℝ)*(2*π)=w-phase) := by
  simp only [← cos_eq_one_iff,rear,mul_eq_zero,sub_eq_zero]
  constructor <;> intro h
  · rcases h with (h|h)|h
    · norm_num at h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · exact h.elim (fun e => Or.inl (Or.inr e.symm)) (fun e => Or.inr e.symm)

end Crossings.AnalyticLinkHeights
