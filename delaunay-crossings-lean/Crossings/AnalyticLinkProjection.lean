-- Empty spheres in physical three-space along the complete analytic link, with the exact contact phases on both components.
import Crossings.AnalyticLinkHeights
import Crossings.AnalyticLinkStereography
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Crossings.AnalyticLinkProjection

open Set Function Real Metric CircleGeometry
open AnalyticLinkHeights AnalyticLinkStereography
open scoped Topology

def beta (u : ℝ) : Space := project (X u)
def rho (u : ℝ) : Space := project (Y u)
def link : Set Space := Set.range beta ∪ Set.range rho
def linear (t : ℝ) : AnalyticLinkHeights.Four :=
  (-4/a*cos t,-4/a*sin t,cos (2*t)/b,sin (2*t)/b)
def ballCenter (t : ℝ) := center 3 (linear t)
def ballRadius (t : ℝ) := radius 3 (linear t)
def ballPower (t : ℝ) (p : Space) := ‖p-ballCenter t‖^2-(ballRadius t)^2
def weight (t : ℝ) (p : Space) := (1+‖p‖^2)/poleValue 3 (linear t)
def orbit (w : ℝ) := ∃ n : ℤ, (n:ℝ)*(2*π)=w

theorem XY_off_pole (u : ℝ) : 0<1-(X u).2.2.1 ∧ 0<1-(Y u).2.2.1 := by
  have hX : (X u).1^2+(X u).2.1^2=a^2 := by
    dsimp [X]; linear_combination a^2*(sin_sq_add_cos_sq u)
  have hY : (Y u).1^2+(Y u).2.1^2=10/16*a^2 := by
    dsimp [Y]; linear_combination (10/16:ℝ)*a^2*(sin_sq_add_cos_sq u)
  constructor
  · apply off_pole (unit_front u)
    rw [hX,axes.2.2.1]; norm_num
  · apply off_pole (unit_rear u)
    rw [hY,axes.2.2.1]; norm_num

theorem separate (u v : ℝ) : beta u ≠ rho v := by
  intro e
  have e4 := congrArg inverse e
  change inverse (project (X u))=inverse (project (Y v)) at e4
  rw [inverse_project _ (unit_front u) (by linarith [(XY_off_pole u).1]),
    inverse_project _ (unit_rear v) (by linarith [(XY_off_pole v).2])] at e4
  have d := radial_separation u v
  rw [e4] at d
  exact (lt_irrefl _) d

theorem pole_positive {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : 0<poleValue 3 (linear t) := by
  have hpi := Real.sin_lt (show 0<π/6 by linarith [pi_pos])
  rw [sin_pi_div_six] at hpi
  have h := cos_le_cos_of_nonneg_of_le_pi (x:=2*t) (y:=π-π/3)
    (by linarith [ht.1]) (by linarith [pi_pos]) (by linarith [ht.2,hpi])
  rw [cos_pi_sub,cos_pi_div_three] at h
  change 0<3+cos (2*t)/b
  have hb : 1/6<b := by nlinarith [axes.2.1,axes.2.2.2,sq_nonneg (b-1/6)]
  have prod : 0<(3+cos (2*t)/b)*b := by
    rw [add_mul,div_mul_cancel₀ _ axes.2.1.ne']
    linarith
  exact (mul_pos_iff_of_pos_right axes.2.1).mp prod

theorem section_positive (t : ℝ) : 0<quad (linear t)-(3:ℝ)^2 := by
  have e : (cos (2*t)/b)^2+(sin (2*t)/b)^2=15 := by
    rw [div_pow,div_pow,←add_div,add_comm,sin_sq_add_cos_sq,axes.2.2.2]
    norm_num
  dsimp [quad,linear]
  nlinarith [sq_nonneg (-4/a*cos t),sq_nonneg (-4/a*sin t)]

theorem height_affine (t : ℝ) (p : AnalyticLinkHeights.Four) : affine 3 (linear t) p=height t p := by
  dsimp [linear,affine,height]
  ring

theorem radius_positive {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : 0<ballRadius t :=
  div_pos (Real.sqrt_pos.mpr (section_positive t)) (pole_positive ht)

theorem weight_positive (p : Space) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : 0<weight t p :=
  div_pos (by positivity) (pole_positive ht)

theorem powers {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (u : ℝ) :
    ballPower t (beta u)=weight t (beta u)*front (u-t) ∧
    ballPower t (rho u)=weight t (rho u)*rear (u-t) := by
  have rot (p : AnalyticLinkHeights.Four) (hp : quad p=1) (hz : p.2.2.1≠1) :
      ballPower t (project p)=weight t (project p)*height t p := by
    rw [←height_affine]
    exact physical_power 3 (linear t) p hp hz (pole_positive ht) (section_positive t)
  exact ⟨(rot _ (unit_front u) (by linarith [(XY_off_pole u).1])).trans (by rw [front_height]; rfl),
    (rot _ (unit_rear u) (by linarith [(XY_off_pole u).2])).trans (by rw [rear_height]; rfl)⟩

theorem globally_empty {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Disjoint link (ball (ballCenter t) (ballRadius t)) := by
  apply disjoint_left.mpr
  intro p hp hball
  have inside : ‖p-ballCenter t‖<ballRadius t := by simpa only [mem_ball,dist_eq_norm] using hball
  have neg : ballPower t p < 0 :=
    sub_neg_of_lt (pow_lt_pow_left₀ inside (norm_nonneg _) (by decide))
  rcases hp with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · rw [(powers ht u).1] at neg
    exact (mul_nonneg (weight_positive _ ht).le (front_nonneg _)).not_gt neg
  · rw [(powers ht u).2] at neg
    exact (mul_nonneg (weight_positive _ ht).le (rear_nonneg _)).not_gt neg

theorem contacts {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (u : ℝ) :
    (beta u∈sphere (ballCenter t) (ballRadius t) ↔ orbit (u-t)) ∧
    (rho u∈sphere (ballCenter t) (ballRadius t) ↔ orbit (u-t) ∨ orbit (u-t-phase)) := by
  have zero (p : Space) : p∈sphere (ballCenter t) (ballRadius t) ↔ ballPower t p=0 := by
    rw [mem_sphere,dist_eq_norm]
    unfold ballPower
    constructor
    · intro h; rw [h,sub_self]
    · intro h; nlinarith [norm_nonneg (p-ballCenter t),radius_positive ht]
  rw [zero,zero,(powers ht u).1,(powers ht u).2,
    mul_eq_zero, mul_eq_zero,or_iff_right (weight_positive _ ht).ne',or_iff_right (weight_positive _ ht).ne']
  exact ⟨front_contacts _,rear_contacts _⟩

end Crossings.AnalyticLinkProjection
