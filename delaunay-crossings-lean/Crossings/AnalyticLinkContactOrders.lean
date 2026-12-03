-- Uniform positive coefficients of the front quartic and the two rear quadratics.
import Crossings.AnalyticLinkHeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
namespace Crossings.AnalyticLinkContactOrders
open Real Set AnalyticLinkHeights
open scoped Topology

def reduced (w : ℝ) := sinc (w/2)^2/2
def frontCoeff (w : ℝ) := 2*(reduced w)^2
def plusCoeff (w : ℝ) := 5*reduced w*(1-cos (w-phase))
def minusCoeff (w : ℝ) := 5*reduced w*(1-cos (w+phase))

theorem half_angle (w : ℝ) : 1-cos w=reduced w*w^2 := by
  by_cases h : w=0
  · simp [h]
  · have nh : w/2≠0 := div_ne_zero h (by norm_num)
    have co := cos_two_mul (w/2)
    rw [show 2*(w/2)=w by ring] at co
    unfold reduced
    rw [sinc_of_ne_zero nh]
    field_simp
    linear_combination -2*(sin_sq_add_cos_sq (w/2)) - co

theorem factors (t u : ℝ) :
    height t (X u)=frontCoeff (u-t)*(u-t)^4 ∧
    height t (Y u)=plusCoeff (u-t)*(u-t)^2 ∧
    height t (Y (u+phase))=minusCoeff (u-t)*(u-t)^2 := by
  rw [front_height,rear_height,rear_height]
  unfold front rear frontCoeff plusCoeff minusCoeff
  have e : u+phase-t=u-t+phase := by ring
  rw [e,add_sub_cancel_right,half_angle (u-t)]
  constructor
  · ring
  constructor <;> ring

theorem continuous_coefficients : Continuous frontCoeff ∧ Continuous plusCoeff ∧ Continuous minusCoeff := by
  have H : Continuous reduced := by unfold reduced; fun_prop
  exact ⟨by unfold frontCoeff; fun_prop,by unfold plusCoeff; fun_prop,by unfold minusCoeff; fun_prop⟩

private theorem opposite_factors {w : ℝ} (hw : |w|≤11/10) :
    0<1-cos (w-phase) ∧ 0<1-cos (w+phase) := by
  have hsq := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
  have hc := Real.one_sub_sq_div_two_le_cos (x:=w)
  rw [cos_sub,cos_add,phase_trig.1,phase_trig.2]
  constructor <;> nlinarith [sin_le_one w,neg_one_le_sin w]

theorem coefficient_pos {w : ℝ} (hw : |w|≤11/10) :
    0<frontCoeff w ∧ 0<plusCoeff w ∧ 0<minusCoeff w := by
  have h : 0<reduced w := by
    by_cases e : w=0
    · simp [e,reduced]
    · have hw' : w/2≠0 := div_ne_zero e (by norm_num)
      have bounds := abs_le.mp hw
      have hp := Real.two_le_pi
      have hs : sin (w/2)≠0 := by
        rcases lt_or_gt_of_ne hw' with neg | pos
        · exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt neg (by linarith [bounds.1]))
        · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi pos (by linarith [bounds.2]))
      unfold reduced
      rw [sinc_of_ne_zero hw']
      positivity
  obtain ⟨hp,hm⟩ := opposite_factors hw
  exact ⟨by unfold frontCoeff; positivity,by unfold plusCoeff; positivity,by unfold minusCoeff; positivity⟩

theorem full_interval (t u : ℝ) (ht : t∈Icc (0:ℝ) 1) (hu : u∈Icc (-(1/10:ℝ)) (11/10)) :
    0<frontCoeff (u-t) ∧ 0<plusCoeff (u-t) ∧ 0<minusCoeff (u-t) := by
  exact coefficient_pos (abs_le.mpr ⟨by linarith [ht.2,hu.1],by linarith [ht.1,hu.2]⟩)

theorem diagonal : frontCoeff 0=1/2 ∧ plusCoeff 0=9/2 ∧ minusCoeff 0=9/2 := by
  norm_num [frontCoeff,plusCoeff,minusCoeff,reduced,phase_trig.1]

end Crossings.AnalyticLinkContactOrders
