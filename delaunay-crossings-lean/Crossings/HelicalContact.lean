-- The three reference helices in the construction of the analytic space curve.
import Crossings.CircleGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

namespace Crossings.HelicalContact

open Set Filter Metric Real Topology Crossings.CircleGeometry
open scoped Asymptotics

def screw (u x y z : ℝ) : Space := WithLp.toLp 2
  ![x*cos u-y*sin u,x*sin u+y*cos u,z+u]

def center (t : ℝ) : Space := screw t (-1) 0 0

def power (t : ℝ) (p : Space) : ℝ := ‖p-center t‖^2-4

def front (w : ℝ) := w^2-2*(1-cos w)
def rear (z w : ℝ) := w^2+2*(1-cos w)+2*z*(w-sin w)

theorem physical_power (t u x y z : ℝ) :
    power t (screw u x y z) =
    x^2 + y^2 + 1 + 2*(x*cos (u-t)-y*sin (u-t)) + ((u-t)+z)^2-4 := by
  simp only [power,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  change (x*cos u-y*sin u-(-1*cos t-0*sin t))^2 +
    (x*sin u+y*cos u-(-1*sin t+0*cos t))^2 +
    (z+u-(0+t))^2 - 4 = _
  rw [Real.cos_sub,Real.sin_sub]
  linear_combination (x^2+y^2)*(Real.sin_sq_add_cos_sq u) + Real.sin_sq_add_cos_sq t

theorem front_power (t u : ℝ) : power t (screw u 1 0 0) = front (u-t) := by
  rw [physical_power]; unfold front; ring

theorem rear_power {z : ℝ} (hz : z^2=2) (t u : ℝ) :
    power t (screw u (-1) z z) = rear z (u-t) := by
  rw [physical_power]; unfold rear; linear_combination 2*hz

theorem front_deriv (w : ℝ) : HasDerivAt front (2*(w-sin w)) w := by
  unfold front
  convert! ((hasDerivAt_id w).pow 2).sub (((Real.hasDerivAt_cos w).const_sub 1).const_mul 2) using 1
  simp
  ring

theorem front_second (w : ℝ) : HasDerivAt (fun t : ℝ => 2*(t-sin t)) (2*(1-cos w)) w := by
  exact ((hasDerivAt_id w).sub (Real.hasDerivAt_sin w)).const_mul 2

theorem slope_error {w : ℝ} (hw : |w|≤1) :
    |2*(w-sin w)-w^3/3| ≤ |w|^5/50 := by
  rw [show 2*(w-sin w)-w^3/3=(-2)*(sin w-(w-w^3/6)) by ring,abs_mul]
  have h := Real.sin_bound hw
  norm_num
  linarith

theorem curvature_error {w : ℝ} (hw : |w|≤1) :
    |2*(1-cos w)-w^2| ≤ (5/48)*|w|^4 := by
  rw [show 2*(1-cos w)-w^2=(-2)*(cos w-(1-w^2/2)) by ring,abs_mul]
  have h := Real.cos_bound hw
  norm_num
  linarith

theorem rear_bounds {z w : ℝ} (hz : z^2=2) (hw : |w|≤1) :
    w^2 ≤ rear z w ∧ rear z w ≤ 3*w^2 := by
  have hp (m n : ℕ) (le : m ≤ n) : |w|^n ≤ |w|^m := pow_le_pow_of_le_one (abs_nonneg w) hw le
  have sq := sq_abs w
  have zbound : |z|≤2 := by nlinarith [sq_abs z]
  have tr : |w-sin w| ≤ |w|^3/6+|w|^5/100 := by
    rw [show w-sin w=w^3/6-(sin w-(w-w^3/6)) by ring]
    apply (abs_sub_le _ 0 _).trans
    rw [sub_zero,zero_sub,abs_neg,abs_div,abs_pow]
    norm_num
    linarith [Real.sin_bound hw]
  have err := curvature_error hw
  have restr : |2*z*(w-sin w)| ≤ 4*(|w|^3/6+|w|^5/100) := by
    rw [abs_mul,abs_mul]
    norm_num
    gcongr
    linarith
  have big := abs_le.mp restr
  have small := abs_le.mp err
  unfold rear
  constructor <;> nlinarith [hp 2 3 (by norm_num),hp 2 4 (by norm_num),hp 2 5 (by norm_num)]

theorem front_jet :
    (fun w:ℝ => front w-w^4/12) =o[𝓝 0] (fun w:ℝ => w^4) := by
  have tc (w : ℝ) : taylorWithinEval Real.cos 4 univ 0 w = 1-w^2/2+w^4/24 := by
    rw [taylorWithinEval_succ _ 3,taylorWithinEval_succ _ 2,taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0]
    norm_num [taylor_within_zero_eval,iteratedDerivWithin_univ,Real.iteratedDeriv_add_one_cos,
      Real.iteratedDeriv_add_one_sin,smul_eq_mul,Nat.factorial]
    ring
  have t := taylor_isLittleO_univ (x₀:=0) (n:=4) Real.contDiff_cos
  simp only [tc,sub_zero] at t
  convert! t.const_mul_left (2:ℝ) using 1
  ext w
  unfold front
  ring

theorem front_bounds : ∃ η > (0:ℝ), ∀ w : ℝ, |w| < η →
    w^4/24 ≤ front w ∧ front w ≤ w^4/8 := by
  have ev := front_jet.bound (show (0:ℝ)<1/24 by norm_num)
  obtain ⟨η,hη,inside⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨η,hη,?_⟩
  intro w hw
  have val := inside (mem_ball_zero_iff.mpr (by simpa using hw))
  change ‖front w-w^4/12‖ ≤ (1/24)*‖w^4‖ at val
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0≤w^4 from by positivity)] at val
  obtain ⟨lo,hi⟩ := abs_le.mp val
  constructor <;> linarith

end Crossings.HelicalContact
