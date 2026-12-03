-- Power of the quadratic and quartic profiles after dropping transverse coordinates.
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

noncomputable section
namespace Crossings.MovingProfilePower
open Real
open scoped RealInnerProductSpace
variable {U : Type*} [NormedAddCommGroup U]

def level (k r : ℝ) := 1-r-k*r^2/2
def radial (k r : ℝ) := 1+4*r-(1+k/2)*r^2-k*r^3/2
def slope (k s : ℝ) := 4-(2+k)*s-3*k*s^2/2
def bend (k r s : ℝ) := 1+k*(1+r+2*s)/2

theorem radial_diff (k r s : ℝ) :
    radial k r-radial k s=slope k s*(r-s)-bend k r s*(r-s)^2 := by
  unfold radial slope bend
  ring

theorem radial_eq (k r x : ℝ) (leaf : x^2=level k r) :
    x^2+4*r+x^2*r=radial k r := by rw [leaf]; unfold level radial; ring

theorem slope_lower {k s : ℝ} (_k0 : 0≤k) (k1 : k≤1) (s0 : 0≤s) (s1 : s≤5/256) :
    394/100 < slope k s := by
  have b := mul_le_mul_of_nonneg_right k1 s0
  have c := mul_le_mul_of_nonneg_right k1 (sq_nonneg s)
  have sq := mul_self_le_mul_self s0 s1
  unfold slope
  nlinarith

theorem bend_bounds {k r s : ℝ} (k0 : 0≤k) (k1 : k≤1) (r0 : 0≤r)
    (r1 : r≤1) (s0 : 0≤s) (s1 : s≤5/256) :
    0≤bend k r s ∧ bend k r s≤202/100 := by
  unfold bend
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_right k1 (show 0≤1+r+2*s by linarith)]

theorem radial_gap {u v : U} (ur : ‖u‖^2≤1) (vs : ‖v‖^2≤5/256) :
    (‖u‖^2-‖v‖^2)^2 ≤ (13/10)*‖u-v‖^2 := by
  have un : ‖u‖≤1 := by nlinarith [norm_nonneg u]
  have vn : ‖v‖≤14/100 := by nlinarith [norm_nonneg v]
  have diff := sq_le_sq₀ (abs_nonneg (‖u‖-‖v‖)) (norm_nonneg (u-v))
  have d : (‖u‖-‖v‖)^2 ≤ ‖u-v‖^2 := by
    simpa using diff.mpr (abs_norm_sub_norm_le u v)
  have add : (‖u‖+‖v‖)^2 ≤ (114/100:ℝ)^2 :=
    (sq_le_sq₀ (by positivity) (by norm_num)).mpr (by linarith)
  calc
    _ = (‖u‖+‖v‖)^2*(‖u‖-‖v‖)^2 := by ring
    _ ≤ (114/100:ℝ)^2*‖u-v‖^2 := mul_le_mul add d (sq_nonneg _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem central_gap {k : ℝ} {u v : U} (k0 : 0≤k) (k1 : k≤1)
    (ur : ‖u‖^2≤1) (vs : ‖v‖^2≤5/256) (ne : u≠v) {drop : ℝ} (hd : drop ≤ ‖u-v‖^2) :
    (3/10)*‖u-v‖^2 < slope k (‖v‖^2)*‖u-v‖^2 -
      bend k (‖u‖^2) (‖v‖^2)*(‖u‖^2-‖v‖^2)^2-drop := by
  have lo := slope_lower k0 k1 (sq_nonneg _) vs
  have hi := (bend_bounds k0 k1 (sq_nonneg _) ur (sq_nonneg _) vs).2
  have loss := mul_le_mul hi (radial_gap ur vs) (sq_nonneg _) (by norm_num)
  have pos : 0 < ‖u-v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  linarith [mul_lt_mul_of_pos_right lo pos]

end Crossings.MovingProfilePower
