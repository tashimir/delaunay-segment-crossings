-- Chart derivatives at the change of contacts.
import Crossings.SoCG.InterfaceExampleGrowth

noncomputable section
namespace Crossings.SoCG.InterfaceExample
open Set Metric Real MovingProfileAtlas
open Secant (Site)

theorem cubic_pole_error {m : ℕ} {x t : ℝ} {u : Site (m+1)}
    (leaf : x^2+‖u‖^2=1) (ht : t∈Set.Icc (-2:ℝ) 2) :
    |(dist (point x u) (axis m t)^2-(1+t^2)) - 4*‖u‖^2| ≤ 5*‖u‖^3 := by
  let q := ‖u‖^2
  let a := u 0
  have q0 : 0≤q := sq_nonneg _
  have nle : ‖u‖≤1 := by nlinarith [sq_nonneg x,norm_nonneg u]
  have ale : |a|≤‖u‖ := PiLp.norm_apply_le u 0
  have a1 : |a|≤1 := ale.trans nle
  have b : 0≤1-a^2 := by nlinarith [(sq_le_sq₀ (abs_nonneg a) (by norm_num : 0≤(1:ℝ))).mpr a1, sq_abs a]
  have qn : q≤‖u‖ := by dsimp [q]; nlinarith [mul_nonneg (norm_nonneg u) (by linarith : 0≤1-‖u‖)]
  have xq : 1-x^2=q := by dsimp [q]; linarith
  have form : (dist (point x u) (axis m t)^2-(1+t^2))-4*‖u‖^2 =
      -(q*((1-a^2)*q+2*t*a)) := by
    rw [physical_power leaf,bracket,xq]
    change q*(3+x^2+a^2*q-2*t*a)-4*q=_
    linear_combination -q*xq
  have ab : |(1-a^2)*q| ≤ ‖u‖ := by rw [abs_of_nonneg (mul_nonneg b q0)]; nlinarith [mul_nonneg (sq_nonneg a) q0]
  have tc : |2*t*a| ≤ 4*‖u‖ := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have t2 : |t|≤2 := abs_le.mpr ht
    have z := mul_le_mul t2 ale (abs_nonneg _) (by norm_num)
    linarith
  rw [form, abs_neg, abs_mul, abs_of_nonneg q0]
  have z := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ab tc)) q0
  dsimp [q] at z ⊢
  linarith

theorem quartic_endpoint_error {m : ℕ} {x s : ℝ} {u : Site (m+1)}
    (leaf : x^2+‖u‖^2=1) (hs : s=1 ∨ s= -1) (hem : 0≤s*u 0) :
    |(dist (point x u) (axis m (2*s))^2-(1+(2*s)^2))-(x^2+‖tail u‖^2)| ≤ 2*(x^2+‖tail u‖^2)^2 := by
  let a := s*u 0
  let z := x^2+‖tail u‖^2
  let q := ‖u‖^2
  have sg : s^2=1 := by rcases hs with rfl|rfl <;> norm_num
  have q0 : 0≤q := sq_nonneg _
  have z0 : 0≤z := by dsimp [z]; positivity
  have hspl := split_sq u
  have az : 1-a^2=z := by dsimp [a,z]; rw [mul_pow,sg,one_mul]; linarith
  have xq : 1-x^2=q := by dsimp [q]; linarith
  have q1 : q≤1 := by nlinarith [sq_nonneg x]
  have z1 : z≤1 := by nlinarith [sq_nonneg a]
  have xz : x^2≤z := by dsimp [z]; nlinarith [sq_nonneg ‖tail u‖]
  have a1 : a≤1 := by nlinarith [sq_nonneg (a-1)]
  have az' : 1-a≤z := by nlinarith [mul_nonneg hem (by linarith : 0≤1-a)]
  have form : dist (point x u) (axis m (2*s))^2-(1+(2*s)^2)-z =
      2*q*(1-a)^2-x^4*z := by
    have f : bracket x (u 0) (2*s)=bracket x a 2 := by
      rcases hs with rfl|rfl <;> simp [a,bracket]
    rw [physical_power leaf,f,plus_factor,az]
    change q*((1-a)*(3-a)+x^2*z)-z=_
    rw [←xq,←az]
    ring
  have xsq : x^4 ≤ z := by nlinarith [mul_le_mul_of_nonneg_right (show x^2≤1 by nlinarith) (sq_nonneg x)]
  have am : (1-a)^2 ≤ z^2 := (sq_le_sq₀ (by linarith) z0).mpr az'
  have e : q*(1-a)^2 ≤ z^2 := by
    calc
      _ ≤ 1*(1-a)^2 := mul_le_mul_of_nonneg_right q1 (sq_nonneg _)
      _ ≤ _ := by simpa using am
  change |dist (point x u) (axis m (2*s))^2-(1+(2*s)^2)-z|≤2*z^2
  rw [form,abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right xsq z0,mul_nonneg q0 (sq_nonneg (1-a)),sq_nonneg z]
  · nlinarith [mul_nonneg (by positivity : 0≤x^4) z0]

end Crossings.SoCG.InterfaceExample
