-- A smooth radial change of coordinates takes the unit sphere to the deformed profile.
import Crossings.MovingProfileGeometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Crossings.MovingProfileAtlas
open Real
open scoped ContDiff
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

def alpha (k s : ℝ) := √(2/(1+√(1+2*k*s)))
def beta (k s : ℝ) := √(1+k*s/2)
def lift (k : ℝ) (z : U) := alpha k (‖z‖^2) • z
def unlift (k : ℝ) (u : U) := beta k (‖u‖^2) • u

theorem beta_square {k s : ℝ} (hk : 0≤k) (hs : 0≤s) :
    beta k s ^ 2 = 1+k*s/2 := sq_sqrt (by positivity)

theorem norm_unlift_sq {k : ℝ} (hk : 0≤k) (u : U) :
    ‖unlift k u‖^2=(1+k*‖u‖^2/2)*‖u‖^2 := by
  simp only [unlift,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,beta_square hk (sq_nonneg _)]

private theorem beta_alpha {k t : ℝ} (hk : 0≤k) (ht : 0≤t) :
    beta k (alpha k t^2*t)*alpha k t=1 := by
  let D := √(1+2*k*t)
  let A := alpha k t^2
  have dpos : 0<1+D := by dsimp [D]; positivity
  have dsq : D^2=1+2*k*t := sq_sqrt (by positivity)
  have apos : 0≤A := sq_nonneg _
  have am : A*(1+D)=2 :=
    (eq_div_iff dpos.ne').mp (sq_sqrt (by positivity : 0≤2/(1+D)))
  have br : k*A*t=D-1 := by
    apply (mul_right_cancel₀ dpos.ne')
    calc
      _ = k*t*(A*(1+D)) := by ring
      _ = _ := by rw [am]; nlinarith
  have e : beta k (A*t)^2=1+k*(A*t)/2 := beta_square hk (mul_nonneg apos ht)
  have se : (beta k (A*t)*alpha k t)^2=1 := by
    rw [mul_pow,e,show alpha k t^2=A by rfl]
    rw [show k*(A*t)=D-1 by linarith [br]]
    linarith [am]
  have pos : 0≤beta k (A*t)*alpha k t := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  nlinarith

theorem unlift_lift {k : ℝ} (hk : 0≤k) (z : U) : unlift k (lift k z)=z := by
  unfold lift unlift
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,smul_smul,beta_alpha hk (sq_nonneg _),one_smul]

theorem lift_unlift {k : ℝ} (hk : 0≤k) (u : U) : lift k (unlift k u)=u := by
  let s := ‖u‖^2
  have s0 : 0≤s := sq_nonneg _
  have nice : 0<1+k*s := by positivity
  have d := beta_square hk s0
  have eq : √(1+2*k*((1+k*s/2)*s))=1+k*s := by
    rw [show 1+2*k*((1+k*s/2)*s)=(1+k*s)^2 by ring,sqrt_sq nice.le]
  have den : 0<1+(1+k*s) := by positivity
  have aq : alpha k ((1+k*s/2)*s)^2=2/(1+(1+k*s)) := by
    rw [alpha,eq,sq_sqrt (by positivity)]
  have ab : alpha k ((1+k*s/2)*s)*beta k s=1 := by
    have z : (alpha k ((1+k*s/2)*s)*beta k s)^2=1 := by
      rw [mul_pow,aq,d]
      field_simp
      ring
    have pos : 0≤alpha k ((1+k*s/2)*s)*beta k s := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    nlinarith
  unfold lift
  rw [norm_unlift_sq hk,unlift,smul_smul,ab,one_smul]

theorem lift_smooth {k : ℝ} (hk : 0≤k) : ContDiff ℝ ∞ (lift (U:=U) k) := by
  have hf : ContDiff ℝ ∞ (fun z : U => ‖z‖^2) := contDiff_id.norm_sq ℝ
  unfold lift alpha
  fun_prop (disch := intro x; positivity)

theorem unlift_smooth {k : ℝ} (hk : 0≤k) : ContDiff ℝ ∞ (unlift (U:=U) k) := by
  have hf : ContDiff ℝ ∞ (fun z : U => ‖z‖^2) := contDiff_id.norm_sq ℝ
  unfold unlift beta
  fun_prop (disch := intro x; positivity)

end Crossings.MovingProfileAtlas
