-- The physical supporting sphere for the moving-contact experiments.
import Crossings.MovingProfilePower
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
namespace Crossings.MovingProfileGeometry
open Real Set Metric MovingProfilePower
open scoped InnerProductSpace
variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

abbrev Space (U Z : Type*) := WithLp 2 (ℝ × WithLp 2 (U × Z))
def block (x : ℝ) (u : U) (z : Z) : Space U Z := WithLp.toLp 2 (x,WithLp.toLp 2 (u,z))
def site (P : U →L[ℝ] Z) (x : ℝ) (u : U) := block x ((2:ℝ) • u) (x • P u)
def center (b : ℝ) (v : U) : Space U Z := block 0 ((b/2) • v) 0
def query (v : U) : Space U Z := block 0 ((2:ℝ) • v) 0
def surface (k : ℝ) (P : U →L[ℝ] Z) : Set (Space U Z) :=
  {y | ∃ x u, x^2=level k (‖u‖^2) ∧ site P x u=y}

theorem site_sq (P : U →L[ℝ] Z) (x : ℝ) (u : U) :
    ‖site P x u‖^2=x^2+4*‖u‖^2+x^2*‖P u‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  change x*x + (⟪(2:ℝ) • u,(2:ℝ) • u⟫_ℝ + ⟪x • P u,x • P u⟫_ℝ) = _
  simp only [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem center_dot (P : U →L[ℝ] Z) (b x : ℝ) (u v : U) :
    ⟪site P x u,center (Z:=Z) b v⟫_ℝ=b*⟪u,v⟫_ℝ := by
  simp [site,block,center,real_inner_smul_left,real_inner_smul_right]
  ring

theorem physical_power (P : U →L[ℝ] Z) {k a x : ℝ} {u v : U}
    (leaf : x^2=level k (‖u‖^2)) (pole : a^2=level k (‖v‖^2)) (normv : ‖P v‖^2=‖v‖^2) :
    let c := center (Z:=Z) (slope k (‖v‖^2)) v
    dist (site P x u) c ^ 2 - dist (site P a v) c ^ 2 =
      slope k (‖v‖^2)*‖u-v‖^2 - bend k (‖u‖^2) (‖v‖^2)*(‖u‖^2-‖v‖^2)^2 -
      x^2*(‖u‖^2-‖P u‖^2) := by
  dsimp only
  simp only [dist_eq_norm,norm_sub_sq_real,site_sq,center_dot,real_inner_self_eq_norm_sq,normv]
  linarith only [radial_diff k (‖u‖^2) (‖v‖^2),radial_eq k _ x leaf,radial_eq k _ a pole]

theorem dropped_bound (P : U →L[ℝ] Z) {u v : U} {k x : ℝ} (k0 : 0≤k)
    (leaf : x^2=level k (‖u‖^2)) (vnorm : ‖P v‖^2=‖v‖^2) (ip : ⟪P u,P v⟫_ℝ=⟪u,v⟫_ℝ) :
    x^2*(‖u‖^2-‖P u‖^2)≤‖u-v‖^2 := by
  have eqn : ‖u‖^2-‖P u‖^2=‖u-v‖^2-‖P u-P v‖^2 := by
    simp only [norm_sub_sq_real,ip,vnorm]; ring
  have small : x^2≤1 := by unfold level at leaf; nlinarith [sq_nonneg ‖u‖,mul_nonneg k0 (sq_nonneg (‖u‖^2))]
  rw [eqn]
  calc
    _ ≤ x^2*‖u-v‖^2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right small (sq_nonneg ‖u-v‖)

theorem power_lower (P : U →L[ℝ] Z) {k a x : ℝ} {u v : U} (k0 : 0≤k) (k1 : k≤1)
    (vs : ‖v‖^2≤5/256) (pole : a^2=level k (‖v‖^2)) (leaf : x^2=level k (‖u‖^2))
    (normv : ‖P v‖^2=‖v‖^2) (ip : ⟪P u,P v⟫_ℝ=⟪u,v⟫_ℝ) (ne : u≠v) :
    let c := center (Z:=Z) (slope k (‖v‖^2)) v
    3/10*‖u-v‖^2 < dist (site P x u) c ^ 2-dist (site P a v) c ^ 2 := by
  dsimp only
  rw [physical_power P leaf pole normv]
  apply central_gap k0 k1 _ vs ne (dropped_bound P k0 leaf normv ip)
  unfold level at leaf
  nlinarith [sq_nonneg x,mul_nonneg k0 (sq_nonneg (‖u‖^2))]

theorem flat_power {a x : ℝ} {u v : U} (pole : a^2=1-‖v‖^2) (leaf : x^2=1-‖u‖^2) :
    let c := center (Z:=Z) 3 v
    dist (site (0:U→L[ℝ]Z) x u) c ^2-dist (site (0:U→L[ℝ]Z) a v) c ^2=3*‖u-v‖^2 := by
  dsimp only
  simp only [dist_eq_norm,norm_sub_sq_real,site_sq,center_dot,real_inner_self_eq_norm_sq,
    zero_apply,norm_zero,pole,leaf]
  ring

end Crossings.MovingProfileGeometry
