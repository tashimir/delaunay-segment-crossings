-- Ambient projections and a local inverse to each sheet of a moving-contact profile.
import Crossings.MovingProfileHessian

noncomputable section
namespace Crossings.MovingProfileCoordinates
open Set Filter Real MovingProfilePower MovingProfileGeometry MovingProfileHessian
open scoped Topology ContDiff

variable (U Z : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def first : Space U Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (WithLp 2 (U×Z))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (U×Z))).toContinuousLinearMap

def param : Space U Z →L[ℝ] U :=
  (1/2:ℝ) • ((ContinuousLinearMap.fst ℝ U Z).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ U Z).toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ ℝ (WithLp 2 (U×Z))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (U×Z))).toContinuousLinearMap)))

variable {U Z}

@[simp] theorem first_site (P : U →L[ℝ] Z) (x : ℝ) (u : U) : first U Z (site P x u)=x := rfl

@[simp] theorem param_site (P : U →L[ℝ] Z) (x : ℝ) (u : U) : param U Z (site P x u)=u := by
  change (1/2:ℝ) • ((2:ℝ) • u) = u
  rw [smul_smul]
  norm_num

theorem sheet_smooth (P : U →L[ℝ] Z) (k sign : ℝ) (v : U) (pos : 0<level k (‖v‖^2)) :
    ContDiffAt ℝ ∞ (sheet P k sign) v := by
  let L := fun u : U => level k (‖u‖^2)
  have ns : ContDiff ℝ ∞ (fun u : U => ‖u‖^2) := contDiff_id.norm_sq ℝ
  have ll : ContDiff ℝ ∞ L := (contDiff_const.sub ns).sub ((contDiff_const.mul (ns.pow 2)).div_const 2)
  let X := fun u => sign*sqrt (L u)
  have sm : ContDiffAt ℝ ∞ X v := contDiffAt_const.mul (ll.contDiffAt.sqrt pos.ne')
  let A := (WithLp.prodContinuousLinearEquiv 2 ℝ U Z).symm
  let B := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (U×Z))).symm
  have mid : ContDiffAt ℝ ∞ (fun u : U => (2:ℝ) • u) v := contDiffAt_const.smul contDiffAt_id
  have inner : ContDiffAt ℝ ∞ (fun u : U => A ((2:ℝ) • u, X u • P u)) v := A.toContinuousLinearMap.contDiff.contDiffAt.comp v
    (mid.prodMk (sm.smul P.contDiff.contDiffAt))
  exact B.toContinuousLinearMap.contDiff.contDiffAt.comp v (sm.prodMk inner)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [NormedSpace ℝ D] in
theorem factor {φ : D → Space U Z} {z : D} (P : U →L[ℝ] Z) {k sign : ℝ} {v : U}
    (sgn : sign^2=1) (pos : 0<level k (‖v‖^2)) (cont : ContinuousAt φ z)
    (base : φ z=sheet P k sign v) (on : ∀ᶠ y in 𝓝 z, φ y∈surface k P) :
    φ =ᶠ[𝓝 z] (sheet P k sign) ∘ ((param U Z) ∘ φ) := by
  have value : 0 < sign * first U Z (φ z) := by
    rw [base,sheet,first_site,←mul_assoc,←sq,sgn,one_mul]
    exact sqrt_pos.mpr pos
  have same := continuousAt_const.eventually_lt
    (continuousAt_const.mul ((first U Z).continuous.continuousAt.comp cont)) value
  filter_upwards [on,same] with y hy hsign
  obtain ⟨x,u,leaf,eq⟩ := hy
  change φ y = sheet P k sign (param U Z (φ y))
  change 0 < sign * first U Z (φ y) at hsign
  rw [←eq,first_site] at hsign
  rw [←eq,param_site,sheet,←leaf,sqrt_sq_eq_abs]
  congr 1
  have choice := sq_eq_sq_iff_eq_or_eq_neg.mp (show sign^2=(1:ℝ)^2 by simpa using sgn)
  rcases choice with h | h
  · subst sign
    simp [abs_of_pos (by simpa using hsign : 0<x)]
  · subst sign
    simp [abs_of_neg (by linarith : x<0)]

theorem param_deriv_injective {φ : D → Space U Z} {z : D} (P : U →L[ℝ] Z) {k sign : ℝ} {v : U}
    (sgn : sign^2=1) (pos : 0<level k (‖v‖^2)) (diff : DifferentiableAt ℝ φ z)
    (base : φ z=sheet P k sign v) (on : ∀ᶠ y in 𝓝 z, φ y∈surface k P)
    (inj : Function.Injective (fderiv ℝ φ z)) :
    Function.Injective (fderiv ℝ ((param U Z) ∘ φ) z) := by
  let g := (param U Z) ∘ φ
  have g0 : g z = v := by simp [g,base,sheet]
  have dg : DifferentiableAt ℝ g z := (param U Z).differentiableAt.comp z diff
  have ds : DifferentiableAt ℝ (sheet P k sign) (g z) := by
    rw [g0]; exact (sheet_smooth P k sign v pos).differentiableAt (by simp)
  have chain := fderiv_comp z ds dg
  have eq := (factor P sgn pos diff.continuousAt base on).fderiv_eq (𝕜:=ℝ)
  intro a b hab
  apply inj
  rw [eq,chain]
  exact congrArg (fderiv ℝ (sheet P k sign) (g z)) hab

end Crossings.MovingProfileCoordinates
