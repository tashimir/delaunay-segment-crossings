-- Polynomial formulas for the second and third derivatives of squared sphere power.
import Crossings.FlatContactIncidence
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Crossings.SpherePowerJetFormulas

open Filter
open scoped ContDiff InnerProductSpace Topology

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : D → E} {x : D}

def power (f : D → E) (c : E) (R : ℝ) (x : D) : ℝ := ‖f x-c‖^2-R^2

theorem first (h : DifferentiableAt ℝ f x) (c : E) (R : ℝ) (v : D) :
    fderiv ℝ (power f c R) x v = 2*⟪f x-c, fderiv ℝ f x v⟫_ℝ := by
  rw [show fderiv ℝ (power f c R) x = _ from (((h.hasFDerivAt.sub_const c).norm_sq).sub_const (R^2)).fderiv]
  simp [two_mul,inner_sub_left]

private theorem applied {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : D → B} (h : ContDiffAt ℝ 2 g x) (v w : D) :
    fderiv ℝ (fun y => fderiv ℝ g y w) x v = fderiv ℝ (fderiv ℝ g) x v w := by
  have der : DifferentiableAt ℝ (fderiv ℝ g) x := (h.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiableAt (by norm_num)
  exact congrArg (fun A : D →L[ℝ] B => A v) (der.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv |>.trans (by simp)

theorem hessian (h : ContDiffAt ℝ 2 f x) (c : E) (R : ℝ) (v w : D) :
    fderiv ℝ (fderiv ℝ (power f c R)) x v w =
      2*(⟪f x-c, fderiv ℝ (fderiv ℝ f) x v w⟫_ℝ + ⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℝ) := by
  have hp : ContDiffAt ℝ 2 (power f c R) x := (((h.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const)
  have equiv : (fun y => fderiv ℝ (power f c R) y w) =ᶠ[𝓝 x]
      (fun y => 2*⟪f y-c,fderiv ℝ f y w⟫_ℝ) := by
    filter_upwards [h.eventually (by norm_num)] with y hy
    exact first (hy.differentiableAt (by norm_num)) c R w
  have d := h.differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (fderiv ℝ f) x := (h.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiableAt (by norm_num)
  have dw := d2.clm_apply (differentiableAt_const w)
  have g := (d.sub_const c).inner ℝ dw
  rw [← applied hp, equiv.fderiv_eq, (g.hasFDerivAt.const_mul 2).fderiv]
  change 2*(fderiv ℝ (fun y => ⟪f y-c, fderiv ℝ f y w⟫_ℝ) x v) = _
  rw [fderiv_inner_apply ℝ (d.sub_const c) dw, applied h]
  rw [(d.hasFDerivAt.sub_const c).fderiv]

private theorem cubic_step {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : D → B} (h : ContDiffAt ℝ 3 g x) (v : D) :
    iteratedFDeriv ℝ 3 g x (fun _ => v) =
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ g) y v v) x v := by
  have d : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 g) x := h.differentiableAt_iteratedFDeriv (by norm_num)
  rw [d.iteratedFDeriv_succ_apply_left']
  simp [iteratedFDeriv_two_apply,Fin.tail]

theorem cubic (h : ContDiffAt ℝ 3 f x) (c : E) (R : ℝ) (v : D) :
    iteratedFDeriv ℝ 3 (power f c R) x (fun _ => v) =
      2*(⟪f x-c, iteratedFDeriv ℝ 3 f x (fun _ => v)⟫_ℝ +
        3*⟪fderiv ℝ f x v, fderiv ℝ (fderiv ℝ f) x v v⟫_ℝ) := by
  have hp : ContDiffAt ℝ 3 (power f c R) x := (((h.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const)
  let g := fun y => fderiv ℝ f y v
  let g2 := fun y => fderiv ℝ (fderiv ℝ f) y v v
  have h2 : ContDiffAt ℝ 2 f x := h.of_le (by norm_num)
  have equiv : (fun y => fderiv ℝ (fderiv ℝ (power f c R)) y v v) =ᶠ[𝓝 x]
      (fun y => 2*(⟪f y-c,g2 y⟫_ℝ+⟪g y,g y⟫_ℝ)) := by
    filter_upwards [h2.eventually (by norm_num)] with y hy
    exact hessian hy c R v v
  have d := h.differentiableAt (by norm_num)
  have d2 := h.fderiv_right (by norm_num : (2:WithTop ℕ∞)+1≤3)
  have dg : DifferentiableAt ℝ g x := (d2.differentiableAt (by norm_num)).clm_apply (differentiableAt_const v)
  have dg2 : DifferentiableAt ℝ g2 x :=
    ((d2.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const v) |>.clm_apply (differentiableAt_const v)
  have a := (d.sub_const c).inner ℝ dg2
  have b := dg.inner ℝ dg
  have ab : DifferentiableAt ℝ (fun y => ⟪f y-c,g2 y⟫_ℝ+⟪g y,g y⟫_ℝ) x := a.add b
  rw [cubic_step hp, equiv.fderiv_eq, (ab.hasFDerivAt.const_mul 2).fderiv]
  change 2*(fderiv ℝ (fun y => ⟪f y-c,g2 y⟫_ℝ+⟪g y,g y⟫_ℝ) x v) = _
  rw [fderiv_fun_add a b]
  simp only [add_apply,fderiv_inner_apply ℝ (d.sub_const c) dg2,fderiv_inner_apply ℝ dg dg]
  rw [(d.hasFDerivAt.sub_const c).fderiv,← cubic_step h,show fderiv ℝ g x v=g2 x from applied h2 v v]
  rw [real_inner_comm (g2 x) (g x)]
  dsimp only [g,g2]
  ring

end Crossings.SpherePowerJetFormulas
