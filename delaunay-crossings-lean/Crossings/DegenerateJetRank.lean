-- Independent value, gradient, Hessian-row and diagonal cubic constraints at one marked contact.
import Crossings.MinimumJet
import Crossings.SubcriticalSecantsJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

namespace Crossings.DegenerateJetRank

open Crossings.MinimumJet
open scoped ContDiff InnerProductSpace

private def polynomial (a b c d : ℝ) (t : ℝ) := a+b*t+c*t^2+d*t^3

private theorem polynomial_jets (a b c d : ℝ) :
    iteratedDeriv 1 (polynomial a b c d) 0=b ∧
    iteratedDeriv 2 (polynomial a b c d) 0=2*c ∧
    iteratedDeriv 3 (polynomial a b c d) 0=6*d := by
  have h (k : ℕ) (hk : 0<k) : iteratedDeriv k (polynomial a b c d) 0 =
      b*iteratedDeriv k (fun t : ℝ => t) 0 +
      c*iteratedDeriv k (fun t : ℝ => t^2) 0 +
      d*iteratedDeriv k (fun t : ℝ => t^3) 0 := by
    unfold polynomial
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_add hk]
    simp only [iteratedDeriv_const_mul_field]
    exact congrArg (fun y => y+c*iteratedDeriv k (fun t : ℝ => t^2) 0 + d*iteratedDeriv k (fun t : ℝ => t^3) 0) (iteratedDeriv_const_mul_field (n := k) (x := 0) b (fun t : ℝ => t))
  constructor
  · norm_num [h 1 (by decide),iteratedDeriv_fun_pow_zero,iteratedDeriv_fun_id_zero]
  constructor
  · norm_num [h 2 (by decide),iteratedDeriv_fun_pow_zero,iteratedDeriv_fun_id_zero]
    ring
  · norm_num [h 3 (by decide),iteratedDeriv_fun_pow_zero,iteratedDeriv_fun_id_zero]
    ring

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem scalar_row_surjective (x v : D) (e : D →L[ℝ] ℝ) (hv : e v = 1)
    (a b : ℝ) (L M : D →L[ℝ] ℝ) :
    ∃ f : D → ℝ, ContDiff ℝ ∞ f ∧ f x=a ∧ fderiv ℝ f x=L ∧
      fderiv ℝ (fderiv ℝ f) x v=M ∧ iteratedFDeriv ℝ 3 f x (fun _ => v)=b := by
  let f := fun z : D => a + L (z-x) +
    (e (z-x)*M (z-x)- M v/2*(e (z-x))^2) + b/6*(e (z-x))^3
  let Q := fun w : D => e w*M w - M v/2*(e w)^2
  let C := fun w : D => b/6*(e w)^3
  have hs : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have H (w : D) : (fun t : ℝ => f (x+t • w)) = polynomial a (L w) (Q w) (C w) := by
    funext t
    dsimp [f,Q,C,polynomial]
    rw [add_sub_cancel_left]
    simp only [map_smul,smul_eq_mul]
    ring
  have jets (w : D) :
      fderiv ℝ f x w=L w ∧ fderiv ℝ (fderiv ℝ f) x w w=2*Q w ∧
      iteratedFDeriv ℝ 3 f x (fun _ => w)=6*C w := by
    have HH := polynomial_jets a (L w) (Q w) (C w)
    rw [← H] at HH
    have he (k : ℕ) := deriv_on_line (x := x) w (n := k) (hs.contDiffAt.of_le (m := k) (by simp)) le_rfl
    simpa only [he,iteratedFDeriv_one_apply,iteratedFDeriv_two_apply] using HH
  let B := fderiv ℝ (fderiv ℝ f) x
  have hrow (w : D) : B v w = M w := by
    have hs' : ContDiffAt ℝ 2 f x := hs.contDiffAt.of_le (by simp)
    have symm : B w v = B v w := (hs'.isSymmSndFDerivAt (by norm_num)).eq w v
    have hdiag (u : D) : B u u = 2*Q u := (jets u).2.1
    have hh := hdiag (v+w)
    simp only [map_add,add_apply,symm,hdiag v,hdiag w] at hh
    dsimp [Q] at hh
    rw [map_add,map_add,hv] at hh
    nlinarith
  refine ⟨f,hs,by simp [f],ContinuousLinearMap.ext (fun w => (jets w).1),
    ContinuousLinearMap.ext hrow,?_⟩
  rw [(jets v).2.2]
  simp [C,hv]
  ring

theorem sphere_row_surjective {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E → F) (x v : E)
    (unit : ‖v‖=1) (c : F) (R : ℝ) (distinct : φ x ≠ c)
    (smooth : ContDiffAt ℝ ∞ φ x) (a b : ℝ) (L M : E →L[ℝ] ℝ) :
    ∃ Y : E → F, ContDiffAt ℝ ∞ Y x ∧
      let g := fun z => deriv (fun t : ℝ => ‖φ z+t • Y z-c‖^2-R^2) 0
      g x = a ∧ fderiv ℝ g x = L ∧ fderiv ℝ (fderiv ℝ g) x v = M ∧
        iteratedFDeriv ℝ 3 g x (fun _ => v) = b := by
  let e := innerSL ℝ v
  have hv : e v=1 := by simp [e,innerSL_apply_apply,unit]
  obtain ⟨f,hs,h0,h1,h2,h3⟩ := scalar_row_surjective x v e hv a b L M
  obtain ⟨Y,hY,hj⟩ := Crossings.SubcriticalSecantsJets.prescribe_sphere_jets
    φ c distinct smooth R f hs.contDiffAt
  let g := fun z => deriv (fun t : ℝ => ‖φ z+t • Y z-c‖^2-R^2) 0
  have hval : g x = f x := by
    simpa only [iteratedFDeriv_zero_apply] using congrArg (fun T => T (fun _ : Fin 0 => v)) (hj 0)
  have hgrad (w : E) : fderiv ℝ g x w = fderiv ℝ f x w := by
    simpa only [iteratedFDeriv_one_apply] using congrArg (fun T => T (fun _ : Fin 1 => w)) (hj 1)
  have hrow (w : E) : fderiv ℝ (fderiv ℝ g) x v w = fderiv ℝ (fderiv ℝ f) x v w := by
    simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using congrArg (fun T => T ![v,w]) (hj 2)
  exact ⟨Y,hY,hval.trans h0,(ContinuousLinearMap.ext hgrad).trans h1,
    (ContinuousLinearMap.ext hrow).trans h2,(congrArg (fun T => T (fun _ => v)) (hj 3)).trans h3⟩

end Crossings.DegenerateJetRank
