-- A finite atlas of explicit coordinates for a plane and a sphere with projected centre.
import Crossings.SubcriticalSecantsAvoidance

noncomputable section

namespace Crossings.SubcriticalSecantsCharts

open Finset Set Crossings.Secant Crossings.SubcriticalSecantsConstraints
open scoped InnerProductSpace BigOperators ContDiff

variable {d : ℕ}

private def split (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2*d) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def nvec (i : Fin d) (t : Site (2*d)) : Site d :=
  WithLp.toLp 2 fun j => if j=i then 1 else t (split d (.inl j))

private def cvec (i : Fin d) (t : Site (2*d)) : Site d :=
  WithLp.toLp 2 fun j => if j=i then
    -(∑ a ∈ univ.erase i, nvec i t a * t (split d (.inr a)))
    else t (split d (.inr j))

def chart (i : Fin d) : SpherePlaneChart d where
  normal := nvec i
  center := cvec i
  offset t := t (split d (.inl i))
  radius t := t (split d (.inr i))

private def pack (i : Fin d) (ν c : Site d) (h R : ℝ) : Site (2*d) :=
  WithLp.toLp 2 fun a => Sum.elim (fun j => if j=i then h else ν j)
    (fun j => if j=i then R else c j) ((split d).symm a)

private theorem recover_normal (i : Fin d) {ν c : Site d} {h R : ℝ} (unit : ν i=1) :
    (chart i).normal (pack i ν c h R) = ν := by
  ext j
  by_cases hj : j=i <;> simp [chart,nvec,pack,hj,unit]

private theorem recover_center (i : Fin d) {ν c : Site d} {h R : ℝ} (unit : ν i=1)
    (perp : ⟪ν,c⟫_ℝ=0) : (chart i).center (pack i ν c h R) = c := by
  have hnormal := recover_normal i (c:=c) (h:=h) (R:=R) unit
  change nvec i (pack i ν c h R) = ν at hnormal
  have hdot : ∑ j : Fin d, ν j*c j=0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm] using perp
  rw [← Finset.sum_erase_add _ _ (mem_univ i),unit,one_mul] at hdot
  ext j
  by_cases hj : j=i
  · subst j
    have he : (∑ a ∈ univ.erase i, nvec i (pack i ν c h R) a * pack i ν c h R (split d (.inr a))) =
        ∑ a ∈ univ.erase i, ν a*c a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hnormal]
      simp [pack,(mem_erase.mp ha).1]
    simp only [chart,cvec,WithLp.ofLp_toLp,eq_self,ite_true,he]
    linarith
  · simp [chart,cvec,pack,hj]

theorem covers {ν c : Site d} (nonzero : ν≠0) (perp : ⟪ν,c⟫_ℝ=0) (h R : ℝ) :
    ∃ i : Fin d, ∃ t : Site (2*d), ∃ a : ℝ, a ≠ 0 ∧ (chart i).normal t=a • ν ∧
      (chart i).center t=c ∧ (chart i).offset t=a*h ∧ (chart i).radius t=R := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, ν i≠0 := by
    by_contra! hn
    exact nonzero (by ext j; simpa using hn j)
  let a := (ν i)⁻¹
  have ha : a≠0 := inv_ne_zero hi
  have hn : (a • ν) i=1 := by simp [a,hi,PiLp.smul_apply]
  have ho : ⟪a • ν,c⟫_ℝ=0 := by simp [real_inner_smul_left,perp]
  refine ⟨i,pack i (a • ν) c (a*h) R,a,ha,recover_normal i hn,recover_center i hn ho,?_,?_⟩ <;>
    simp [chart,pack]

end Crossings.SubcriticalSecantsCharts
