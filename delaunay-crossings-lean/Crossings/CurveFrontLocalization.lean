-- Exclusion on the front arc for the power of a sphere after an affine correction.
import Crossings.CurveQuarticTaylor
import Crossings.CurveQuartet
import Crossings.SupportSlopes

noncomputable section
namespace Crossings.CurveFrontLocalization
open Set Metric CircleGeometry CurveQuarticTaylor SupportSlopes
open scoped ContDiff InnerProductSpace

theorem curvature {F a : ℝ×ℝ → ℝ} {T U K : Set ℝ} (h : Contact F a T U)
    (compact : IsCompact K) (sub : K⊆T) {m : ℝ} (hm : 0<m) (pos : ∀ t∈K, m≤a (t,t)) :
    ∃ r>0, ∀ t∈K, ∀ u∈U, dist u t<r → 6*m*(u-t)^2 ≤ spatialJet 2 F (t,u) := by
  obtain ⟨r,hr,bd⟩ := uniform_quartic h compact sub (show 0<6*m by positivity)
  refine ⟨r,hr,?_⟩
  intro t ht u hu close
  by_cases same : u=t
  · subst u
    have sm : ContDiffOn ℝ ∞ (fun y => F (t,y)) U :=
      fun x hx => ((h.smooth t (sub ht) x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    have z := (CircleGeometry.exact_contact_derivatives h.op h.cv (h.sub (sub ht))
      (k:=4) (sm.of_le (by simp)) (h.coeff t (sub ht)) (h.factor t (sub ht))).1 2 (by decide)
    simp [spatialJet,z]
  · have q := (bd t ht u same close).2
    rw [Real.dist_eq,abs_lt] at q
    apply (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr same))).mp
    linarith [pos t ht]

theorem front {F a : ℝ×ℝ → ℝ} {T U K : Set ℝ} (h : Contact F a T U)
    (compact : IsCompact K) (sub : K⊆T) {m : ℝ} (hm : 0<m) (pos : ∀ t∈K, m≤a (t,t)) :
    ∃ r>0, ∀ t∈K, ∀ (S : Set ℝ), Convex ℝ S → S⊆U → (∀ u∈S, dist u t<r) →
      ∀ (b v acc : ℝ → Space), (∀ u∈S, HasDerivAt b (v u) u) →
      (∀ u∈S, HasDerivAt v (acc u) u) → ∀ (A : Plane Space) (B C w ξ f g : ℝ),
      (∀ u∈S, ‖acc u‖≤B) → 0≤B → ‖A.grad‖≤C*(w^3)^2 →
      0<w → 0<ξ → ξ*w^2≤f-t → f<g → 3*(C*B)*w^2<6*m*ξ^2 →
      f∈S → g∈S → F (t,f)=A.eval (b f) → F (t,g)=A.eval (b g) →
      ∀ u∈S, u<f ∨ g<u → 0<F (t,u)-A.eval (b u) := by
  obtain ⟨r,hr,bound⟩ := curvature h compact sub hm pos
  refine ⟨r,hr,?_⟩
  intro t ht S cv si near b v acc b' v' A B C w ξ f g bdd bp grad wp xp xf fg small hf hg zf zg
  let V := fun u => F (t,u)
  have sm (u : ℝ) (hu : u∈S) : ContDiffAt ℝ ∞ V u :=
    (h.smooth t (sub ht) u (si hu)).comp u (contDiffAt_const.prodMk contDiffAt_id)
  let D := fun u => deriv V u-⟪A.grad,v u⟫_ℝ
  let DD := fun u => deriv (deriv V) u-⟪A.grad,acc u⟫_ℝ
  have d1 (u) (hu : u∈S) : HasDerivAt (fun j => V j-A.eval (b j)) (D u) u :=
    ((sm u hu).differentiableAt (by simp)).hasDerivAt.sub
      (((innerSL ℝ A.grad).hasFDerivAt.comp_hasDerivAt u (b' u hu)).add_const _)
  have sd (u) (hu : u∈S) : ContDiffAt ℝ ∞ (deriv V) u := by
    have sj := (spatialJet_smooth (h.smooth t (sub ht) u (si hu)) 1).comp u
      (contDiffAt_const (c:=t) |>.prodMk contDiffAt_id)
    simpa [Function.comp_def,spatialJet,V] using sj
  have d2 (u) (hu : u∈S) : HasDerivAt D (DD u) u :=
    ((sd u hu).differentiableAt (by simp)).hasDerivAt.sub
      ((innerSL ℝ A.grad).hasFDerivAt.comp_hasDerivAt u (v' u hu))
  have lower (u) (hu : u∈S) : 6*m*(u-t)^2-C*B*(w^3)^2 ≤ DD u := by
    have x := bound t ht u (si hu) (near u hu)
    have y := (real_inner_le_norm A.grad (acc u)).trans (mul_le_mul grad (bdd u hu) (norm_nonneg _) (grad.trans' (norm_nonneg _)))
    change _ ≤ deriv (deriv V) u-⟪A.grad,acc u⟫_ℝ
    have id : spatialJet 2 F (t,u)=deriv (deriv V) u := by simp [spatialJet,iteratedDeriv_succ,V]
    rw [id] at x
    linarith
  have marg (x : ℝ) (ix : ξ*w^2≤x-t) := CurveQuartet.positive_root_margin
    (a:=6*m) (C:=C*B) (by positivity) wp xp ix small
  exact (CurveQuartet.front_exclusion cv (show 0≤6*m by positivity) d1 d2 lower hf hg fg
    (sub_eq_zero.mpr zf) (sub_eq_zero.mpr zg) (marg f xf) (marg g (by linarith))).2.2
end Crossings.CurveFrontLocalization
