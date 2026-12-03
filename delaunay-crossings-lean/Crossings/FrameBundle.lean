-- All bases and barycentric contact lists above a compact set of regular queries.
import Crossings.RegularContacts
import Mathlib.Analysis.InnerProductSpace.Orthonormal

noncomputable section

namespace Crossings.FrameBundle

open Set Metric Crossings.SupportFamily Crossings.RegularContacts
open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Config (V Q : Set E) (r δ : ℕ) :=
  family V Q × (Fin r → V) × (Fin r → Icc (0:ℝ) 1) × (Fin r → Fin δ → sphere (0:E) 1)

def admissible {V Q : Set E} {r δ : ℕ} (T : E → Submodule ℝ E) :
    Set (Config V Q r δ) :=
  {z | (∀ i, dist (z.2.1 i : E) z.1.val.2.1 = z.1.val.2.2) ∧
    (∑ i, (z.2.2.1 i : ℝ)) = 1 ∧
    (∑ i, (z.2.2.1 i : ℝ) • (z.2.1 i : E)) = z.1.val.1 ∧
    (∀ i j, (z.2.2.2 i j : E) ∈ T (z.2.1 i)) ∧
    (∀ i, Orthonormal ℝ (fun j => (z.2.2.2 i j : E)))}

theorem isCompact_admissible {V Q : Set E} (hV : IsCompact V) (hQ : IsCompact Q)
    (hi : Q ⊆ interior (convexHull ℝ V)) (T : E → Submodule ℝ E)
    (hT : IsClosed {p : E × E | p.1 ∈ V ∧ p.2 ∈ T p.1}) (r δ : ℕ) :
    IsCompact (admissible (V:=V) (Q:=Q) (r:=r) (δ:=δ) T) := by
  classical
  have : CompactSpace (family V Q) := isCompact_iff_compactSpace.mp (isCompact_family hV hQ hi)
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  apply IsClosed.isCompact
  unfold admissible
  simp only [ofPred_and, ofPred_forall, orthonormal_iff_ite]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
    (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) (IsClosed.inter ?_ ?_)))
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have h : {z : Config V Q r δ | (z.2.2.2 i j : E) ∈ T (z.2.1 i)} =
        (fun z : Config V Q r δ => ((z.2.1 i : E), (z.2.2.2 i j : E))) ⁻¹' {p | p.1 ∈ V ∧ p.2 ∈ T p.1} := by
      ext z
      exact ⟨fun hz => ⟨(z.2.1 i).property,hz⟩, fun hz => hz.2⟩
    rw [h]
    exact hT.preimage (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_eq (by fun_prop) continuous_const

def signed {δ : ℕ} (u : Fin δ → E) (j : Fin δ × Bool) : E := if j.2 then -u j.1 else u j.1

theorem uniform_enclosure {V Q : Set E} (hV : IsCompact V) (hQ : IsCompact Q)
    (hi : Q ⊆ interior (convexHull ℝ V)) (T : E → Submodule ℝ E)
    (hT : IsClosed {p : E × E | p.1 ∈ V ∧ p.2 ∈ T p.1}) (r δ : ℕ) (hδ : 0 < δ)
    (hdim : ∀ x ∈ V, Module.finrank ℝ (T x) = δ)
    (hreg : ∀ z ∈ family V Q, ∀ F : Finset E, ↑F ⊆ V ∩ sphere z.2.1 z.2.2 →
      MinimalRep z.1 F → contactSpan T F = ⊤) :
    ∃ ε > (0:ℝ), ∃ γ > (0:ℝ), ∀ C ≥ (0:ℝ), ∃ t₀ > (0:ℝ),
      ∀ z ∈ admissible (V:=V) (Q:=Q) (r:=r) (δ:=δ) T, ∀ t ∈ Ioc (0:ℝ) t₀,
        ∀ S : Set E, S.Finite →
        (∀ i j, ∃ a ∈ S, ‖((z.2.1 i : E) - z.1.val.1 +
          t • signed (fun l => (z.2.2.2 i l : E)) j) - a‖ ≤ ε*t + C*t^2) →
        closedBall 0 (γ*t) ⊆ convexHull ℝ S := by
  classical
  have : Nonempty (Fin δ) := ⟨⟨0,hδ⟩⟩
  let p := fun (z : Config V Q r δ) i => (z.2.1 i : E) - z.1.val.1
  let w := fun (z : Config V Q r δ) i => (z.2.2.1 i : ℝ)
  let e := fun (z : Config V Q r δ) i j => signed (fun l => (z.2.2.2 i l : E)) j
  apply exists_uniform_sampled_witness_ball (isCompact_admissible hV hQ hi T hT r δ) p w e
  · intro i; dsimp [p]; fun_prop
  · intro i; dsimp [w]; fun_prop
  · rintro i ⟨j,b⟩; cases b <;> dsimp [e,signed] <;> fun_prop
  · exact fun z _ i => (z.2.2.1 i).property.1
  · exact fun z hz => hz.2.1
  · intro z hz
    dsimp [p,w]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hz.2.1, one_smul, hz.2.2.1, sub_self]
  · rintro z _ i ⟨j,b⟩
    refine ⟨(j,!b), ?_⟩
    cases b <;> simp [e,signed]
  · intro z hz
    apply span_positive_of_minimal (q:=z.1.val.1) (contacts:= V ∩ sphere z.1.val.2.1 z.1.val.2.2)
      (T:=T) (p:=fun i => (z.2.1 i : E)) (w:=w z) (e:=e z)
    · exact hreg z.1.val z.1.property
    · exact fun i => (z.2.2.1 i).property.1
    · exact hz.2.1
    · exact hz.2.2.1
    · exact fun i _ => ⟨(z.2.1 i).property,hz.1 i⟩
    · intro i _
      let b := fun j => (z.2.2.2 i j : E)
      have hsub : Submodule.span ℝ (range b) ≤ T (z.2.1 i) :=
        Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hz.2.2.2.1 i j)
      have heq : Submodule.span ℝ (range b) = T (z.2.1 i) := by
        apply Submodule.eq_of_le_of_finrank_eq hsub
        rw [finrank_span_eq_card (hz.2.2.2.2 i).linearIndependent, Fintype.card_fin, hdim _ (z.2.1 i).property]
      rw [← heq]
      apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨(j,false),rfl⟩

end Crossings.FrameBundle
