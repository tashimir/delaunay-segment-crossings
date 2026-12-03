-- Residual sets and density of generic embeddings.
import Crossings.SoCG.ContactMultiplicity
import Crossings.SoCG.REG
import Crossings.SoCG.GEN
import Mathlib.Topology.Baire.Lemmas

noncomputable section
namespace Crossings.SoCG.GenericTable

open Set Filter Function MeasureTheory MeasureTheory.Measure Metric
open Crossings.Secant (Site)
open Crossings.GenericManifoldTheorem (SmoothEmbedding chart centers covers coordinates)
open scoped ENNReal NNReal Topology ContDiff Manifold

theorem residual_is_printed_definition {Y : Type*} [TopologicalSpace Y] (P : Y → Prop) :
    (∀ᶠ y in residual Y, P y) ↔ ∃ S : Set (Set Y), (∀ t ∈ S, IsOpen t) ∧ (∀ t ∈ S, Dense t) ∧
      S.Countable ∧ ⋂₀ S ⊆ {y | P y} :=
  mem_residual_iff

theorem generic_dense {Y : Type*} [TopologicalSpace Y] [BaireSpace Y] {P : Y → Prop}
    (h : ∀ᶠ y in residual Y, P y) (U : Set Y) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, P y := by
  obtain ⟨S, -, dense, hS⟩ := eventually_residual.mp h
  obtain ⟨y, hyU, hyS⟩ := dense.inter_open_nonempty U hU hne
  exact ⟨y, hyU, hS y hyS⟩

section Baire
variable {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X]

theorem theorem_1_1_in_every_open [BaireSpace (SmoothEmbedding δ d X)] (hδ : 1 ≤ δ) (hδd : δ < d)
    (U : Set (SmoothEmbedding δ d X)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p ∈ U, ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ (range p.f)) ∧
      μH[((d - 1 : ℕ) : ℝ)] (interior (convexHull ℝ (range p.f)) \ G) = 0 ∧
      (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0 < m → 0 < M →
        ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) d)
          (μ : Measure (Site d)) [IsProbabilityMeasure μ],
          SamplingLaw.OnSupport (range p.f) δ μ m M →
          ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ Q →
            RegularTheorem.expected rule μ n a b ≤
              C * (1 + dist a b * (n:ℝ) ^ (1 / (δ:ℝ)))) := by
  obtain ⟨p, hpU, G, op, sub, null, est, -⟩ :=
    generic_dense (Crossings.SoCG.theorem_1_1 hδ hδd hne.some) U hU hne
  exact ⟨p, hpU, G, op, sub, null, est⟩

end Baire

theorem table_formula (d count : ℕ) (h1 : 1 ≤ count) (h2 : count ≤ 2 * d - 1) :
    (((d - 1 - (max d count - min d count) : ℕ)) : ℤ) = (d:ℤ) - 1 - |(d:ℤ) - (count:ℤ)| := by
  rcases le_total d count with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by omega : (d:ℤ) - (count:ℤ) ≤ 0)]
    omega
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by omega : (0:ℤ) ≤ (d:ℤ) - (count:ℤ))]
    omega

theorem formula_eq_min (d count : ℤ) :
    d - 1 - |d - count| = min (count - 1) (2 * d - count - 1) := by
  rcases le_total d count with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring

theorem formula_codim_two (d count : ℤ) (h : count ≠ d) : d - 1 - |d - count| ≤ d - 2 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith

theorem formula_nonneg (d count : ℤ) (h1 : 1 ≤ count) (h2 : count ≤ 2 * d - 1) :
    0 ≤ d - 1 - |d - count| := by
  rcases le_total d count with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem codim_two_null {δ k : ℕ} {V : Set (Site (k+1))} {I : Type*}
    (A : RegularManifold.EmbeddedAtlas (Site (δ+1)) V I) (compact : IsCompact V)
    (table : ContactDimensions.Table A) (hk : 1 ≤ k) :
    μH[(k:ℝ)] (ContactDimensions.codimensionTwo A) = 0 := by
  have h := ContactDimensions.codimension_two_union A compact table
  have hlt : dimH (ContactDimensions.codimensionTwo A) < ((k:ℝ≥0) : ℝ≥0∞) := by
    refine h.trans_lt ?_
    rw [ENNReal.coe_natCast]
    exact_mod_cast (by omega : k - 1 < k)
  have := hausdorffMeasure_of_dimH_lt hlt
  rwa [NNReal.coe_natCast] at this

theorem nonresonant_B2_gives_1_1 {δ k : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Site (δ+1)) X] [IsManifold 𝓘(ℝ, Site (δ+1)) ∞ X]
    (dim : δ+1 < k+1) (nodiv : ¬ ((δ+1)+1) ∣ (k+1)) :
    ∀ᶠ p in residual (SmoothEmbedding (δ+1) (k+1) X),
      IsOpen (RegularManifold.regular (ContactDomains.imageAtlas
        (chart (δ:=δ+1) (S:=centers (δ+1) X)) (covers (δ:=δ+1)) (coordinates p))) ∧
      RegularManifold.regular (ContactDomains.imageAtlas
        (chart (δ:=δ+1) (S:=centers (δ+1) X)) (covers (δ:=δ+1)) (coordinates p)) ⊆
        interior (convexHull ℝ (range p.f)) ∧
      μH[(k:ℝ)] (interior (convexHull ℝ (range p.f)) \ RegularManifold.regular
        (ContactDomains.imageAtlas (chart (δ:=δ+1) (S:=centers (δ+1) X)) (covers (δ:=δ+1))
          (coordinates p))) = 0 ∧
      (∀ Q ⊆ RegularManifold.regular (ContactDomains.imageAtlas
          (chart (δ:=δ+1) (S:=centers (δ+1) X)) (covers (δ:=δ+1)) (coordinates p)),
        IsCompact Q → ∀ m M : ℝ, 0 < m → 0 < M →
        ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) (k+1))
          (μ : Measure (Site (k+1))) [IsProbabilityMeasure μ],
          SamplingLaw.OnSupport (range p.f) (δ+1) μ m M →
          ∀ n ≥ N, ∀ a b : Site (k+1), segment ℝ a b ⊆ Q →
            RegularTheorem.expected rule μ n a b ≤
              C * (1 + dist a b * (n:ℝ) ^ (1 / ((δ+1 : ℕ) : ℝ)))) ∧
      ∀ᵐ q : Site (k+1) × Site (k+1) ∂(volume.prod volume),
        q.1 ∈ interior (convexHull ℝ (range p.f)) → q.2 ∈ interior (convexHull ℝ (range p.f)) →
        segment ℝ q.1 q.2 ⊆ RegularManifold.regular (ContactDomains.imageAtlas
          (chart (δ:=δ+1) (S:=centers (δ+1) X)) (covers (δ:=δ+1)) (coordinates p)) := by
  filter_upwards [ContactDimensions.generic_table (X := X) dim] with p table
  have := Crossings.SoCG.GEN.nonempty_source p
  have hV : IsCompact (range p.f) := isCompact_range p.embedding.continuous
  have hne : (range p.f).Nonempty := range_nonempty _
  obtain ⟨null, pairs⟩ := table.2.2.2.2 nodiv
  refine ⟨RegularManifold.isOpen_regular _ hV, fun q hq => hq.1, null, ?_, pairs⟩
  intro Q hQ hc m M hm hM
  obtain ⟨C, hC, N, h⟩ :=
    (Crossings.SoCG.theorem_B_2 (ContactDomains.imageAtlas (chart (δ:=δ+1) (S:=centers (δ+1) X))
      (covers (δ:=δ+1)) (coordinates p)) hV hne (by omega) (by omega) hm hM).1 Q hQ hc
  exact ⟨C, hC, N, fun rule μ _ hμ n hn a b hs => (h rule μ hμ n hn a b hs).2⟩

theorem minimalRep_affineIndependent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : E} {F : Finset E} (rep : Crossings.RegularContacts.MinimalRep q F) :
    AffineIndependent ℝ ((↑) : F → E) := by
  obtain ⟨G, hG, minG, ind⟩ := Crossings.RegularContacts.minimal_subset rep.1
  have sub : G ⊆ F := Finset.coe_subset.mp hG
  have eq : G = F := by
    by_contra ne
    exact rep.2 G (lt_of_le_of_ne sub ne) minG.1
  subst eq
  exact ind

theorem generic_combined {δ k : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Site (δ+1)) X] [IsManifold 𝓘(ℝ, Site (δ+1)) ∞ X]
    (dim : δ+1 < k+1) (base : SmoothEmbedding (δ+1) (k+1) X) :
    ∀ᶠ p in residual (SmoothEmbedding (δ+1) (k+1) X),
      (∃ G : Set (Site (k+1)), IsOpen G ∧ G ⊆ interior (convexHull ℝ (range p.f)) ∧
        μH[(((k+1) - 1 : ℕ) : ℝ)] (interior (convexHull ℝ (range p.f)) \ G) = 0) ∧
      ContactMultiplicity.ContactBound (range p.f) ∧
      ContactDimensions.Table (ContactDomains.imageAtlas (chart (δ:=δ+1) (S:=centers (δ+1) X))
        (covers (δ:=δ+1)) (coordinates p)) := by
  filter_upwards [Crossings.SoCG.theorem_1_1 (by omega) dim base,
    ContactMultiplicity.generic_contact_bound (δ:=δ) (k:=k) (M:=X),
    ContactDimensions.generic_table (X := X) dim] with p h0 h1 h2
  obtain ⟨G, op, sub, null, -⟩ := h0
  exact ⟨⟨G, op, sub, null⟩, h1, h2⟩

end Crossings.SoCG.GenericTable
