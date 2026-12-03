-- The physical exceptional-set estimates on a single residual class of embeddings.
import Crossings.SoCG.ContactDimensions
import Crossings.GenericSegmentMoments

noncomputable section
namespace Crossings.SoCG.ContactDimensions

open Set Function Filter MeasureTheory MeasureTheory.Measure Secant RegularManifold
open GenericManifoldTheorem SmoothEmbeddingSpace
open scoped ENNReal Topology ContDiff Manifold

def Table {δ k : ℕ} {V : Set (Site (k+1))} {I : Type*}
    (A : EmbeddedAtlas (Site (δ+1)) V I) : Prop :=
  (∀ Q, dimH (OrdinaryLocus.exceptional A.chart Q) ≤ ((k-1 : ℕ) : ℝ≥0∞)) ∧
  (∀ r ≤ k+1, let count := (r+1)*((δ+1)+1)
    let d := k+1
    dimH (SubcriticalSecantsPhysical.bad r V) ≤ ((d-1-(max d count-min d count) : ℕ) : ℝ≥0∞) ∧
      ((SubcriticalSecantsPhysical.bad r V).Nonempty → count≤2*d-1)) ∧
  (∀ r : ℕ, (SubcriticalSecantsPhysical.bad r V).Nonempty → r≤k+1) ∧
  (∀ r : ℕ, k+1=(r+1)*((δ+1)+1) →
    dimH (ExtraContactsPhysical.bad r V ∪ CoplanarContactPhysical.bad r V) ≤ ((k-1 : ℕ) : ℝ≥0∞) ∧
    μH[(k:ℝ)] (SubcriticalSecants.deficient r V)=0) ∧
  (¬ ((δ+1)+1) ∣ (k+1) → μH[(k:ℝ)] (interior (convexHull ℝ V) \ regular A)=0 ∧
    ∀ᵐ ab : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      ab.1∈interior (convexHull ℝ V) → ab.2∈interior (convexHull ℝ V) →
      segment ℝ ab.1 ab.2 ⊆ regular A)

private theorem geometry {δ k : ℕ} {V : Set (Site (k+1))} {I : Type*} [Countable I]
    (A : EmbeddedAtlas (Site (δ+1)) V I) (compact : IsCompact V) (dim : δ+1<k+1)
    (smooth : ∀ a, ContDiffOn ℝ 3 (ExtraContactsPhysical.patch A a) (A.chart a).source)
    (tests : FixedEmbeddingTests.Tests A) : Table A := by
  refine ⟨flat_queries A smooth tests.flat, fun r hr => deficient_queries A compact tests hr,
    ?_, ?_, fun hn => nonresonant A compact dim hn smooth tests⟩
  · rintro r ⟨q,_,_,F,_,_,rep,card,_⟩
    classical
    obtain ⟨G,sub,minG,ind⟩ := RegularContacts.minimal_subset rep.1
    have subF : G ⊆ F := Finset.coe_subset.mp sub
    have same : G=F := by
      by_contra ne
      exact rep.2 G (lt_of_le_of_ne subF ne) minG.1
    subst F
    have size : G.card ≤ k+2 := by
      simpa [finrank_euclideanSpace] using ind.card_le_finrank_succ.trans
        (Nat.succ_le_succ (vectorSpan ℝ (range ((↑) : G → Site (k+1)))).finrank_le)
    omega
  · intro r critical
    refine ⟨?_,(IncidenceCarriers.deficient A compact (Nat.succ_pos _) critical).null⟩
    rw [dimH_union]
    exact sup_le (two_extra_queries A tests critical) (coplanar_extra_queries A tests critical)

theorem generic_table {δ k : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Site (δ+1)) X] [IsManifold 𝓘(ℝ,Site (δ+1)) ∞ X]
    (dim : δ+1<k+1) :
    ∀ᶠ p in residual (SmoothEmbedding (δ+1) (k+1) X),
      Table (ContactDomains.imageAtlas (chart (δ:=δ+1) (S:=centers (δ+1) X))
        (covers (δ:=δ+1)) (coordinates p)) := by
  let C := chart (δ:=δ+1) (S:=centers (δ+1) X)
  let e : SmoothEmbedding (δ+1) (k+1) X ≃ₜ Embeddings C (Site (k+1)) := coordinateHomeomorph
  have generic := GenericSegmentMoments.generic_tests C (covers (δ:=δ+1)) dim
  obtain ⟨sets,op,dense,count,sub⟩ := mem_residual_iff.mp generic
  let _ : Countable sets := count
  have every : ∀ᶠ p in residual (SmoothEmbedding (δ+1) (k+1) X), ∀ t : sets, e p∈t.val :=
    eventually_countable_forall.mpr fun t => residual_of_dense_open
      ((op _ t.property).preimage e.continuous) ((dense _ t.property).preimage e.isOpenMap)
  filter_upwards [every] with p hp
  exact geometry _ (isCompact_range (e p).property.1.continuous) dim
    (fun i => ((e p).val.smooth i).of_le (by simp)) (sub (a:=e p) (fun t ht => hp ⟨t,ht⟩))

def codimensionTwo {δ k : ℕ} {V : Set (Site (k+1))} {I : Type*}
    (A : EmbeddedAtlas (Site (δ+1)) V I) : Set (Site (k+1)) :=
  OrdinaryLocus.exceptional A.chart univ ∪ ⋃ r : ℕ,
    if (r+1)*((δ+1)+1)<k+1 then SubcriticalSecants.secants r V
    else if k+1<(r+1)*((δ+1)+1) then SubcriticalSecantsPhysical.bad r V
    else (ExtraContactsPhysical.bad r V ∪ CoplanarContactPhysical.bad r V)

theorem codimension_two_union {δ k : ℕ} {V : Set (Site (k+1))} {I : Type*}
    (A : EmbeddedAtlas (Site (δ+1)) V I) (compact : IsCompact V) (table : Table A) :
    dimH (codimensionTwo A) ≤ ((k-1 : ℕ) : ℝ≥0∞) := by
  unfold codimensionTwo
  rw [dimH_union,dimH_iUnion]
  refine sup_le (table.1 _) (iSup_le fun r => ?_)
  split_ifs with lo hi
  · apply (SubcriticalSecants.secants_dimH_le A compact r).trans
    exact_mod_cast (show (r+1)*(δ+1)+r ≤ k-1 by
      rw [Nat.mul_add (r+1) (δ+1) 1, Nat.mul_one] at lo; omega)
  · rcases (SubcriticalSecantsPhysical.bad r V).eq_empty_or_nonempty with empty | nonempty
    · simp [empty]
    · apply (table.2.1 r (table.2.2.1 r nonempty)).1.trans
      exact_mod_cast (show k+1-1-(max (k+1) ((r+1)*((δ+1)+1))-min (k+1) ((r+1)*((δ+1)+1))) ≤ k-1 by
        rw [max_eq_right hi.le,min_eq_left hi.le]; omega)
  · exact (table.2.2.2.1 r (by omega)).1

theorem nonresonant_dimension {δ k : ℕ} {V : Set (Site (k+1))} {I : Type*}
    (A : EmbeddedAtlas (Site (δ+1)) V I) (compact : IsCompact V) (dim : δ+1<k+1)
    (table : Table A) (nodiv : ¬ ((δ+1)+1) ∣ (k+1)) :
    dimH (interior (convexHull ℝ V) \ regular A) ≤ ((k-1 : ℕ) : ℝ≥0∞) := by
  have e : GenericClassification.exceptionalSet A = codimensionTwo A := by
    unfold GenericClassification.exceptionalSet codimensionTwo
    congr 1
    apply iUnion_congr
    intro r
    unfold GenericClassification.badAt
    split_ifs with lo hi
    · rfl
    · rfl
    · exact False.elim (nodiv ⟨r+1,by rw [mul_comm]; omega⟩)
  apply (dimH_mono (t:=codimensionTwo A) ?_).trans (codimension_two_union A compact table)
  rintro q ⟨inside,out⟩
  by_contra missing
  rw [←e] at missing
  rcases GenericClassification.classified_of_not_exceptional A compact dim inside missing with
    reg | other
  · exact out reg
  · obtain ⟨iface⟩ := (show Nonempty (GeometricInterfaceWalk.PhysicalInterface A q) from other)
    exact nodiv ⟨iface.r+1,by rw [mul_comm]; exact iface.resonance⟩

end Crossings.SoCG.ContactDimensions
