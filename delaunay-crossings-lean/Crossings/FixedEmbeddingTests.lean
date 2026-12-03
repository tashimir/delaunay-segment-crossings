-- The crossing bound for a fixed embedded manifold under four differential tests.
import Crossings.GenericClassification
import Crossings.FlatContactPhysical

noncomputable section
namespace Crossings.FixedEmbeddingTests

open Set Function MeasureTheory MeasureTheory.Measure Secant RegularManifold
open RegularContacts RegularTheorem GeometricInterfaceWalk

variable {k δ : ℕ} {I : Type*} {V : Set (Site (k+1))}

structure Tests (A : EmbeddedAtlas (Site (δ+1)) V I) : Prop where
  flat : ∀ r : ℕ, r≤k+2 → ∀ (a : Fin (r+1) → I) (m : Fin (r+1)) (j : FlatContactPhysical.DirIndex δ),
    ∀ z∈FlatContactPhysical.incidence A a m j,
    let f := FlatContactIncidence.equations (fun i => ExtraContactsPhysical.patch A (a i)) m
      (FlatContactPhysical.direction j)
    ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z)
  supercritical : ∀ r : ℕ, r≤k+1 → k+1<(r+1)*((δ+1)+1) →
    ∀ (a : Fin (r+1) → I) (b : Fin (k+1)) z, z∈SubcriticalSecantsPhysical.incidence A a b →
    let f := SubcriticalSecantsConstraints.equations (SubcriticalSecantsPhysical.maps A a)
      (SubcriticalSecantsCharts.chart b)
    ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z)
  twoExtra : ∀ r : ℕ, k+1=(r+1)*((δ+1)+1) →
    ∀ (a : Fin (r+1) → I) (b : Fin 2 → I) z, z∈ExtraContactsPhysical.incidence A a b →
    let f := ExtraContacts.twoTests (fun i => ExtraContactsPhysical.patch A (a i))
      (fun i => ExtraContactsPhysical.patch A (b i))
    ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z)
  coplanarExtra : ∀ r : ℕ, k+1=(r+1)*((δ+1)+1) →
    ∀ (a : Fin (r+1) → I) b j z, z∈CoplanarContactPhysical.incidence A a b j →
    let f := CoplanarContactPhysical.tests A a b j
    ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z)

private theorem minimal_card {q : Site (k+1)} {F : Finset (Site (k+1))} (rep : MinimalRep q F) :
    F.card≤k+2 := by
  classical
  obtain ⟨G,hG,minG,ind⟩ := minimal_subset rep.1
  have sub : G ⊆ F := Finset.coe_subset.mp hG
  have eq : G=F := by
    by_contra ne
    exact rep.2 G (lt_of_le_of_ne sub ne) minG.1
  subst F
  simpa [finrank_euclideanSpace] using ind.card_le_finrank_succ.trans
    (Nat.succ_le_succ (vectorSpan ℝ (range ((↑) : G → Site (k+1)))).finrank_le)

theorem carriers [Countable I] (hk : 0<k) (A : EmbeddedAtlas (Site (δ+1)) V I)
    (smooth : ∀ a, ContDiffOn ℝ 3 (ExtraContactsPhysical.patch A a) (A.chart a).source)
    (tests : Tests A) : GenericClassification.PhysicalCarriers A where
  flat := FlatContactPhysical.carrier hk A smooth tests.flat univ
  supercritical r hi := by
    by_cases small : r≤k+1
    · exact IncidenceCarriers.physical_sphere_plane hk A hi (tests.supercritical r small hi)
    · refine ⟨∅,?_,isCompact_empty.isSigmaCompact,measure_empty⟩
      rintro q ⟨_,_,F,_,_,rep,card,_⟩
      have := minimal_card rep
      omega
  twoExtra r critical := IncidenceCarriers.physical_two_extra hk A (tests.twoExtra r critical)
  coplanarExtra r critical := CoplanarContactPhysical.carrier hk critical A (tests.coplanarExtra r critical)

def CommonWalk (V : Set (Site (k+1))) (l : ℕ) : Prop :=
  ∃ G : Set (Site (k+1)), IsOpen G ∧ G⊆interior (convexHull ℝ V) ∧
    μH[(k:ℝ)] (interior (convexHull ℝ V) \ G)=0 ∧
    (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0<m → 0<M →
      ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (k+1))
        (μ : Measure (Site (k+1))) [IsProbabilityMeasure μ], SamplingLaw.OnSupport V l μ m M →
        ∀ n ≥ N, ∀ a b : Site (k+1), segment ℝ a b ⊆ Q →
          expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(l:ℝ)))) ∧
    ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      p.1∈interior (convexHull ℝ V) → p.2∈interior (convexHull ℝ V) →
      segment ℝ p.1 p.2 ⊆ G ∧ PairEstimate V l p.1 p.2

theorem common_walk [Countable I] [Nonempty V] (A : EmbeddedAtlas (Site (δ+1)) V I)
    (compact : IsCompact V) (dim : δ+1<k+1)
    (smooth : ∀ a, ContDiffOn ℝ 3 (ExtraContactsPhysical.patch A a) (A.chart a).source)
    (tests : Tests A) : CommonWalk V (δ+1) :=
  GenericClassification.common_open_walk A compact (Nat.succ_pos _) dim
    (carriers (by omega) A smooth tests)

end Crossings.FixedEmbeddingTests
