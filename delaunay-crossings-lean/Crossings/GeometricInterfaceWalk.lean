-- A common geometric domain for all sampling laws.
import Crossings.InterfaceProposition
import Crossings.GenericInterfaceWalk

noncomputable section

namespace Crossings.GeometricInterfaceWalk

open Set Metric MeasureTheory MeasureTheory.Measure
open Crossings.Secant Crossings.RegularManifold Crossings.RegularContacts Crossings.OrdinaryLocus
open Crossings.RegularTheorem Crossings.SamplingLaw

variable {δ d : ℕ} {V : Set (Site d)} {ι : Type*}

structure PhysicalInterface (atlas : EmbeddedAtlas (Site δ) V ι) (q : Site d) where
  r : ℕ
  resonance : d = (r+1)*(δ+1)
  base : Finset (Site d)
  minimal : MinimalRep q base
  card : base.card = r+1
  rank : Module.finrank ℝ (contactSpan (tangent V) (base : Set (Site d))) = d-1
  cL : Site d
  cR : Site d
  rL : ℝ
  rR : ℝ
  hrL : 0 ≤ rL
  hrR : 0 ≤ rR
  distinctCenters : cL ≠ cR
  emptyL : Disjoint V (ball cL rL)
  emptyR : Disjoint V (ball cR rR)
  pL : V
  pR : V
  extraL : (pL : Site d) ∉ base
  extraR : (pR : Site d) ∉ base
  distinctExtra : pL ≠ pR
  contactsL : V ∩ Metric.sphere cL rL = insert (pL : Site d) (base : Set (Site d))
  contactsR : V ∩ Metric.sphere cR rR = insert (pR : Site d) (base : Set (Site d))
  ordinaryL : ∀ y : V, (y : Site d) ∈ Metric.sphere cL rL → Ordinary atlas.chart (cL,rL) y
  ordinaryR : ∀ y : V, (y : Site d) ∈ Metric.sphere cR rR → Ordinary atlas.chart (cR,rR) y

theorem PhysicalInterface.localWindow {atlas : EmbeddedAtlas (Site δ) V ι} {q : Site d}
    (x : PhysicalInterface atlas q) (hV : IsCompact V) (hδ : 0 < δ)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) : InterfaceTheorem.LocalWindow V q δ m M :=
  InterfaceProposition.proposition_A_1 atlas hV hδ x.resonance q x.base x.minimal x.card x.rank
    x.cL x.cR x.rL x.rR x.hrL x.hrR x.distinctCenters x.emptyL x.emptyR x.pL x.pR
    x.extraL x.extraR x.distinctExtra x.contactsL x.contactsR x.ordinaryL x.ordinaryR hm hM

def classified (atlas : EmbeddedAtlas (Site δ) V ι) : Set (Site d) :=
  regular atlas ∪ {q | Nonempty (PhysicalInterface atlas q)}

def domain (atlas : EmbeddedAtlas (Site δ) V ι) : Set (Site d) :=
  interior (interior (convexHull ℝ V) ∩ classified atlas)

theorem domain_isOpen (atlas : EmbeddedAtlas (Site δ) V ι) : IsOpen (domain atlas) :=
  isOpen_interior

theorem domain_subset (atlas : EmbeddedAtlas (Site δ) V ι) :
    domain atlas ⊆ interior (convexHull ℝ V) ∩ classified atlas := interior_subset

theorem subset_domain_iff {atlas : EmbeddedAtlas (Site δ) V ι} {G : Set (Site d)} (ho : IsOpen G) :
    G ⊆ domain atlas ↔ G ⊆ interior (convexHull ℝ V) ∩ classified atlas :=
  ⟨fun h => h.trans (domain_subset atlas), fun h => ho.subset_interior_iff.mpr h⟩

theorem classified_subset_window_domain (atlas : EmbeddedAtlas (Site δ) V ι)
    (hV : IsCompact V) (hδ : 0 < δ) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    classified atlas ⊆ GenericInterfaceWalk.domain atlas m M := by
  intro q hq
  exact Or.elim hq Or.inl (fun hx => Nonempty.elim (α := PhysicalInterface atlas q) hx
    (fun x => Or.inr (PhysicalInterface.localWindow x hV hδ hm hM)))

theorem domain_subset_window_domain (atlas : EmbeddedAtlas (Site δ) V ι)
    (hV : IsCompact V) (hδ : 0 < δ) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    domain atlas ⊆ GenericInterfaceWalk.domain atlas m M :=
  fun _ h => classified_subset_window_domain atlas hV hδ hm hM ((domain_subset atlas h).2)

theorem compact_bound [Nonempty V] (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (hδ : 0 < δ) {Q : Set (Site d)} (hQ : IsCompact Q) (hclass : Q ⊆ classified atlas)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V d) (μ : Measure (Site d)) [IsProbabilityMeasure μ],
      OnSupport V δ μ m M → ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ Q →
      expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ))) :=
  GenericInterfaceWalk.compact_bound atlas hV hδ hm hM hQ
    (hclass.trans (classified_subset_window_domain atlas hV hδ hm hM))

def PairEstimate (V : Set (Site d)) (δ : ℕ) (a b : Site d) : Prop :=
  ∀ m M : ℝ, 0 < m → 0 < M → ∃ C > (0:ℝ), ∃ N : ℕ,
    ∀ (rule : Selection V d) (μ : Measure (Site d)) [IsProbabilityMeasure μ],
      OnSupport V δ μ m M → ∀ n ≥ N,
      expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ)))

theorem ae_segment_bound_of_classification {k : ℕ} {V : Set (Site (k+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V) (hδ : 0 < δ)
    {G : Set (Site (k+1))} (hG : IsOpen G) (hclass : G ⊆ classified atlas)
    (hzero : μH[(k:ℝ)] (interior (convexHull ℝ V) \ G) = 0) :
    ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      p.1 ∈ interior (convexHull ℝ V) → p.2 ∈ interior (convexHull ℝ V) →
      segment ℝ p.1 p.2 ⊆ G ∧ PairEstimate V δ p.1 p.2 := by
  filter_upwards [ae_segment_subset_of_hausdorff_null isOpen_interior
    (convex_convexHull ℝ V).interior hG hzero] with p hp
  intro ha hb
  have hs := hp ha hb
  refine ⟨hs, ?_⟩
  intro m M hm hM
  have hc : IsCompact (segment ℝ p.1 p.2) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨C,hC,N,H⟩ := compact_bound atlas hV hδ hc (hs.trans hclass) hm hM
  exact ⟨C,hC,N,fun rule μ _ hμ n hn => H rule μ hμ n hn p.1 p.2 Subset.rfl⟩

theorem ae_segment_bound {k : ℕ} {V : Set (Site (k+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V) (hδ : 0 < δ)
    (hzero : μH[(k:ℝ)] (interior (convexHull ℝ V) \ domain atlas) = 0) :
    ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      p.1 ∈ interior (convexHull ℝ V) → p.2 ∈ interior (convexHull ℝ V) →
      segment ℝ p.1 p.2 ⊆ domain atlas ∧ PairEstimate V δ p.1 p.2 :=
  ae_segment_bound_of_classification atlas hV hδ (domain_isOpen atlas)
    (fun _ h => ((domain_subset atlas) h).2) hzero

end Crossings.GeometricInterfaceWalk
