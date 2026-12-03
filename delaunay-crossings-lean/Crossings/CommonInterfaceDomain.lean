-- The regular locus and the ordinary-interface neighbourhoods together give a single open set before the density bounds, the sampling law and the selection rule are chosen.
import Crossings.GeometricInterfaceWalk

noncomputable section

namespace Crossings.CommonInterfaceDomain

open Set MeasureTheory MeasureTheory.Measure Crossings.Secant Crossings.RegularManifold
open Crossings.InterfaceTheorem Crossings.RegularTheorem Crossings.SamplingLaw
open Crossings.GeometricInterfaceWalk (PhysicalInterface classified PairEstimate)

variable {δ d : ℕ} {V : Set (Site d)} {ι : Type*}

def domain (atlas : EmbeddedAtlas (Site δ) V ι) : Set (Site d) :=
  regular atlas ∪ {q | CommonLocalWindow V q δ}

theorem domain_isOpen (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V) :
    IsOpen (domain atlas) := by
  refine (isOpen_regular atlas hV).union (isOpen_iff_mem_nhds.mpr ?_)
  intro q hq
  obtain ⟨U,ho,hq,hi,H⟩ := hq
  exact Filter.mem_of_superset (ho.mem_nhds hq) fun y hy => ⟨U,ho,hy,hi,H⟩

theorem domain_subset_interior (atlas : EmbeddedAtlas (Site δ) V ι) :
    domain atlas ⊆ interior (convexHull ℝ V) := by
  intro q hq
  rcases hq with h | ⟨U,_,h,hin,_⟩
  · exact h.1
  · exact hin h

theorem classified_subset_domain (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (hδ : 0 < δ) : classified atlas ⊆ domain atlas := by
  intro q hq
  change q ∈ regular atlas ∨ Nonempty (PhysicalInterface atlas q) at hq
  rcases hq with hr | hx
  · exact Or.inl hr
  · let x : PhysicalInterface atlas q := Classical.choice hx
    exact Or.inr (InterfaceProposition.proposition_A_1_uniform atlas hV hδ x.resonance
      q x.base x.minimal x.card x.rank x.cL x.cR x.rL x.rR x.hrL x.hrR x.distinctCenters
      x.emptyL x.emptyR x.pL x.pR x.extraL x.extraR x.distinctExtra x.contactsL x.contactsR
      x.ordinaryL x.ordinaryR)

theorem domain_subset_law_domain (atlas : EmbeddedAtlas (Site δ) V ι)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) : domain atlas ⊆ GenericInterfaceWalk.domain atlas m M := by
  intro q hq
  exact Or.elim hq Or.inl (fun h => Or.inr (h.specialize hm hM))

theorem compact_bound [Nonempty V] (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (hδ : 0 < δ) {Q : Set (Site d)} (hQ : IsCompact Q) (hsub : Q ⊆ domain atlas)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V d) (μ : Measure (Site d)) [IsProbabilityMeasure μ],
      OnSupport V δ μ m M → ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ Q →
      expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ))) :=
  GenericInterfaceWalk.compact_bound atlas hV hδ hm hM hQ (hsub.trans (domain_subset_law_domain atlas hm hM))

theorem ae_segment_bound {k : ℕ} {V : Set (Site (k+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V) (hδ : 0 < δ)
    (hnull : μH[(k:ℝ)] (interior (convexHull ℝ V) \ classified atlas) = 0) :
    ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      p.1 ∈ interior (convexHull ℝ V) → p.2 ∈ interior (convexHull ℝ V) →
      segment ℝ p.1 p.2 ⊆ domain atlas ∧ PairEstimate V δ p.1 p.2 := by
  have hzero := measure_mono_null (sdiff_subset_sdiff_right (classified_subset_domain atlas hV hδ)) hnull
  filter_upwards [ae_segment_subset_of_hausdorff_null isOpen_interior
    (convex_convexHull ℝ V).interior (domain_isOpen atlas hV) hzero] with p hp
  intro ha hb
  have hs := hp ha hb
  refine ⟨hs,?_⟩
  intro m M hm hM
  have hc : IsCompact (segment ℝ p.1 p.2) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨C,hC,N,H⟩ := compact_bound atlas hV hδ hc hs hm hM
  exact ⟨C,hC,N,fun rule μ _ hμ n hn => H rule μ hμ n hn p.1 p.2 Subset.rfl⟩

end Crossings.CommonInterfaceDomain
