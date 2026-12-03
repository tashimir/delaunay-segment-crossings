-- Direct verification of the regular- and interface-query criterion for a fixed support.
import Crossings.InterfaceWindowMoments
import Crossings.RegularWindowCompactMoments
import Crossings.CommonInterfaceDomain

noncomputable section
namespace Crossings.DeterministicSegmentCriterion

open Set MeasureTheory MeasureTheory.Measure Secant RegularManifold GeometricInterfaceWalk
open RegularTheorem SamplingLaw WindowWalk SegmentCount Occupancy
open scoped ENNReal

theorem fixed_embedding {k δ : ℕ} {ι : Type*} {V : Set (Site (k+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site δ) V ι) (compact : IsCompact V) (hδ : 0 < δ)
    (E : Set (Site (k+1))) (null : μH[(k:ℝ)] E = 0)
    (classify : ∀ q ∈ interior (convexHull ℝ V), q ∉ E →
      q ∈ regular atlas ∨ Nonempty (PhysicalInterface atlas q)) :
    ∃ G : Set (Site (k+1)), IsOpen G ∧ classified atlas ⊆ G ∧ G ⊆ interior (convexHull ℝ V) ∧
      μH[(k:ℝ)] (interior (convexHull ℝ V) \ G) = 0 ∧
      (∀ Q ⊆ G, IsCompact Q → ∀ m M p : ℝ, 0<m → 0<M → 1≤p →
        ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (k+1)) (μ : Measure (Site (k+1)))
          [IsProbabilityMeasure μ], OnSupport V δ μ m M → ∀ n ≥ N, ∀ a b : Site (k+1),
          segment ℝ a b ⊆ Q →
          expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ))) ∧
          eLpNorm (fun sample => ((hits (rule.cells n sample) (fun s => interior (simplex s))
            (segment ℝ a b)).card : ℝ)) (ENNReal.ofReal p) (sampleLaw μ n) ≤
            ENNReal.ofReal (C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ))))) ∧
      ∀ᵐ ab : Site (k+1) × Site (k+1) ∂(volume.prod volume),
        ab.1 ∈ interior (convexHull ℝ V) → ab.2 ∈ interior (convexHull ℝ V) →
        segment ℝ ab.1 ab.2 ⊆ G ∧ PairEstimate V δ ab.1 ab.2 := by
  have exceptions : μH[(k:ℝ)] (interior (convexHull ℝ V) \ classified atlas) = 0 := by
    refine measure_mono_null ?_ null
    intro q hq
    by_contra outside
    exact hq.2 (classify q hq.1 outside)
  obtain ⟨U,ho,ui,cl,moments⟩ := InterfaceWindowMoments.common_domain atlas compact hδ
  let G := U ∩ CommonInterfaceDomain.domain atlas
  have op : IsOpen G := ho.inter (CommonInterfaceDomain.domain_isOpen atlas compact)
  have includeClasses : classified atlas ⊆ G := fun q hq =>
    ⟨cl hq,CommonInterfaceDomain.classified_subset_domain atlas compact hδ hq⟩
  have hz : μH[(k:ℝ)] (interior (convexHull ℝ V) \ G) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right includeClasses) exceptions
  refine ⟨G,op,includeClasses,fun q hq => ui hq.1,hz,?_,?_⟩
  · intro Q sub hc m M p hm hM hp
    obtain ⟨A,hA,N,hA'⟩ := CommonInterfaceDomain.compact_bound atlas compact hδ hc
      (fun q hq => (sub hq).2) hm hM
    obtain ⟨B,_,L,hB'⟩ := RegularWindowCompactMoments.compact_estimate hp compact.isClosed.measurableSet hc
      (fun q hq => moments m M p hm hM hp (sub hq).1)
    refine ⟨max A B,hA.trans_le (le_max_left ..),max N L,?_⟩
    intro rule μ _ hμ n hn a b hs
    have scale : 0 ≤ 1+dist a b*(n:ℝ)^(1/(δ:ℝ)) := by positivity
    exact ⟨(hA' rule μ hμ n ((le_max_left N L).trans hn) a b hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) scale),
      (hB' rule μ hμ n ((le_max_right N L).trans hn) a b hs).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) scale))⟩
  · filter_upwards [ae_segment_subset_of_hausdorff_null isOpen_interior
      (convex_convexHull ℝ V).interior op hz,
      CommonInterfaceDomain.ae_segment_bound atlas compact hδ exceptions] with ab stay mean
    intro a b
    exact ⟨stay a b,(mean a b).2⟩

end Crossings.DeterministicSegmentCriterion
