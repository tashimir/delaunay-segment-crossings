-- Higher moments for segments in the same generic open region as the first-moment bound.
import Crossings.GenericManifoldTheorem
import Crossings.RegularWindowCompactMoments
import Crossings.InterfaceWindowMoments

noncomputable section
namespace Crossings.GenericSegmentMoments

open Set Filter Function Topology Secant SmoothEmbeddingSpace MeasureTheory MeasureTheory.Measure Metric
open RegularTheorem SamplingLaw WindowWalk SegmentCount Occupancy
open scoped Topology ContDiff Manifold ENNReal

def MomentBound {d : ℕ} (V : Set (Site d)) (δ : ℕ) (G : Set (Site d)) : Prop :=
  ∀ Q ⊆ G, IsCompact Q → ∀ m M p : ℝ, 0 < m → 0 < M → 1 ≤ p →
    ∃ C > (0:ℝ), ∀ (rule : Selection V d) (μ : Measure (Site d)) [IsProbabilityMeasure μ],
      OnSupport V δ μ m M → ∀ n : ℕ, ∀ a b : Site d, segment ℝ a b ⊆ Q →
      eLpNorm (fun sample => ((hits (rule.cells n sample) (fun s => interior (simplex s))
        (segment ℝ a b)).card : ℝ)) (ENNReal.ofReal p) (sampleLaw μ n) ≤
      ENNReal.ofReal (C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ))))

private theorem small_sample {d : ℕ} {V : Set (Site d)} (rule : Selection V d)
    (μ : Measure (Site d)) [IsProbabilityMeasure μ] (meas : MeasurableSet V) (supp : μ Vᶜ = 0)
    {N n : ℕ} (small : n ≤ N) (a b : Site d) (p : ℝ≥0∞) :
    eLpNorm (fun sample => ((hits (rule.cells n sample) (fun s => interior (simplex s))
      (segment ℝ a b)).card : ℝ)) p (sampleLaw μ n) ≤ ENNReal.ofReal ((2:ℝ)^N) := by
  classical
  obtain ⟨_,ms⟩ := MeasurableSimplices.measurable_ball_and_segment_counts (fun I : Finset (Fin n) => I)
    (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)
  have measurableCount := (aemeasurable_restrict_of_measurable_subtype
    (f := fun sample => ((hits (rule.cells n sample) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ))
    (μ := sampleLaw μ n) (measurableSet_samplesIn meas n) (ms a b)).aestronglyMeasurable
  rw [restrict_eq_self_of_ae_mem (ae_samplesIn μ supp n)] at measurableCount
  have bound : ∀ᵐ sample ∂sampleLaw μ n, ‖((hits (rule.cells n sample) (fun s => interior (simplex s))
      (segment ℝ a b)).card : ℝ)‖ ≤ ((2:ℝ)^N) := by
    filter_upwards [ae_samplesIn μ supp n] with sample hsample
    have sub : rule.cells n sample ⊆ (Finset.univ : Finset (Finset (Fin n))).image
        (fun I => MeasurableSimplices.sampledVertices I sample) := by
      intro s hs
      obtain ⟨I,_,hi⟩ := (rule.encodes n sample hsample s).mp hs
      exact Finset.mem_image.mpr ⟨I,Finset.mem_univ _,hi⟩
    have card : (rule.cells n sample).card ≤ 2^n := (Finset.card_le_card sub).trans (by
      simpa using (Finset.card_image_le (f := fun I => MeasurableSimplices.sampledVertices I sample)
        (s := (Finset.univ : Finset (Finset (Fin n)))) ))
    have hit : (hits (rule.cells n sample) (fun s => interior (simplex s)) (segment ℝ a b)).card ≤ 2^N :=
      Finset.card_filter_le .. |>.trans (card.trans (Nat.pow_le_pow_right (by decide) small))
    simpa only [Real.norm_eq_abs, Nat.abs_cast]
      using (show ((hits (rule.cells n sample) (fun s => interior (simplex s))
        (segment ℝ a b)).card : ℝ) ≤ (2:ℝ)^N by exact_mod_cast hit)
  simpa using (eLpNorm_le_of_ae_bound (p:=p) measurableCount bound)

section Residual
open PhysicalResidual ResidualChartBlocks

variable {ι X : Type*} [Countable ι] [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
variable {δ k : ℕ} (C : ι → OpenPartialHomeomorph (Site (δ+1)) X)

omit [Nonempty X] in

theorem generic_tests (cover : ∀ x, ∃ i, x∈(C i).target) (dim : δ+1<k+1) :
    ∀ᶠ p in residual (Embeddings C (Site (k+1))),
      FixedEmbeddingTests.Tests (ContactDomains.imageAtlas C cover p) := by
  have f := eventually_countable_forall.mpr (fun i : Flat ι δ k =>
    residual_on_open cover (ContactDomains.flat_open C i.2.1 i.2.2.2) (PhysicalFlatAnalysis.flat C i))
  have h := eventually_countable_forall.mpr (fun i : High ι δ k =>
    residual_on_open cover (ContactDomains.base_open C i.2.1) (PhysicalNonflatAnalysis.high C dim i))
  have t := eventually_countable_forall.mpr (fun i : Two ι δ k =>
    residual_on_open cover (ContactDomains.two_open C i.2.1 i.2.2) (PhysicalNonflatAnalysis.two C i))
  have b := eventually_countable_forall.mpr (fun i : Plane ι δ k =>
    residual_on_open cover (ContactDomains.coplanar_open C i.2.1 i.2.2.1) (PhysicalNonflatAnalysis.plane C i))
  filter_upwards [f,h,t,b] with emb hf hh ht hb
  constructor
  · intro r hr a m j z hz
    let i : Flat ι δ k := ⟨⟨r,by omega⟩,a,m,j⟩
    obtain ⟨domain,zero⟩ := (ContactDomains.flat_incidence C cover emb a m j z).mp hz
    exact hf i z domain zero
  · intro r hr hi a j z hz
    let i : High ι δ k := ⟨⟨⟨r,by omega⟩,hi⟩,a,j⟩
    obtain ⟨domain,zero⟩ := (ContactDomains.base_incidence C cover emb a j z).mp hz
    exact hh i z domain zero
  · intro r hr a b z hz
    let i : Two ι δ k := ⟨⟨r,hr⟩,a,b⟩
    obtain ⟨domain,zero⟩ := (ContactDomains.two_incidence C cover emb a b z).mp hz
    exact ht i z domain zero
  · intro r hr a b j z hz
    let i : Plane ι δ k := ⟨⟨r,hr⟩,a,b,j⟩
    obtain ⟨domain,zero⟩ := (ContactDomains.coplanar_incidence C cover emb a b j z).mp hz
    exact hb i z domain zero

end Residual

def CommonMomentWalk {d : ℕ} (V : Set (Site d)) (δ : ℕ) : Prop :=
  ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ V) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c : ℕ → Site d, ∃ r : ℕ → ℝ,
      (∀ i, 0 < r i) ∧ interior (convexHull ℝ V) \ G ⊆ ⋃ i, ball (c i) (r i) ∧
      Summable (fun i => r i^(d-1)) ∧ (∑' i, r i^(d-1)) < ε) ∧
    (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0<m → 0<M →
      ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V d)
        (μ : Measure (Site d)) [IsProbabilityMeasure μ], OnSupport V δ μ m M →
        ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ Q →
          expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ)))) ∧
    MomentBound V δ G ∧
    ∀ᵐ ab : Site d × Site d ∂(volume.prod volume),
      ab.1 ∈ interior (convexHull ℝ V) → ab.2 ∈ interior (convexHull ℝ V) →
      segment ℝ ab.1 ab.2 ⊆ G ∧ GeometricInterfaceWalk.PairEstimate V δ ab.1 ab.2

open RegularManifold in
private theorem common_walk {k δ : ℕ} {I : Type*} {V : Set (Site (k+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V) (hk : 0 < k) (hδ : 0 < δ)
    (null : μH[(k:ℝ)] (interior (convexHull ℝ V) \ GeometricInterfaceWalk.classified atlas)=0)
    (domain : ∃ U : Set (Site (k+1)), IsOpen U ∧ U ⊆ interior (convexHull ℝ V) ∧
      GeometricInterfaceWalk.classified atlas ⊆ U ∧ ∀ m M p : ℝ, 0<m → 0<M → 1≤p →
      U ⊆ RegularWindowMoments.good V (k+1) δ m M p) : CommonMomentWalk V δ := by
  obtain ⟨U,uopen,uinner,inside,good⟩ := domain
  let G := U ∩ CommonInterfaceDomain.domain atlas
  have op : IsOpen G := uopen.inter (CommonInterfaceDomain.domain_isOpen atlas compact)
  have sub : G ⊆ interior (convexHull ℝ V) := fun _ hx => uinner hx.1
  have has : GeometricInterfaceWalk.classified atlas ⊆ G := fun q hq =>
    ⟨inside hq,CommonInterfaceDomain.classified_subset_domain atlas compact hδ hq⟩
  have zero : μH[(k:ℝ)] (interior (convexHull ℝ V) \ G) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right has) null
  refine ⟨G,op,sub,fun ε hε => ?_,?_,?_,?_⟩
  · exact HausdorffBallCover.open_balls hk zero hε
  · intro Q hQ hc m M hm hM
    exact CommonInterfaceDomain.compact_bound atlas compact hδ hc
      (fun q hq => (hQ hq).2) hm hM
  · intro Q hQ hc m M p hm hM hp
    obtain ⟨B,hB,N,H⟩ := RegularWindowCompactMoments.compact_estimate hp compact.isClosed.measurableSet hc
      (fun q hq => good m M p hm hM hp (hQ hq).1)
    let C := max B ((2:ℝ)^N)
    refine ⟨C,hB.trans_le (le_max_left ..),?_⟩
    intro rule μ _ hμ n a b hs
    have scale : 0 ≤ dist a b*(n:ℝ)^(1/(δ:ℝ)) := mul_nonneg dist_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases large : N ≤ n
    · exact (H rule μ hμ n large a b hs).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith)))
    · refine (small_sample rule μ compact.isClosed.measurableSet hμ.1 (by omega : n≤N) a b _).trans ?_
      exact ENNReal.ofReal_le_ofReal ((le_max_right B _).trans (le_mul_of_one_le_right
        (hB.trans_le (le_max_left ..)).le (by linarith)))
  · filter_upwards [ae_segment_subset_of_hausdorff_null isOpen_interior
        (convex_convexHull ℝ V).interior op zero,
      CommonInterfaceDomain.ae_segment_bound atlas compact hδ null] with ab avoids pairs
    intro ha hb
    exact ⟨avoids ha hb,(pairs ha hb).2⟩

private theorem chart_generic {ι X : Type*} [Countable ι] [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [Nonempty X] {δ k : ℕ} (C : ι → OpenPartialHomeomorph (Site (δ+1)) X)
    (cover : ∀ x, ∃ i, x∈(C i).target) (dim : δ+1 < k+1) :
    ∀ᶠ emb in residual (Embeddings C (Site (k+1))), CommonMomentWalk (range emb.val.f) (δ+1) := by
  filter_upwards [generic_tests C cover dim] with emb tests
  let atlas := ContactDomains.imageAtlas C cover emb
  let _ : Nonempty (range emb.val.f) := ⟨⟨_,mem_range_self (Classical.arbitrary X)⟩⟩
  have compact := isCompact_range emb.property.1.continuous
  have carriers := FixedEmbeddingTests.carriers (by omega : 0<k) atlas
    (fun i => (emb.val.smooth i).of_le (by simp)) tests
  have null := GenericClassification.unclassified_null atlas compact (Nat.succ_pos _) dim carriers
  exact common_walk atlas compact (by omega) (Nat.succ_pos _) null
    (InterfaceWindowMoments.common_domain atlas compact (Nat.succ_pos _))

open GenericManifoldTheorem in

theorem generic_segment_moments {d h : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Site h) X] [IsManifold 𝓘(ℝ,Site h) ∞ X]
    (positive : 0<h) (dim : h<d) (base : SmoothEmbedding h d X) :
    ∀ᶠ emb in residual (SmoothEmbedding h d X), CommonMomentWalk (range emb.f) h := by
  cases h with
  | zero => omega
  | succ l =>
    cases d with
    | zero => omega
    | succ k =>
      have : Nonempty X := by
        classical
        by_contra empty
        have no : range base.f = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ ⟨y,_⟩ => empty ⟨y⟩)
        have full := base.full
        rw [no,AffineSubspace.span_empty] at full
        exact bot_ne_top full
      let C := chart (δ:=l+1) (S:=centers (l+1) X)
      let e : SmoothEmbedding (l+1) (k+1) X ≃ₜ Embeddings C (Site (k+1)) := coordinateHomeomorph
      have generic := chart_generic C (covers (δ:=l+1)) dim
      obtain ⟨sets,op,dense,count,sub⟩ := mem_residual_iff.mp generic
      let _ : Countable sets := count
      have every : ∀ᶠ emb in residual (SmoothEmbedding (l+1) (k+1) X), ∀ t : sets, e emb∈t.val :=
        eventually_countable_forall.mpr fun t => residual_of_dense_open
          ((op _ t.property).preimage e.continuous) ((dense _ t.property).preimage e.isOpenMap)
      filter_upwards [every] with emb he
      change CommonMomentWalk (range (e emb).val.f) (l+1)
      apply sub (a:=e emb)
      exact fun t ht => he ⟨t,ht⟩

end Crossings.GenericSegmentMoments
