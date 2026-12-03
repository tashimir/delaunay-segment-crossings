-- Generic crossings on a smooth manifold.
import Crossings.GenericManifoldTheorem
import Crossings.GenericSegmentMoments
import Crossings.DeterministicSegmentCriterion
import Crossings.SurfaceCounts
import Crossings.ContactDomains
import Crossings.HausdorffBallCover
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

noncomputable section

namespace Crossings.SoCG.GEN

open Set Filter Function MeasureTheory MeasureTheory.Measure Metric
open Crossings.Secant (Site)
open Crossings.GenericManifoldTheorem (SmoothEmbedding)
open scoped ENNReal NNReal Topology ContDiff Manifold

theorem hausdorff_null_of_covers {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {k : ℕ} (hk : 0 < k) {S : Set Y}
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℕ → Y, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      S ⊆ ⋃ i, ball (c i) (r i) ∧ Summable (fun i => r i ^ k) ∧ (∑' i, r i ^ k) < ε) :
    μH[(k:ℝ)] S = 0 := by
  choose c r pos cover summ small using
    fun n : ℕ => h ((1 / ((n:ℝ) + 1)) ^ k) (by positivity)
  have rad (n i : ℕ) : r n i < 1 / ((n:ℝ) + 1) := by
    have h1 : r n i ^ k ≤ ∑' j, r n j ^ k :=
      (summ n).le_tsum i (fun j _ => pow_nonneg (pos n j).le k)
    exact lt_of_pow_lt_pow_left₀ k (by positivity) (h1.trans_lt (small n))
  have dle (n i : ℕ) : ediam (ball (c n i) (r n i)) ≤ ENNReal.ofReal (2 * r n i) := by
    apply Metric.ediam_le_of_forall_dist_le
    intro x hx y hy
    have := dist_triangle_right x y (c n i)
    rw [mem_ball] at hx hy
    linarith
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((n:ℝ) + 1)))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  have key := hausdorffMeasure_le_liminf_tsum (k:ℝ) S
    (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((n:ℝ) + 1)))) hr
    (fun (n : ℕ) (i : ℕ) => ball (c n i) (r n i))
    (Eventually.of_forall fun n i => (dle n i).trans
      (ENNReal.ofReal_le_ofReal (by linarith [rad n i])))
    (Eventually.of_forall fun n => cover n)
  have bound (n : ℕ) : (∑' i, ediam (ball (c n i) (r n i)) ^ (k:ℝ)) ≤
      ENNReal.ofReal (2 ^ k * (1 / ((n:ℝ) + 1)) ^ k) := by
    have nn (i : ℕ) : 0 ≤ 2 * r n i := by linarith [pos n i]
    calc (∑' i, ediam (ball (c n i) (r n i)) ^ (k:ℝ))
        ≤ ∑' i, ENNReal.ofReal ((2 * r n i) ^ k) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (nn i)]
          exact pow_le_pow_left₀ (zero_le ..) (dle n i) k
      _ = ENNReal.ofReal (∑' i, (2 * r n i) ^ k) := by
          refine (ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg (nn i) k) ?_).symm
          simpa [mul_pow] using (summ n).mul_left (2 ^ k)
      _ ≤ ENNReal.ofReal (2 ^ k * (1 / ((n:ℝ) + 1)) ^ k) := by
          apply ENNReal.ofReal_le_ofReal
          simp_rw [mul_pow]
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (small n).le (by positivity)
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 ^ k * (1 / ((n:ℝ) + 1)) ^ k))
      atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow k).const_mul ((2:ℝ) ^ k)
    rw [zero_pow hk.ne', mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  refine le_antisymm (key.trans ?_) (zero_le ..)
  calc liminf (fun n : ℕ => ∑' i, ediam (ball (c n i) (r n i)) ^ (k:ℝ)) atTop
      ≤ liminf (fun n : ℕ => ENNReal.ofReal (2 ^ k * (1 / ((n:ℝ) + 1)) ^ k)) atTop :=
        liminf_le_liminf (Eventually.of_forall bound)
    _ = 0 := lim.liminf_eq

theorem interior_eq_empty_of_null {d : ℕ} (hd : 1 ≤ d) {S : Set (Site d)}
    (h : μH[((d - 1 : ℕ) : ℝ)] S = 0) : interior S = ∅ := by
  by_contra hne
  have hS : (interior S).Nonempty := nonempty_iff_ne_empty.mpr hne
  have lt : ((((d - 1 : ℕ) : ℝ≥0)) : ℝ≥0∞) < dimH S := by
    rw [Real.dimH_of_nonempty_interior hS, finrank_euclideanSpace_fin]
    exact_mod_cast (show d - 1 < d by omega)
  have inf := hausdorffMeasure_of_lt_dimH lt
  rw [NNReal.coe_natCast, h] at inf
  exact ENNReal.zero_ne_top inf

theorem subset_closure_of_null {d : ℕ} (hd : 1 ≤ d) {U G : Set (Site d)} (hU : IsOpen U)
    (h : μH[((d - 1 : ℕ) : ℝ)] (U \ G) = 0) : U ⊆ closure G := by
  intro x hx
  rw [_root_.mem_closure_iff]
  intro W hW hxW
  by_contra hWG
  have sub : W ∩ U ⊆ U \ G := fun y hy => ⟨hy.2, fun hyG => hWG ⟨y, hy.1, hyG⟩⟩
  have hint : W ∩ U ⊆ interior (U \ G) := (hW.inter hU).subset_interior_iff.mpr sub
  rw [interior_eq_empty_of_null hd h] at hint
  exact hint ⟨hxW, hx⟩

theorem hull_interior_nonempty {δ d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Site δ) X] (p : SmoothEmbedding δ d X) :
    (interior (convexHull ℝ (range p.f))).Nonempty :=
  (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
    (by rw [affineSpan_convexHull]; exact p.full)

theorem nonempty_source {δ d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Site δ) X]
    (p : SmoothEmbedding δ d X) : Nonempty X := by
  by_contra empty
  have no : range p.f = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ ⟨y, _⟩ => empty ⟨y⟩)
  have full := p.full
  rw [no, AffineSubspace.span_empty] at full
  exact bot_ne_top full

theorem uniform_law {δ d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X] (p : SmoothEmbedding δ d X) :
    IsProbabilityMeasure (SurfaceCounts.surfaceLaw (range p.f) δ) ∧
      SamplingLaw.OnSupport (range p.f) δ (SurfaceCounts.surfaceLaw (range p.f) δ) 1 1 := by
  have := nonempty_source p
  have hV : IsCompact (range p.f) := isCompact_range p.embedding.continuous
  have : Nonempty (range p.f) := ⟨⟨p.f (Classical.arbitrary X), mem_range_self _⟩⟩
  have A : RegularManifold.EmbeddedAtlas (Site δ) (range p.f)
      (GenericManifoldTheorem.centers δ X) :=
    ContactDomains.imageAtlas
      (GenericManifoldTheorem.chart (δ := δ) (S := GenericManifoldTheorem.centers δ X))
      (GenericManifoldTheorem.covers (δ := δ)) (GenericManifoldTheorem.coordinates (d := d) p)
  have prob : IsProbabilityMeasure (ChartMass.normalizedIntrinsic (range p.f) δ) := by
    have := SurfaceCounts.probability (D := Site δ) A hV
    rwa [finrank_euclideanSpace_fin] at this
  have hden : ChartMass.BoundedDensity δ (ChartMass.normalizedIntrinsic (range p.f) δ) 1 1 := by
    intro S _
    simp [ChartMass.normalizedIntrinsic_real]
  refine ⟨?_, SamplingLaw.intrinsic_law_on_support hV.isClosed.measurableSet _ hden⟩
  show IsProbabilityMeasure ((ChartMass.normalizedIntrinsic (range p.f) δ).map Subtype.val)
  infer_instance

theorem integrable_count {d : ℕ} {V : Set (Site d)} (hV : MeasurableSet V)
    (rule : RegularTheorem.Selection V d) (μ : Measure (Site d)) [IsProbabilityMeasure μ]
    (hμ : μ Vᶜ = 0) (n : ℕ) (a b : Site d) :
    Integrable (fun w => ((SegmentCount.hits (rule.cells n w)
      (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ))
      (Occupancy.sampleLaw μ n) := by
  classical
  obtain ⟨-, ms⟩ := MeasurableSimplices.measurable_ball_and_segment_counts
    (fun I : Finset (Fin n) => I) (rule.index n) (rule.cells n) (rule.decision n)
    (rule.encodes n) (rule.distinct n)
  have meas := (aemeasurable_restrict_of_measurable_subtype
    (f := fun w => ((SegmentCount.hits (rule.cells n w) (fun s => interior (WindowWalk.simplex s))
      (segment ℝ a b)).card : ℝ)) (μ := Occupancy.sampleLaw μ n)
    (WindowWalk.measurableSet_samplesIn hV n) (ms a b)).aestronglyMeasurable
  rw [Measure.restrict_eq_self_of_ae_mem (WindowWalk.ae_samplesIn μ hμ n)] at meas
  refine Integrable.of_bound meas ((2:ℝ) ^ n) ?_
  filter_upwards [WindowWalk.ae_samplesIn μ hμ n] with w hw
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (SegmentCount.hits (rule.cells n w) (fun s => interior (WindowWalk.simplex s))
      (segment ℝ a b)).card ≤ (rule.cells n w).card := by
    unfold SegmentCount.hits
    exact Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).1)
  have h2 : rule.cells n w ⊆
      (rule.index n w).image (fun I => MeasurableSimplices.sampledVertices I w) := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := (rule.encodes n w hw s).mp hs
    exact Finset.mem_image_of_mem _ hI
  have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
  have h4 : (rule.index n w).card ≤ 2 ^ n := by
    simpa using Finset.card_le_univ (rule.index n w)
  exact_mod_cast h1.trans (h3.trans h4)

theorem route_sum {ι : Type*} (s : Finset ι) (e L : ι → ℝ) (C t : ℝ)
    (h : ∀ i ∈ s, e i ≤ C * (1 + L i * t)) :
    ∑ i ∈ s, e i ≤ C * ((s.card : ℝ) + (∑ i ∈ s, L i) * t) := by
  calc ∑ i ∈ s, e i ≤ ∑ i ∈ s, C * (1 + L i * t) := Finset.sum_le_sum h
    _ = C * ((s.card : ℝ) + (∑ i ∈ s, L i) * t) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
      simp

theorem generic_all {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X]
    (hδ : 1 ≤ δ) (hδd : δ < d) (base : SmoothEmbedding δ d X) :
    ∀ᶠ p in residual (SmoothEmbedding δ d X),
      ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ (range p.f)) ∧
        μH[((d - 1 : ℕ) : ℝ)] (interior (convexHull ℝ (range p.f)) \ G) = 0 ∧
        (∀ ε : ℝ, 0 < ε → ∃ c : ℕ → Site d, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
          interior (convexHull ℝ (range p.f)) \ G ⊆ ⋃ i, ball (c i) (r i) ∧
          Summable (fun i => r i ^ (d - 1)) ∧ (∑' i, r i ^ (d - 1)) < ε) ∧
        (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0 < m → 0 < M →
          ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) d)
            (μ : Measure (Site d)) [IsProbabilityMeasure μ],
            SamplingLaw.OnSupport (range p.f) δ μ m M →
            ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ Q →
              RegularTheorem.expected rule μ n a b ≤
                C * (1 + dist a b * (n:ℝ) ^ (1 / (δ:ℝ)))) ∧
        GenericSegmentMoments.MomentBound (range p.f) δ G ∧
        ∀ᵐ q : Site d × Site d ∂(volume.prod volume),
          q.1 ∈ interior (convexHull ℝ (range p.f)) →
          q.2 ∈ interior (convexHull ℝ (range p.f)) → segment ℝ q.1 q.2 ⊆ G := by
  filter_upwards [GenericSegmentMoments.generic_segment_moments (by omega) hδd base] with p hp
  obtain ⟨G, op, sub, cov, est, mom, pairs⟩ := hp
  refine ⟨G, op, sub, hausdorff_null_of_covers (by omega) cov, cov, est, mom, ?_⟩
  filter_upwards [pairs] with q hq ha hb
  exact (hq ha hb).1

theorem segment_isCompact {d : ℕ} (a b : Site d) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

end Crossings.SoCG.GEN

namespace Crossings.SoCG

open Set Filter Function MeasureTheory MeasureTheory.Measure Metric
open Crossings.Secant (Site)
open Crossings.GenericManifoldTheorem (SmoothEmbedding)
open scoped ENNReal NNReal Topology ContDiff Manifold

theorem theorem_1_1 {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X]
    (hδ : 1 ≤ δ) (hδd : δ < d) (base : SmoothEmbedding δ d X) :
    ∀ᶠ p in residual (SmoothEmbedding δ d X),
      ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ (range p.f)) ∧
        μH[((d - 1 : ℕ) : ℝ)] (interior (convexHull ℝ (range p.f)) \ G) = 0 ∧
        (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0 < m → 0 < M →
          ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) d)
            (μ : Measure (Site d)) [IsProbabilityMeasure μ],
            SamplingLaw.OnSupport (range p.f) δ μ m M →
            ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ Q →
              RegularTheorem.expected rule μ n a b ≤
                C * (1 + dist a b * (n:ℝ) ^ (1 / (δ:ℝ)))) ∧
        ∀ᵐ q : Site d × Site d ∂(volume.prod volume),
          q.1 ∈ interior (convexHull ℝ (range p.f)) →
          q.2 ∈ interior (convexHull ℝ (range p.f)) →
          segment ℝ q.1 q.2 ⊆ G ∧
          ∀ m M : ℝ, 0 < m → 0 < M → ∃ C > (0:ℝ), ∃ N : ℕ,
            ∀ (rule : RegularTheorem.Selection (range p.f) d) (μ : Measure (Site d))
              [IsProbabilityMeasure μ], SamplingLaw.OnSupport (range p.f) δ μ m M →
            ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ segment ℝ q.1 q.2 →
              RegularTheorem.expected rule μ n a b ≤
                C * (1 + dist a b * (n:ℝ) ^ (1 / (δ:ℝ))) := by
  filter_upwards [GEN.generic_all hδ hδd base] with p hp
  obtain ⟨G, op, sub, null, -, est, -, pairs⟩ := hp
  refine ⟨G, op, sub, null, est, ?_⟩
  filter_upwards [pairs] with q hq ha hb
  have hs := hq ha hb
  exact ⟨hs, fun m M hm hM => est _ hs (GEN.segment_isCompact _ _) m M hm hM⟩

theorem abstract_generic_uniform {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X]
    (hδ : 1 ≤ δ) (hδd : δ < d) (base : SmoothEmbedding δ d X) :
    ∀ᶠ p in residual (SmoothEmbedding δ d X),
      ∀ᵐ q : Site d × Site d ∂(volume.prod volume),
        q.1 ∈ interior (convexHull ℝ (range p.f)) → q.2 ∈ interior (convexHull ℝ (range p.f)) →
        ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) d), ∀ n ≥ N,
          RegularTheorem.expected rule (SurfaceCounts.surfaceLaw (range p.f) δ) n q.1 q.2 ≤
            C * (1 + dist q.1 q.2 * (n:ℝ) ^ (1 / (δ:ℝ))) := by
  filter_upwards [theorem_1_1 hδ hδd base] with p hp
  obtain ⟨G, -, -, -, -, pairs⟩ := hp
  obtain ⟨prob, law⟩ := GEN.uniform_law p
  filter_upwards [pairs] with q hq ha hb
  obtain ⟨C, hC, N, h⟩ := (hq ha hb).2 1 1 one_pos one_pos
  exact ⟨C, hC, N, fun rule n hn =>
    h rule (SurfaceCounts.surfaceLaw (range p.f) δ) law n hn q.1 q.2 subset_rfl⟩

theorem passage_segment_Lp {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X]
    (hδ : 1 ≤ δ) (hδd : δ < d) (base : SmoothEmbedding δ d X) :
    ∀ᶠ p in residual (SmoothEmbedding δ d X),
      ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ (range p.f)) ∧
        μH[((d - 1 : ℕ) : ℝ)] (interior (convexHull ℝ (range p.f)) \ G) = 0 ∧
        (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0 < m → 0 < M →
          ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) d)
            (μ : Measure (Site d)) [IsProbabilityMeasure μ],
            SamplingLaw.OnSupport (range p.f) δ μ m M →
            ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ Q →
              RegularTheorem.expected rule μ n a b ≤
                C * (1 + dist a b * (n:ℝ) ^ (1 / (δ:ℝ)))) ∧
        (∀ᵐ q : Site d × Site d ∂(volume.prod volume),
          q.1 ∈ interior (convexHull ℝ (range p.f)) →
          q.2 ∈ interior (convexHull ℝ (range p.f)) → segment ℝ q.1 q.2 ⊆ G) ∧
        ∀ Q ⊆ G, IsCompact Q → ∀ m M r : ℝ, 0 < m → 0 < M → 1 ≤ r →
          ∃ C > (0:ℝ), ∀ (rule : RegularTheorem.Selection (range p.f) d)
            (μ : Measure (Site d)) [IsProbabilityMeasure μ],
            SamplingLaw.OnSupport (range p.f) δ μ m M → ∀ n : ℕ, ∀ a b : Site d,
            segment ℝ a b ⊆ Q →
            eLpNorm (fun w => ((SegmentCount.hits (rule.cells n w)
                (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ))
              (ENNReal.ofReal r) (Occupancy.sampleLaw μ n) ≤
              ENNReal.ofReal (C * (1 + dist a b * (n:ℝ) ^ (1 / (δ:ℝ)))) := by
  filter_upwards [GEN.generic_all hδ hδd base] with p hp
  obtain ⟨G, op, sub, null, -, est, mom, pairs⟩ := hp
  exact ⟨G, op, sub, null, est, pairs, mom⟩

theorem passage_shared_support {d δ : ℕ} {ι : Type*} {V Q : Set (Site d)} [Nonempty V]
    (atlas : RegularManifold.EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V) (hδ : 0 < δ)
    (hQ : IsCompact Q) (hreg : Q ⊆ RegularManifold.regular atlas)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ (rule : RegularTheorem.Selection V d) (μ : Measure (Site d))
      [IsProbabilityMeasure μ], SamplingLaw.OnSupport V δ μ m M →
      ∀ (a b o : Site d) (r : ℝ), (a, o, r) ∈ SupportFamily.family V Q →
        (b, o, r) ∈ SupportFamily.family V Q →
        ∀ n : ℕ, 0 < n → RegularTheorem.expected rule μ n a b ≤ C := by
  have hδ' : 0 < Module.finrank ℝ (Site δ) := by rwa [finrank_euclideanSpace_fin]
  obtain ⟨C, hC, bound⟩ := SharedSupportWalk.common_ball_bound atlas hV hQ hreg hδ' hm hM
  refine ⟨C, hC, fun rule μ _ hμ a b o r ha hb n hn => ?_⟩
  obtain ⟨ν, hprob, heq, hden⟩ :=
    SamplingLaw.exists_intrinsic_law hV.isClosed.measurableSet μ hμ
  have := hprob
  have hden' : ChartMass.BoundedDensity (Module.finrank ℝ (Site δ)) ν m M := by
    rwa [finrank_euclideanSpace_fin]
  obtain ⟨-, ms⟩ := MeasurableSimplices.measurable_ball_and_segment_counts
    (fun I : Finset (Fin n) => I) (rule.index n) (rule.cells n) (rule.decision n)
    (rule.encodes n) (rule.distinct n)
  have key := bound ν hden' a b o r ha hb n hn (rule.cells n) (rule.emptySpheres n)
    (fun w hw s hs => by rw [finrank_euclideanSpace_fin]; exact rule.size n w hw s hs) (ms a b)
  subst heq
  exact key

theorem passage_fixed_embedding {d δ : ℕ} {ι : Type*} {V : Set (Site d)} [Nonempty V]
    (hd : 2 ≤ d) (atlas : RegularManifold.EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (hδ : 0 < δ) (E : Set (Site d)) (null : μH[((d - 1 : ℕ) : ℝ)] E = 0)
    (classify : ∀ q ∈ interior (convexHull ℝ V), q ∉ E →
      q ∈ RegularManifold.regular atlas ∨
        Nonempty (GeometricInterfaceWalk.PhysicalInterface atlas q)) :
    ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ V) ∧
      (∀ q ∈ interior (convexHull ℝ V), q ∉ E → q ∈ G) ∧
      μH[((d - 1 : ℕ) : ℝ)] (interior (convexHull ℝ V) \ G) = 0 ∧
      ∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0 < m → 0 < M →
        ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection V d) (μ : Measure (Site d))
          [IsProbabilityMeasure μ], SamplingLaw.OnSupport V δ μ m M → ∀ n ≥ N,
          ∀ a b : Site d, segment ℝ a b ⊆ Q →
            RegularTheorem.expected rule μ n a b ≤ C * (1 + dist a b * (n:ℝ) ^ (1 / (δ:ℝ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
  rw [hk] at null ⊢
  obtain ⟨G, op, cl, sub, hz, est, -⟩ :=
    DeterministicSegmentCriterion.fixed_embedding atlas hV hδ E null classify
  refine ⟨G, op, sub, fun q hq hqE => cl ?_, hz, fun Q hQ hc m M hm hM => ?_⟩
  · rcases classify q hq hqE with h | h
    · exact Or.inl h
    · exact Or.inr h
  · obtain ⟨C, hC, N, h⟩ := est Q hQ hc m M 1 hm hM le_rfl
    exact ⟨C, hC, N, fun rule μ _ hμ n hn a b hs => (h rule μ hμ n hn a b hs).1⟩

theorem perspective_polygonal_route {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X]
    (hδ : 1 ≤ δ) (hδd : δ < d) (base : SmoothEmbedding δ d X) :
    ∀ᶠ p in residual (SmoothEmbedding δ d X),
      ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ (range p.f)) ∧
        μH[((d - 1 : ℕ) : ℝ)] (interior (convexHull ℝ (range p.f)) \ G) = 0 ∧
        ∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0 < m → 0 < M →
          ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) d)
            (μ : Measure (Site d)) [IsProbabilityMeasure μ],
            SamplingLaw.OnSupport (range p.f) δ μ m M → ∀ n ≥ N,
            ∀ (k : ℕ) (a b : Fin k → Site d), (∀ i, segment ℝ (a i) (b i) ⊆ Q) →
              ∑ i, RegularTheorem.expected rule μ n (a i) (b i) ≤
                C * ((k:ℝ) + (∑ i, dist (a i) (b i)) * (n:ℝ) ^ (1 / (δ:ℝ))) := by
  filter_upwards [theorem_1_1 hδ hδd base] with p hp
  obtain ⟨G, op, sub, null, est, -⟩ := hp
  refine ⟨G, op, sub, null, fun Q hQ hc m M hm hM => ?_⟩
  obtain ⟨C, hC, N, h⟩ := est Q hQ hc m M hm hM
  refine ⟨C, hC, N, fun rule μ _ hμ n hn k a b hs => ?_⟩
  have := GEN.route_sum Finset.univ (fun i => RegularTheorem.expected rule μ n (a i) (b i))
    (fun i => dist (a i) (b i)) C ((n:ℝ) ^ (1 / (δ:ℝ)))
    (fun i _ => h rule μ hμ n hn (a i) (b i) (hs i))
  simpa using this

end Crossings.SoCG
