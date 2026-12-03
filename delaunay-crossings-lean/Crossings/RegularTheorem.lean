-- The compact and almost-every-segment bounds for a fixed embedded manifold.
import Crossings.IntrinsicWindows
import Crossings.MeasurableSimplices
import Crossings.SamplingLaw
import Crossings.SegmentAvoidance

noncomputable section

namespace Crossings.RegularTheorem

open Set Metric MeasureTheory MeasureTheory.Measure
open Crossings.WindowWalk Crossings.SegmentCount Crossings.Occupancy Crossings.RegularPatches
open Crossings.MeasurableSimplices Crossings.RegularManifold Crossings.SamplingLaw
open scoped Topology

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

structure Selection (V : Set E) (d : ℕ) where
  cells : (n : ℕ) → (Fin n → E) → Finset (Finset E)
  index : (n : ℕ) → (Fin n → E) → Finset (Finset (Fin n))
  decision : ∀ n I, MeasurableSet {ω : samplesIn V n | I ∈ index n ω.val}
  encodes : ∀ n ω, ω ∈ samplesIn V n → ∀ s, s ∈ cells n ω ↔
    ∃ I ∈ index n ω, sampledVertices I ω = s
  distinct : ∀ n ω, ω ∈ samplesIn V n →
    InjOn (fun I => sampledVertices I ω) (index n ω : Set (Finset (Fin n)))
  emptySpheres : ∀ n, EmptySpheres V (cells n)
  size : ∀ n ω, ω ∈ samplesIn V n → ∀ v ∈ cells n ω, v.card = d+1

def expected {V : Set E} {d : ℕ} (rule : Selection V d) (μ : Measure E) (n : ℕ) (a b : E) : ℝ :=
  ∫ ω, ((hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ)
    ∂sampleLaw μ n

theorem compact_estimate {ι : Type*} {V Q : Set E} [Nonempty V]
    (atlas : EmbeddedAtlas D V ι) (hV : IsCompact V)
    (hδ : 0 < Module.finrank ℝ D)
    (hQ : IsCompact Q) (hreg : Q ⊆ regular atlas)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (Module.finrank ℝ E))
      (μ : Measure E) [IsProbabilityMeasure μ],
      OnSupport V (Module.finrank ℝ D) μ m M → ∀ n ≥ N, ∀ a b : E, segment ℝ a b ⊆ Q →
      expected rule μ n a b ≤ C * (1 + dist a b * (n:ℝ)^(1/(Module.finrank ℝ D:ℝ))) := by
  classical
  obtain ⟨b,windows⟩ := IntrinsicWindows.regular_windows atlas hV hQ hreg hδ hm hM
  obtain ⟨R,hR⟩ := hV.isBounded.exists_norm_le
  have diam (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) : dist x y ≤ R+R :=
    (dist_le_norm_add_norm x y).trans (add_le_add (hR x hx) (hR y hy))
  obtain ⟨v₀,hv₀,patch⟩ := exists_regular_site_patches b.radius_pos b.gapCoefficient_nonneg
    b.curvature_pos b.minCoefficient_nonneg b.exclusion_pos b.scale_pos b.massUpper_pos.le
    diam (Module.finrank ℝ D) b.count hδ b.massLower
  obtain ⟨A,hA,moment⟩ := UniformWalk.window_count_on_support (Module.finrank ℝ E) b.count
    b.massLower_pos (mul_pos (Nat.cast_pos.mpr b.count_pos) b.massUpper_pos) hv₀
  let β := b.radius/2
  have hβ : 0 < β := half_pos b.radius_pos
  let K := max 1 (1/β)
  have hK : 1 ≤ K := le_max_left ..
  have hβK : 1/β ≤ K := le_max_right ..
  refine ⟨A*K,mul_pos hA (zero_lt_one.trans_le hK),1,?_⟩
  intro rule μ prob hμ n hn a z hseg
  obtain ⟨ν,hprob,heq,hdensity⟩ := exists_intrinsic_law hV.isClosed.measurableSet μ hμ
  have := hprob
  let scale := (n:ℝ)^(1/(Module.finrank ℝ D:ℝ))
  have hsc : 0 < scale := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  obtain ⟨mb,ms⟩ := measurable_ball_and_segment_counts (fun I : Finset (Fin n) => I)
    (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)
  let count := fun y (ω : Fin n → E) => ((hits (rule.cells n ω) simplex (ball y (β/scale))).card : ℝ)
  have localBound (y : E) (hy : y ∈ Q) :
      Integrable (count y) (sampleLaw μ n) ∧ (∫ ω, count y ω ∂sampleLaw μ n) ≤ A := by
    refine moment μ hV.isClosed.measurableSet hμ.1 n hn _ ?_ (mb y (β/scale)) ?_
    · intro ω hω s hs
      have hv := (Finset.mem_filter.mp hs).1
      obtain ⟨_,_,_,_,ht⟩ := rule.emptySpheres n ω hω s hv
      exact ⟨rule.size n ω hω s hv,fun p hp => (ht hp).1⟩
    · refine patch y μ ?_ n hn _ (rule.emptySpheres n)
      intro t ht
      obtain ⟨j,k,hjk,g,hg⟩ := windows y hy t ht
      exact ⟨j,k,hjk,g,heq ▸ hg ν hdensity⟩
  have segMeas := (aemeasurable_restrict_of_measurable_subtype
    (f := fun ω => ((hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a z)).card : ℝ))
    (μ := sampleLaw μ n) (measurableSet_samplesIn hV.isClosed.measurableSet n) (ms a z)).aestronglyMeasurable
  rw [restrict_eq_self_of_ae_mem (ae_samplesIn μ hμ.1 n)] at segMeas
  have walk := integral_segmentCount_le (sampleLaw μ n) (rule.cells n) (fun _ => simplex)
    hseg (div_pos hβ hsc) hA.le segMeas (fun y hy => (localBound y hy).1) (fun y hy => (localBound y hy).2)
  calc
    expected rule μ n a z ≤ (1+dist a z/(β/scale))*A := walk
    _ = A*(1+(dist a z*scale)*(1/β)) := by rw [div_div_eq_mul_div]; ring
    _ ≤ A*(K+(dist a z*scale)*K) := mul_le_mul_of_nonneg_left
      (add_le_add hK (mul_le_mul_of_nonneg_left hβK (mul_nonneg dist_nonneg hsc.le))) hA.le
    _ = _ := by change _ = A*K*(1+dist a z*scale); ring

theorem theorem_3_2 {k : ℕ} {V : Set (AvoidanceSpace k)} [Nonempty V] {ι : Type*}
    (atlas : EmbeddedAtlas D V ι) (hV : IsCompact V)
    (_hd : 2 ≤ k+1) (hδ : 0 < Module.finrank ℝ D) (_hdim : Module.finrank ℝ D ≤ k)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    (∀ Q ⊆ regular atlas, IsCompact Q → ∃ C > (0:ℝ), ∃ N : ℕ,
      ∀ (rule : Selection V (Module.finrank ℝ (AvoidanceSpace k)))
      (μ : Measure (AvoidanceSpace k)) [IsProbabilityMeasure μ], OnSupport V (Module.finrank ℝ D) μ m M →
      ∀ n ≥ N, ∀ a b, segment ℝ a b ⊆ Q →
        expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(Module.finrank ℝ D:ℝ)))) ∧
    (μH[(k:ℝ)] (interior (convexHull ℝ V) \ regular atlas) = 0 →
      ∀ᵐ p : AvoidanceSpace k × AvoidanceSpace k ∂(volume.prod volume),
      p.1 ∈ interior (convexHull ℝ V) → p.2 ∈ interior (convexHull ℝ V) →
      ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (Module.finrank ℝ (AvoidanceSpace k)))
      (μ : Measure (AvoidanceSpace k)) [IsProbabilityMeasure μ],
      OnSupport V (Module.finrank ℝ D) μ m M → ∀ n ≥ N,
      expected rule μ n p.1 p.2 ≤ C*(1+dist p.1 p.2*(n:ℝ)^(1/(Module.finrank ℝ D:ℝ)))) := by
  refine ⟨fun Q hQ hc => compact_estimate atlas hV hδ hc hQ hm hM, ?_⟩
  intro hnull
  filter_upwards [ae_segment_subset_of_hausdorff_null isOpen_interior
    (convex_convexHull ℝ V).interior (isOpen_regular atlas hV) hnull] with p hp
  intro ha hb
  have hc : IsCompact (segment ℝ p.1 p.2) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨C,hC,N,h⟩ := compact_estimate atlas hV hδ hc (hp ha hb) hm hM
  exact ⟨C,hC,N,fun rule μ _ hμ n hn => h rule μ hμ n hn p.1 p.2 Subset.rfl⟩

end Crossings.RegularTheorem
