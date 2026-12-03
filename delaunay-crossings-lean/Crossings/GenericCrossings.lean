-- The crossing theorem for a residual class in the smooth topology on embeddings.
import Crossings.PhysicalFlatAnalysis
import Crossings.PhysicalNonflatAnalysis
import Crossings.HausdorffBallCover

noncomputable section
namespace Crossings.GenericCrossings

open Set Filter Function Secant SmoothEmbeddingSpace MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ContDiff
variable {ι X : Type*} [Countable ι] [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
variable {δ k : ℕ} (C : ι → OpenPartialHomeomorph (Site (δ+1)) X)

theorem generic (cover : ∀ x, ∃ i, x∈(C i).target) (dim : δ+1<k+1) :
    ∀ᶠ p in residual (Embeddings C (Site (k+1))), FixedEmbeddingTests.CommonWalk (range p.val.f) (δ+1) :=
  PhysicalResidual.residual_walk C cover dim (PhysicalFlatAnalysis.flat C)
    (PhysicalNonflatAnalysis.high C dim) (PhysicalNonflatAnalysis.two C) (PhysicalNonflatAnalysis.plane C)

theorem generic_with_covers (cover : ∀ x, ∃ i, x∈(C i).target) (dim : δ+1<k+1) :
    ∀ᶠ p in residual (Embeddings C (Site (k+1))),
    let V := range p.val.f
    ∃ G : Set (Site (k+1)), IsOpen G ∧ G ⊆ interior (convexHull ℝ V) ∧
      (∀ ε : ℝ, 0<ε → ∃ c : ℕ → Site (k+1), ∃ r : ℕ → ℝ,
        (∀ i, 0<r i) ∧ interior (convexHull ℝ V) \ G ⊆ ⋃ i, ball (c i) (r i) ∧
        Summable (fun i => r i^k) ∧ (∑' i, r i^k)<ε) ∧
      (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0<m → 0<M →
        ∃ B > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection V (k+1))
          (μ : Measure (Site (k+1))) [IsProbabilityMeasure μ], SamplingLaw.OnSupport V (δ+1) μ m M →
          ∀ n ≥ N, ∀ a b : Site (k+1), segment ℝ a b ⊆ Q →
          RegularTheorem.expected rule μ n a b ≤ B*(1+dist a b*(n:ℝ)^(1/((δ+1:ℕ):ℝ)))) ∧
      ∀ᵐ q : Site (k+1) × Site (k+1) ∂(volume.prod volume),
        q.1∈interior (convexHull ℝ V) → q.2∈interior (convexHull ℝ V) →
        segment ℝ q.1 q.2 ⊆ G ∧ GeometricInterfaceWalk.PairEstimate V (δ+1) q.1 q.2 := by
  filter_upwards [generic C cover dim] with p hp
  obtain ⟨G,op,sub,null,localBound,pairs⟩ := hp
  exact ⟨G,op,sub,fun _ pos => HausdorffBallCover.open_balls (by omega) null pos,localBound,pairs⟩

end Crossings.GenericCrossings
