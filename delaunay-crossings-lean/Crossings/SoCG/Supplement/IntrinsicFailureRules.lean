-- Selection rules for examples exceeding the intrinsic-spacing bound.
import Crossings.SoCG.Supplement.Base

noncomputable section

namespace Crossings.SoCG.IntrinsicFailureRules

open Set Metric MeasureTheory Filter
open Crossings.SliceWalkUpper Crossings.SliceWalkLower Crossings.SegmentCount Crossings.Occupancy
open Crossings.WindowWalk
open scoped Pointwise ContDiff Manifold

theorem coherent_covers (V : Set CircleGeometry.Space) (μ : Measure CircleGeometry.Space)
    [IsProbabilityMeasure μ] :
    ∀ᶠ n : ℕ in atTop, ∀ᵐ y ∂Occupancy.sampleLaw μ n,
      (interior (convexHull ℝ (range y))).Nonempty →
      ∀ q ∈ convexHull ℝ (range y), ∃ T ∈ (CoherentSelection.rule V (d := 3)
        (by simp [CircleGeometry.Space])).cells n y, q ∈ WindowWalk.simplex T := by
  refine Eventually.of_forall fun n => Eventually.of_forall fun y full q hq => ?_
  obtain ⟨I, hI, hqI⟩ := (CoherentApplication.selected_triangulates (d := 3)
    (by simp [CircleGeometry.Space]) full).covers q hq

  refine ⟨MeasurableSimplices.sampledVertices I y,
    (@Finset.mem_image _ _ (fun a b => @Finset.decidableEq _
      (fun a b => Classical.propDecidable (a = b)) a b) _ _ _).mpr ⟨I, hI, rfl⟩, ?_⟩
  have e : ((MeasurableSimplices.sampledVertices I y : Finset CircleGeometry.Space) :
      Set CircleGeometry.Space) = y '' (I : Set (Fin n)) :=
    @Finset.coe_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _
  rw [WindowWalk.simplex, e]
  exact hqI

theorem curve_liminf_coherent :
    ∃ L : SmoothCircleLength.Loop, ∃ cm cp : CircleGeometry.Space, ∃ ρ > (0:ℝ), ∃ c > (0:ℝ),
      ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ, (c : EReal) ≤ liminf (fun n : ℕ =>
        ((RegularTheorem.expected (CoherentSelection.rule L.Γ (d := 3)
          (by simp [CircleGeometry.Space])) L.sampling n a b / (n:ℝ) ^ (4/3:ℝ) : ℝ) : EReal))
        atTop := by
  obtain ⟨L, -, -, -, -, -, cm, cp, ρ, hρ, -, -, -, hcount⟩ := corollary_F_2
  obtain ⟨c, hc, -, -, -, -, -, hrule, -⟩ := hcount
  exact ⟨L, cm, cp, ρ, hρ, c, hc, hrule _ (coherent_covers L.Γ L.sampling)⟩

theorem spheroid_linear_upper (k : ℕ) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ C > (0:ℝ), ∃ n₀ : ℕ, ∀ (a R : ℝ), 0 < a → a < R →
      ∀ (rule : Selection {p : EuclideanSpace ℝ (Fin (k+2)) |
          (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 = 1} (fun p => ‖p‖ ^ 2) (k+2))
        (n : ℕ), n₀ ≤ n → CoversHull rule n →
      ∀ u v : EuclideanSpace ℝ (Fin (k+2)), segment ℝ u v ⊆ κ • {p : EuclideanSpace ℝ (Fin (k+2)) |
          (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 ≤ 1} →
        ∫ y, ((hits (rule.cells n y) (fun i => interior (region y i)) (segment ℝ u v)).card : ℝ)
          ∂sampleLaw (ChartMass.normalizedIntrinsic {p : EuclideanSpace ℝ (Fin (k+2)) |
            (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 = 1} (k+1)) n
        ≤ C * max 1 (1 / R) * (1 + dist u v * n) := by
  obtain ⟨c, hc, C, hC, n₀, h⟩ := corollary_D_3 k hκ hκ1
  refine ⟨C, hC, n₀, fun a R ha hR rule n hn cov u v hs => ?_⟩
  have hall := h a R ha hR
  dsimp only at hall
  have hb := (hall.2.2.2 rule n hn cov u v hs).2
  have hx : |v 0 - u 0| ≤ dist u v := by
    have h0 := PiLp.dist_apply_le v u 0
    rw [Real.dist_eq, dist_comm] at h0
    exact h0
  have hR0 : 0 < R := ha.trans hR
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hiR : (0:ℝ) ≤ 1 / R := le_of_lt (one_div_pos.mpr hR0)
  have hdn : 0 ≤ dist u v * n := mul_nonneg dist_nonneg hn0
  have step1 : n * (|v 0 - u 0| / R) ≤ dist u v * n * (1 / R) := by
    calc n * (|v 0 - u 0| / R) = n * |v 0 - u 0| * (1 / R) := by ring
      _ ≤ n * dist u v * (1 / R) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hn0) hiR
      _ = dist u v * n * (1 / R) := by ring
  have step2 : dist u v * n * (1 / R) ≤ dist u v * n * max 1 (1 / R) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hdn
  have key : 1 + n * (|v 0 - u 0| / R) ≤ max 1 (1 / R) * (1 + dist u v * n) := by
    have m1 : (1:ℝ) ≤ max 1 (1 / R) := le_max_left _ _
    calc 1 + n * (|v 0 - u 0| / R) ≤ max 1 (1 / R) + dist u v * n * max 1 (1 / R) := by
          linarith
      _ = max 1 (1 / R) * (1 + dist u v * n) := by ring
  calc _ ≤ C * (1 + n * (|v 0 - u 0| / R)) := hb
    _ ≤ C * (max 1 (1 / R) * (1 + dist u v * n)) := mul_le_mul_of_nonneg_left key hC.le
    _ = C * max 1 (1 / R) * (1 + dist u v * n) := by ring

example (n : ℕ) : (n:ℝ) ^ (1 / ((0 + 1 : ℕ) : ℝ)) = n := by norm_num

example {δ d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Crossings.Secant.Site δ) X]
    [IsManifold 𝓘(ℝ, Crossings.Secant.Site δ) ∞ X] :
    (inferInstance : TopologicalSpace (GenericManifoldTheorem.SmoothEmbedding δ d X)) =
      GenericManifoldTheorem.embeddingTopology := rfl

end Crossings.SoCG.IntrinsicFailureRules
