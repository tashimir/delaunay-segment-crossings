-- Coverage of the sample hull for the axial lower bound.
import Crossings.SoCG.Supplement.Base

noncomputable section

open Set MeasureTheory Crossings.Secant Crossings.SliceWindowTheorem Crossings.SliceWalkUpper
  Crossings.SliceWalkLower Crossings.SegmentCount Crossings.ChartMass Crossings.Occupancy
  Crossings.ProductWalkLaw
open scoped InnerProductSpace

namespace Crossings.SoCG.ProductCoverage

def emptyRule {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (V : Set E) (H : E → ℝ) (D : ℕ) : Selection V H D where
  cells _ _ := ∅
  decision _ _ := by simp
  size _ _ _ h := by simp at h
  lower _ _ _ h := by simp at h

theorem emptyRule_count {d : ℕ} (V : Set (Site (d+1))) (H : Site (d+1) → ℝ) (ν : Measure V)
    (n : ℕ) (a b : Site (d+1)) :
    ∫ ω, ((hits ((emptyRule V H (d+1)).cells n ω) (fun i => interior (region ω i))
      (segment ℝ a b)).card : ℝ) ∂sampleLaw ν n = 0 := by
  simp [emptyRule, hits]

theorem witness_coherent {d δ : ℕ} {V : Set (Site (d+1))} (w : Crossings.SoCG.PROD.D2Witness d δ V) :
    ∃ rule : Selection V (fun p => ‖p‖ ^ 2) (d+1), (∀ n, CoversHull rule n) ∧
      (∀ n (ω : Fin n → V) I, I ∈ rule.cells n ω →
        AffineIndependent ℝ (fun i : I => points ω i)) ∧
      ∀ n (ω : Fin n → V), ∀ I ∈ rule.cells n ω, ∀ J ∈ rule.cells n ω, I ≠ J →
        region ω I ∩ region ω J = region ω (I ∩ J) ∧
        Disjoint (interior (region ω I)) (interior (region ω J)) := by
  obtain ⟨h, hs, -, heq⟩ := w.delaunay_height
  have rangeV : ∀ p ∈ V, axis p ∈ Icc (-2:ℝ) 2 := fun p hp =>
    ⟨w.axis_min.2 ⟨p, hp, rfl⟩, w.axis_max.2 ⟨p, hp, rfl⟩⟩
  obtain ⟨R, cov, -, ind, comp⟩ := Crossings.SoCG.CoherentWeighted.interval_selection V
    (axis (d := d)) axis.continuous (by norm_num) rangeV hs.continuousOn finrank_euclideanSpace_fin
  exact ⟨Crossings.SoCG.PROD.changeHeight (fun p hp => (heq p hp).symm) R, fun n => cov n,
    fun n ω I hI => ind n ω I hI,
    fun n ω I hI J hJ ne => ⟨(comp n ω I hI J hJ ne).1, (comp n ω I hI J hJ ne).2.2.2⟩⟩

theorem witness_linear_coherent {d δ : ℕ} {V : Set (Site (d+1))}
    (w : Crossings.SoCG.PROD.D2Witness d δ V) (a b : Site (d+1))
    (seg : segment ℝ a b ⊆ interior (convexHull ℝ V)) (diff : axis a ≠ axis b) :
    ∃ rule : Selection V (fun p => ‖p‖ ^ 2) (d+1), (∀ n, CoversHull rule n) ∧
      ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ n, N ≤ n →
        c * n ≤ cost δ rule n a b ∧ cost δ rule n a b ≤ C * n := by
  obtain ⟨rule, cov, -, -⟩ := witness_coherent w
  obtain ⟨c, hc, C, hC, N, H⟩ := w.linear a b seg diff
  exact ⟨rule, cov, c, hc, C, hC, N, fun n hn =>
    ⟨(H rule n hn).2 (cov n), (H rule n hn).1⟩⟩

theorem constant_height {d : ℕ} (V : Set (Site (d+1))) (hr : ∀ p ∈ V, axis p ∈ Icc (-2:ℝ) 2) :
    ∃ R : Selection V ((fun _ : ℝ => (0:ℝ)) ∘ axis) (d+1), ∀ n, CoversHull R n := by
  obtain ⟨R, covers, -⟩ := Crossings.SoCG.CoherentWeighted.interval_selection V
    (axis (d := d)) axis.continuous (by norm_num) hr (h := fun _ => 0) continuousOn_const
    finrank_euclideanSpace_fin
  exact ⟨R, covers⟩

example {d : ℕ} (μ : Measure (Site (d+1))) :
    Crossings.SliceGeneralPosition.HyperplaneNull μ ↔
      ∀ v : Site (d+1), v ≠ 0 → ∀ c : ℝ, μ {p | ⟪v, p⟫_ℝ = c} = 0 := Iff.rfl

example {d : ℕ} {V : Set (Site (d+1))} (ν : Measure V) (H : Site (d+1) → ℝ) :
    Crossings.SoCG.PROD.LiftedHyperplaneNull ν H ↔
      ∀ (v : Site (d+1)) (w : ℝ), (v, w) ≠ (0 : Site (d+1) × ℝ) → ∀ c : ℝ,
        ν {p : V | ⟪v, (p : Site (d+1))⟫_ℝ + w * H p = c} = 0 := Iff.rfl

example {d : ℕ} {V : Set (Site (d+1))} {H : Site (d+1) → ℝ} (rule : Selection V H (d+1)) (n : ℕ) :
    CoversHull rule n ↔ ∀ ω : Fin n → V, ∀ q ∈ interior (convexHull ℝ (range (points ω))),
      ∃ s ∈ rule.cells n ω, (interior (region ω s)).Nonempty ∧ q ∈ region ω s := Iff.rfl

end Crossings.SoCG.ProductCoverage
