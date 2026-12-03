-- The two estimates for sampling by normalized surface measure use the same constant.
import Crossings.RegularTheorem
import Crossings.SharedSupportWalk

noncomputable section

namespace Crossings.SurfaceCounts

open Set Metric MeasureTheory
open Crossings ChartMass RegularManifold RegularTheorem IntrinsicWindows SupportFamily
open MeasurableSimplices

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def surfaceLaw (V : Set E) (k : ℕ) : Measure E := ambientLaw (normalizedIntrinsic V k)

omit [FiniteDimensional ℝ E] in
theorem probability {ι : Type*} {V : Set E} [Nonempty V]
    (a : EmbeddedAtlas D V ι) (hV : IsCompact V) :
    IsProbabilityMeasure (normalizedIntrinsic V (Module.finrank ℝ D)) := by
  let : CompactSpace V := isCompact_iff_compactSpace.mp hV
  obtain ⟨c,cover⟩ := embedded_chart_cover (E := D) (V := V) (by
    intro x
    obtain ⟨i,hi⟩ := a.cover x
    have hz := (a.chart i).map_target hi
    exact ⟨a.chart i,hi,((a.smooth i).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt
      ((a.chart i).open_source.mem_nhds hz), a.immersion i _ hz⟩)
  obtain ⟨hp,hf⟩ := total_mass_pos_finite c (fun x => ⟨x,cover x⟩)
  exact normalizedIntrinsic_probability hp hf

theorem regular_and_shared_bounds {ι : Type*} {V Q : Set E} [Nonempty V]
    (a : EmbeddedAtlas D V ι) (hV : IsCompact V) (hδ : 0 < Module.finrank ℝ D)
    (hQ : IsCompact Q) (hreg : Q ⊆ regular a) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ (rule : Selection V (Module.finrank ℝ E))
      (n : ℕ), N ≤ n → ∀ u v : E, segment ℝ u v ⊆ Q →
        expected rule (surfaceLaw V (Module.finrank ℝ D)) n u v ≤
            C * (1 + dist u v * (n:ℝ)^(1/(Module.finrank ℝ D:ℝ))) ∧
        ((∃ o r, (u,o,r) ∈ family V Q ∧ (v,o,r) ∈ family V Q) →
          expected rule (surfaceLaw V (Module.finrank ℝ D)) n u v ≤ C) := by
  let δ := Module.finrank ℝ D
  let μ := normalizedIntrinsic V δ
  let : IsProbabilityMeasure μ := probability a hV
  have hden : BoundedDensity δ μ 1 1 := by
    intro S _
    simp [μ, normalizedIntrinsic_real]
  let ν := ambientLaw μ
  let : IsProbabilityMeasure ν := by dsimp [ν, ambientLaw]; infer_instance
  have hs := SamplingLaw.intrinsic_law_on_support hV.isClosed.measurableSet μ hden
  obtain ⟨A,hA,N,walk⟩ := compact_estimate a hV hδ hQ hreg (m:=1) (M:=1) zero_lt_one zero_lt_one
  obtain ⟨B,_,shared⟩ := SharedSupportWalk.common_ball_bound a hV hQ hreg hδ
    (m:=1) (M:=1) zero_lt_one zero_lt_one
  refine ⟨max A B, hA.trans_le (le_max_left ..), max 1 N, ?_⟩
  intro rule n hn u v hseg
  refine ⟨(walk rule ν hs n ((le_max_right 1 N).trans hn) u v hseg).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)), ?_⟩
  rintro ⟨o,r,hu,hv⟩
  have hm := (measurable_ball_and_segment_counts (fun I : Finset (Fin n) => I)
    (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)).2 u v
  exact (shared μ hden u v o r hu hv n ((le_max_left 1 N).trans hn)
    (rule.cells n) (rule.emptySpheres n) (rule.size n) hm).trans (le_max_right ..)

end Crossings.SurfaceCounts
