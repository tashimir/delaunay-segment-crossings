-- Two-sided contact configurations give an open neighbourhood before the scale, density bounds and finite moment order are chosen.
import Crossings.InterfaceMomentPatches

noncomputable section
namespace Crossings.InterfaceMomentGeometry
open Set Metric MeasureTheory Crossings.InterfaceWindow Crossings.InterfaceLocalization
open Crossings.SupportSlopes Crossings.SphereSupport Crossings.SegmentCount Crossings.WindowWalk
open Crossings.SamplingLaw Crossings.TangentIncidence Crossings.InterfaceCharts Crossings.Occupancy
open scoped InnerProductSpace

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

open InterfaceCount

theorem of_configurations {V : Set E} [Nonempty V] (hV : IsCompact V)
    (T : E → Submodule ℝ E) (atlas : RegularTangentAtlas D V T)
    (hδ : 0 < Module.finrank ℝ D)
    (q₀ : E) (J : ℕ) (hJ : 0 < J) (c : Constants)
    (available : ∀ μ₀ > (0:ℝ), ∃ U : Set E, IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
      ∀ y ∈ U, ∃ j k, j+k ≤ J ∧ Nonempty (Configuration V T y c μ₀ j k)) :
    ∃ U : Set E, IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
    ∀ m M p : ℝ, 0 < m → 0 < M → 1 ≤ p →
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ (rule : RegularTheorem.Selection V (Module.finrank ℝ E))
      (ν : Measure E) [IsProbabilityMeasure ν], OnSupport V (Module.finrank ℝ D) ν m M →
      ∀ n : ℕ, 0 < n → ∀ y ∈ U,
      let count := fun ω => ((hits (rule.cells n ω) simplex
        (ball y (b/(n:ℝ)^(1/(Module.finrank ℝ D:ℝ))))).card : ℝ)
      AEStronglyMeasurable count (sampleLaw ν n) ∧ eLpNorm count (ENNReal.ofReal p) (sampleLaw ν n) ≤ ENNReal.ofReal C := by
  obtain ⟨U,hU,hq,hin,windows⟩ := windows_of_configurations hV T atlas hδ q₀ J c available
  refine ⟨U,hU,hq,hin,?_⟩
  intro m M p hm hM hp
  obtain ⟨b,diam,a,ha,A,hA,charts⟩ := windows m M hm hM
  let laws := {ν : Measure E | IsProbabilityMeasure ν ∧ OnSupport V (Module.finrank ℝ D) ν m M}
  obtain ⟨C,hC,bound⟩ := InterfaceMomentPatches.of_windows hV.isClosed.measurableSet
    (Module.finrank ℝ E) (Module.finrank ℝ D) J hδ hJ b diam laws (fun _ h => h.2.1)
    ha hA hp charts
  refine ⟨b.γ/2,half_pos b.radius_pos,C,hC,?_⟩
  intro rule ν prob hν n hn y hy
  exact bound rule ν ⟨prob,hν⟩ n hn y hy

end Crossings.InterfaceMomentGeometry
