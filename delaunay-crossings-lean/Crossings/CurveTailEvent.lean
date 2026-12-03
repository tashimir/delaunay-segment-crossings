-- Used in tetrahedra at fourth-order contacts on smooth curves and analytic links.
import Crossings.CurveSimultaneousRates

noncomputable section
namespace Crossings.CurveTailEvent
open Set MeasureTheory MeasureTheory.Measure

theorem event_of_tail {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (f : Y → ℝ) {b q : ℝ} (tail : μ.real {y | f y<b}≤q) :
    ∃ E : Set Y, MeasurableSet E ∧ 1-q≤μ.real E ∧ ∀ y∈E, b≤f y := by
  obtain ⟨bad,sub,ms,eq⟩ := exists_measurable_superset μ {y | f y<b}
  refine ⟨badᶜ,ms.compl,?_,fun y hy => le_of_not_gt (fun lt => hy (sub lt))⟩
  rw [measureReal_compl ms,show μ.real univ=1 by simp [measureReal_def]]
  have e : μ.real bad=μ.real {y | f y<b} := congrArg ENNReal.toReal eq
  linarith

end Crossings.CurveTailEvent
