-- Crossing counts for a fixed pair of query balls.
import Crossings.CurveSelectionExpectation
import Crossings.CurveTailEvent
import Crossings.CurveStrictCrossings

noncomputable section
namespace Crossings.CurveCountConclusion
open Set Filter Metric MeasureTheory MeasureTheory.Measure Real CircleGeometry Occupancy
open CurveSimultaneousPhysical

def Counts (Γ : Set Space) (μ : Measure Space) [IsProbabilityMeasure μ] (u v : Space) (ρ p : ℝ) : Prop :=
  ∃ b>0, ∃ c>0,
    (∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → Space), MeasurableSet E ∧
      1-exp (-c*(n:ℝ)^(1/3:ℝ))≤(sampleLaw μ n).real E ∧
      ∀ s∈E, b*(n:ℝ)^p≤((commonCells s u v ρ).card:ℝ)) ∧
    (∀ᵐ stream ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
      b*(n:ℝ)^p≤((commonCells (fun i : Fin n => stream i) u v ρ).card:ℝ)) ∧
    (∀ n (s : Fin n → Space), commonCells s u v ρ ⊆
      StrictDelaunayCell.commonCells s 3 (ball u ρ ×ˢ ball v ρ)) ∧
    (∀ l∈ball u ρ, ∀ r∈ball v ρ, (b:EReal) ≤ liminf (fun n : ℕ =>
      (((∫ s, ((CurveStrictCrossings.cells s l r).card:ℝ) ∂sampleLaw μ n)/(n:ℝ)^p:ℝ):EReal)) atTop) ∧
    ∀ rule : RegularTheorem.Selection Γ 3, (∀ᶠ n : ℕ in atTop, ∀ᵐ s ∂sampleLaw μ n,
      (interior (convexHull ℝ (range s))).Nonempty → ∀ y∈convexHull ℝ (range s),
        ∃ T∈rule.cells n s, y∈WindowWalk.simplex T) →
      ∀ l∈ball u ρ, ∀ r∈ball v ρ, (b:EReal) ≤ liminf (fun n : ℕ =>
        ((RegularTheorem.expected rule μ n l r / (n:ℝ)^p:ℝ):EReal)) atTop

theorem counts {Γ : Set Space} (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (mΓ : MeasurableSet Γ) (sup : μ Γᶜ=0) {u v : Space} {ρ b c p : ℝ} (hp : 0<ρ) (hb : 0<b) (hc : 0<c)
    (tail : ∀ᶠ n : ℕ in atTop, (sampleLaw μ n).real {s | ((commonCells s u v ρ).card:ℝ)<b*(n:ℝ)^p}
      ≤ exp (-c*(n:ℝ)^(1/3:ℝ)))
    (ae : ∀ᵐ stream ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
      b*(n:ℝ)^p≤((commonCells (fun i : Fin n => stream i) u v ρ).card:ℝ)) :
    Counts Γ μ u v ρ p := by
  refine ⟨b,hb,c,hc,?_,ae,fun _ _ => StrictDelaunaySelection.guarded_subset hp,?_,?_⟩
  · filter_upwards [tail] with n t
    exact CurveTailEvent.event_of_tail _ _ t
  · intro l hl r hr
    exact CurveStrictCrossings.strict_liminf μ hb hc hl hr tail
  · intro rule cover
    exact CurveSelectionExpectation.fixed_segment rule μ mΓ sup cover hp hb hc tail

end Crossings.CurveCountConclusion
