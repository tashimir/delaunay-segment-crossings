-- Joint and expected crossing counts for the same pair of fixed query balls.
import Crossings.ExactFamilyRates
import Crossings.CurveCountConclusion

noncomputable section
namespace Crossings.ExactFamilyConclusion
open Set Filter Metric MeasureTheory MeasureTheory.Measure Real CircleGeometry Occupancy
open CurveSimultaneousPhysical

def Counts (Γ : Set Space) (μ : Measure Space) [IsProbabilityMeasure μ] (u v : Space) (ρ : ℝ) : Prop :=
  CurveCountConclusion.Counts Γ μ u v ρ (4/3)

theorem counts {Γ : Set Space} (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (mΓ : MeasurableSet Γ) (sup : μ Γᶜ=0) {u v : Space} {ρ b c : ℝ} (hp : 0<ρ) (hb : 0<b) (hc : 0<c)
    (tail : ∀ᶠ n : ℕ in atTop, (sampleLaw μ n).real {s | ((commonCells s u v ρ).card:ℝ)<b*(n:ℝ)^(4/3:ℝ)}
      ≤ exp (-c*(n:ℝ)^(1/3:ℝ)))
    (ae : ∀ᵐ stream ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
      b*(n:ℝ)^(4/3:ℝ)≤((commonCells (fun i : Fin n => stream i) u v ρ).card:ℝ)) :
    Counts Γ μ u v ρ :=
  CurveCountConclusion.counts (p := (4/3)) μ mΓ sup hp hb hc tail ae

end Crossings.ExactFamilyConclusion
