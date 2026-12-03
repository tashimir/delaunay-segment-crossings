-- Affine independence and the empty-sphere general position tests for a connected analytic curve.
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Crossings.AnalyticCurveLift
import Crossings.AnalyticCurveSamplingPosition

noncomputable section
namespace Crossings.AnalyticCurveGeneralPositionTheorem
open Set Filter MeasureTheory MeasureTheory.Measure Metric Occupancy
open AnalyticCurveLift AnalyticCurveSamplingPosition
open scoped InnerProductSpace Topology

theorem measurable_lift {d : ℕ} : Measurable (lift (d:=d)) := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin (d+1) => ℝ)).symm
  have c : Continuous (fun x : Coord d => WithLp.ofLp (lift x)) := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_norm.pow 2
    · exact (EuclideanSpace.proj (𝕜:=ℝ) j).continuous
  exact (T.continuous.comp c).measurable

theorem of_nulls {d : ℕ} (μ : Measure (Coord d)) [IsProbabilityMeasure μ]
    (plane : SliceGeneralPosition.HyperplaneNull μ)
    (lifted : SliceGeneralPosition.HyperplaneNull (μ.map lift)) (n : ℕ) :
    ∀ᵐ x ∂sampleLaw μ n,
      (∀ e : Fin (d+1) ↪ Fin n, AffineIndependent ℝ (x ∘ e)) ∧
      ∀ e : Fin ((d+1)+1) ↪ Fin n, ¬ ∃ c : Coord d, ∃ r : ℝ, ∀ i, x (e i)∈Metric.sphere c r := by
  let : IsProbabilityMeasure (μ.map lift) :=
    (Measure.isProbabilityMeasure_map_iff measurable_lift.aemeasurable).mpr inferInstance
  have lo := all_subfamilies μ plane d n (by simp [Coord])
  have hi := all_subfamilies (μ.map lift) lifted (d+1) n (by simp [Coord])
  have mk : MeasurePreserving lift μ (μ.map lift) := ⟨measurable_lift,rfl⟩
  have joint := measurePreserving_pi (fun _:Fin n => μ) (fun _ => μ.map lift) (fun _ => mk)
  filter_upwards [lo,joint.quasiMeasurePreserving.tendsto_ae hi] with x lower upper
  exact ⟨lower,fun e => not_cospherical (upper e)⟩

theorem general_position {d : ℕ} {γ : ℝ → Coord d} (an : ∀ t, AnalyticAt ℝ γ t)
    (plane : ∀ v : Coord d, v≠0 → ∀ c : ℝ, ∃ t, ⟪v,γ t⟫_ℝ≠c)
    (sphere : ∀ c : Coord d, ∀ r : ℝ, ∃ t, γ t∉Metric.sphere c r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _:Fin n => ν.map γ),
      (∀ e : Fin (d+1) ↪ Fin n, AffineIndependent ℝ (x ∘ e)) ∧
      ∀ e : Fin ((d+1)+1) ↪ Fin n, ¬ ∃ c : Coord d, ∃ r : ℝ, ∀ i, x (e i)∈Metric.sphere c r := by
  have mg : Measurable γ := (continuous_iff_continuousAt.mpr fun t => (an t).continuousAt).measurable
  let : IsProbabilityMeasure (ν.map γ) := (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  apply of_nulls (ν.map γ) (hyperplane_null an plane ν) _ n
  rw [Measure.map_map measurable_lift mg]
  exact hyperplane_null (fun t => analytic_lift (an t)) (nondegenerate plane sphere) ν

end Crossings.AnalyticCurveGeneralPositionTheorem
