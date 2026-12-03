-- General position of the actual arclength mixture on the two analytic circles.
import Crossings.AnalyticLinkSections
import Crossings.AnalyticLinkSampling
import Crossings.AnalyticCurveGeneralPositionTheorem

noncomputable section
namespace Crossings.AnalyticLinkGeneralPosition
open Set Real MeasureTheory Metric CircleGeometry AnalyticLinkEmbedding AnalyticLinkProjection AnalyticLinkSampling
open AnalyticLinkArcCharts AnalyticCurveLift AnalyticCurveGeneralPositionTheorem SliceGeneralPosition Occupancy
open scoped InnerProductSpace ENNReal

theorem finite_section (i : Bool) {A B C D e : ℝ} (nz : ¬(A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ e=0)) :
    (range (curve i) ∩ {y | AnalyticLinkSections.q A B C D e y = 0}).Finite := by
  let f := fun t => AnalyticLinkSections.q A B C D e (curve i t)
  have co (t : ℝ) (j : Fin 3) := ((EuclideanSpace.proj (𝕜:=ℝ) j).analyticAt _).comp (f:=curve i) (analytic_curve i t)
  have an (t : ℝ) : AnalyticAt ℝ f t :=
    (((((analyticAt_const.mul (AnalyticCurveGeneralPosition.norm_sq_analytic (analytic_curve i t))).add
      (analyticAt_const.mul (co t 0))).add (analyticAt_const.mul (co t 1))).add
      (analyticAt_const.mul (co t 2))).add analyticAt_const)
  have w : ∃ t, f t≠0 := by by_contra! h; exact nz (AnalyticLinkSections.identity i h)
  have small := AnalyticCurveGeneralPosition.finite_zeros an w (isCompact_Icc (a:=left) (b:=left+2*π))
  apply (small.image (curve i)).subset
  rintro y ⟨hy,h⟩
  rw [←image_fundamental] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  exact ⟨t,⟨Ico_subset_Icc_self ht,h⟩,rfl⟩

private theorem raw_null (i : Bool) : HyperplaneNull (raw i) ∧ HyperplaneNull ((raw i).map lift) := by
  let ν := (volume.withDensity (fun x => ENNReal.ofReal (speed i x))).restrict fundamental
  have : NullSingletonClass ν := ⟨fun x => by
    rw [show ν {x} = _ from Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left ((withDensity_absolutelyContinuous volume _) (measure_singleton x))⟩
  have an := analytic_curve i
  have np := AnalyticLinkSections.nonplanar i
  have ns := AnalyticLinkSections.nonspherical i
  have mc := (continuous_iff_continuousAt.mpr (fun t => (an t).continuousAt)).measurable
  refine ⟨AnalyticCurveSamplingPosition.hyperplane_null an np ν,?_⟩
  change HyperplaneNull ((ν.map (curve i)).map lift)
  rw [Measure.map_map measurable_lift mc]
  exact AnalyticCurveSamplingPosition.hyperplane_null (fun t => analytic_lift (an t)) (nondegenerate np ns) ν

theorem general_position (n : ℕ) :
    ∀ᵐ x ∂sampleLaw sampling n, (∀ e : Fin 4 ↪ Fin n, AffineIndependent ℝ (x ∘ e)) ∧
      ∀ e : Fin 5 ↪ Fin n, ¬ ∃ c : Space, ∃ r : ℝ, ∀ j, x (e j)∈sphere c r := by
  apply of_nulls (d:=3)
  · intro v hv c
    simp [sampling,Measure.smul_apply,Measure.add_apply,(raw_null true).1 v hv c,(raw_null false).1 v hv c]
  · intro v hv c
    rw [sampling,Measure.map_smul _ measurable_lift.aemeasurable,Measure.map_add _ _ measurable_lift]
    simp [Measure.smul_apply,Measure.add_apply,(raw_null true).2 v hv c,(raw_null false).2 v hv c]

end Crossings.AnalyticLinkGeneralPosition
