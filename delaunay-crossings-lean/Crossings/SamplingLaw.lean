-- Density bounds with respect to normalized intrinsic Hausdorff measure.
import Crossings.ChartMass

noncomputable section

namespace Crossings.SamplingLaw

open Set MeasureTheory MeasureTheory.Measure Crossings.ChartMass

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

def OnSupport (V : Set E) (δ : ℕ) (ν : Measure E) (m M : ℝ) : Prop :=
  ν Vᶜ = 0 ∧ ∀ W ⊆ V, MeasurableSet W →
    m * (μH[(δ:ℝ)].real W / μH[(δ:ℝ)].real V) ≤ ν.real W ∧
    ν.real W ≤ M * (μH[(δ:ℝ)].real W / μH[(δ:ℝ)].real V)

theorem exists_intrinsic_law {V : Set E} (hV : MeasurableSet V) {δ : ℕ} {m M : ℝ}
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : OnSupport V δ ν m M) :
    ∃ μ : Measure V, IsProbabilityMeasure μ ∧ μ.map Subtype.val = ν ∧ BoundedDensity δ μ m M := by
  let μ := ν.comap (Subtype.val : V → E)
  have heq : μ.map Subtype.val = ν := (map_comap_subtype_coe hV ν).trans
    (restrict_eq_self_of_ae_mem (ae_iff.mpr hν.1))
  have prob : IsProbabilityMeasure μ := ⟨by
    have eqn := Measure.map_apply (μ:=μ) (f:=Subtype.val) measurable_subtype_coe (MeasurableSet.univ : MeasurableSet (univ:Set E))
    simpa only [heq, measure_univ, preimage_univ] using eqn.symm⟩
  refine ⟨μ,prob,heq,?_⟩
  intro W hW
  have h := hν.2 (Subtype.val '' W) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    ((MeasurableEmbedding.subtype_coe hV).measurableSet_image.mpr hW)
  have htotal : (μH[(δ:ℝ)] : Measure E) V = (μH[(δ:ℝ)] : Measure V) univ := by
    simpa using subtype_patch_mass V δ univ
  simpa only [measureReal_def, subtype_patch_mass, htotal, μ, comap_subtype_coe_apply hV]
    using h

theorem intrinsic_law_on_support {V : Set E} (hV : MeasurableSet V) {δ : ℕ} {m M : ℝ} (μ : Measure V)
    (hμ : BoundedDensity δ μ m M) : OnSupport V δ (μ.map Subtype.val) m M := by
  refine ⟨by rw [Measure.map_apply measurable_subtype_coe hV.compl]; simp, ?_⟩
  intro W hWV hW
  have hid : Subtype.val '' ((Subtype.val : V → E) ⁻¹' W) = W := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hWV]
  have hw := subtype_patch_mass V δ ((Subtype.val : V → E) ⁻¹' W)
  rw [hid] at hw
  have htotal : (μH[(δ:ℝ)] : Measure E) V = (μH[(δ:ℝ)] : Measure V) univ := by
    simpa using subtype_patch_mass V δ univ
  simpa only [measureReal_def, hw, htotal, Measure.map_apply measurable_subtype_coe hW] using
    hμ ((Subtype.val : V → E) ⁻¹' W) (hW.preimage measurable_subtype_coe)

end Crossings.SamplingLaw
