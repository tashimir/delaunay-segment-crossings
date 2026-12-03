-- Sampling laws for Delaunay crossings of a closed curve.
import Crossings.SoCG.Supplement.Base

noncomputable section

open Set Metric Filter MeasureTheory Real
open Crossings Crossings.SoCG
open Crossings.CircleGeometry (Space)
open scoped Topology ContDiff

namespace Crossings.SoCG.CurveLawUnique

theorem image_period (L : SmoothCircleLength.Loop) :
    L.curve '' SmoothCircleLength.periodSet = L.Γ := by
  apply Subset.antisymm
  · rintro _ ⟨t, -, rfl⟩
    rw [← L.range_curve]
    exact mem_range_self t
  · rw [← L.range_curve]
    rintro _ ⟨t, rfl⟩
    have hp : (0:ℝ) < 2 * π := by positivity
    refine ⟨toIcoMod hp (-π) t, ?_, ?_⟩
    · exact toIcoMod_mem_Ico hp (-π) t
    · rw [toIcoMod]
      exact L.periodic.sub_zsmul_eq _

theorem loop_law_unique (L : SmoothCircleLength.Loop) (ν : Measure Space)
    [IsProbabilityMeasure ν] (supp : ν L.Γᶜ = 0)
    (mass : ∀ S : Set ℝ, MeasurableSet S → S ⊆ SmoothCircleLength.periodSet →
      ν.real (L.curve '' S) = (∫ x in S, ‖deriv L.curve x‖) / L.length) :
    ν = L.sampling := by
  have hΓ : MeasurableSet L.Γ := L.compact.isClosed.measurableSet
  have aeν : ∀ᵐ x ∂ν, x ∈ L.Γ := by rw [ae_iff]; exact supp
  have aeL : ∀ᵐ x ∂L.sampling, x ∈ L.Γ := by rw [ae_iff]; exact L.supported
  ext B hB
  set S := L.curve ⁻¹' B ∩ SmoothCircleLength.periodSet with hS
  have mS : MeasurableSet S := (L.smooth.continuous.measurable hB).inter measurableSet_Ico
  have img : L.curve '' S = B ∩ L.Γ := by
    rw [← image_period L]
    ext x
    constructor
    · rintro ⟨t, ⟨htB, htP⟩, rfl⟩
      exact ⟨htB, t, htP, rfl⟩
    · rintro ⟨hxB, t, htP, rfl⟩
      exact ⟨t, ⟨hxB, htP⟩, rfl⟩
  have eν : ν B = ν (L.curve '' S) := by
    rw [img, ← Measure.restrict_apply hB, Measure.restrict_eq_self_of_ae_mem aeν]
  have eL : L.sampling B = L.sampling (L.curve '' S) := by
    rw [img, ← Measure.restrict_apply hB, Measure.restrict_eq_self_of_ae_mem aeL]
  rw [eν, eL, ← ENNReal.ofReal_toReal (measure_ne_top ν (L.curve '' S)),
    ← ENNReal.ofReal_toReal (measure_ne_top L.sampling (L.curve '' S)),
    ← measureReal_def, ← measureReal_def, mass S mS inter_subset_right,
    L.image_mass mS inter_subset_right]
  rfl

theorem F1_law_characterized {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/3) :
    ∃ L : SmoothCircleLength.Loop, ∀ ν : Measure Space, IsProbabilityMeasure ν →
      ν L.Γᶜ = 0 →
      (∀ S : Set ℝ, MeasurableSet S → S ⊆ SmoothCircleLength.periodSet →
        ν.real (L.curve '' S) = (∫ x in S, ‖deriv L.curve x‖) / L.length) →
      ν = L.sampling := by
  obtain ⟨L, -⟩ := theorem_F_1 hε hε'
  exact ⟨L, fun ν _ supp mass => loop_law_unique L ν supp mass⟩

example : @QRT.CrossedDelaunayTetrahedron = @EXA.CrossedDelaunayTetrahedron := rfl

theorem finrank_space : Module.finrank ℝ Space = 3 := by simp [CircleGeometry.Space]

theorem canonical_zero_of_thin (V : Set Space) {n : ℕ} (y : Fin n → Space)
    (thin : ¬ (interior (convexHull ℝ (range y))).Nonempty) (a b : Space) :
    (SegmentCount.hits ((CoherentSelection.rule V finrank_space).cells n y)
      (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card = 0 := by
  have h := CoherentApplication.selected_empty_of_no_interior finrank_space thin
  simp [CoherentSelection.rule, h, SegmentCount.hits]

theorem canonical_full_and_compatible {n : ℕ} {y : Fin n → Space}
    (full : (interior (convexHull ℝ (range y))).Nonempty) :
    (∀ I ∈ CoherentSelection.indices finrank_space y,
      I.card = 4 ∧ AffineIndependent ℝ (fun i : I => y i)) ∧
    ∀ I ∈ CoherentSelection.indices finrank_space y,
      ∀ J ∈ CoherentSelection.indices finrank_space y, I ≠ J →
      Disjoint (interior (CoherentFaces.region y (I : Set (Fin n))))
        (interior (CoherentFaces.region y (J : Set (Fin n)))) := by
  have T := CoherentApplication.selected_triangulates finrank_space full
  exact ⟨fun I hI => ⟨T.size I hI, T.independent I hI⟩,
    fun I hI J hJ ne => (T.compatible I hI J hJ ne).2.2.2⟩

end Crossings.SoCG.CurveLawUnique
