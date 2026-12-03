-- Transfer of sample-hull coverage and of normalized segment lengths through the stretch.
import Crossings.AxialSpheroidHyperplanes

noncomputable section

namespace Crossings.AxialSpheroidCoverage

open Set Metric MeasureTheory Crossings.Secant Crossings.SupportSlopes Crossings.SliceWalkUpper
open Crossings.Occupancy Crossings.AxialSpheroid Crossings.SegmentCount

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {V : Set E} {H L : E → ℝ} {scale β : ℝ} {d n : ℕ}

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem sampleHull_image (T : E ≃L[ℝ] E) (ω : Fin n → V) :
    T '' interior (convexHull ℝ (range (points ω))) =
      interior (convexHull ℝ (range (points (sampleMap T V n ω)))) := by
  rw [show T '' interior (convexHull ℝ (range (points ω))) =
    interior (T '' convexHull ℝ (range (points ω))) from T.toHomeomorph.image_interior _]
  apply congrArg interior
  change T.toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull,← range_comp]
  rfl

theorem pull_covers (T : E ≃L[ℝ] E) (hl : 0<scale) (hheight : ∀ x∈V, L (T x)=scale*H x+β)
    (rule : Selection (T '' V) L d)
    (covered : ∀ ω : Fin n→(T '' V), ∀ q∈interior (convexHull ℝ (range (points ω))),
      ∃ s∈rule.cells n ω, (interior (region ω s)).Nonempty ∧ q∈region ω s) :
    ∀ ω : Fin n→V, ∀ q∈interior (convexHull ℝ (range (points ω))),
      ∃ s∈(pullSelection T hl hheight rule).cells n ω,
        (interior (region ω s)).Nonempty ∧ q∈region ω s := by
  intro ω q hq
  have mem : T q ∈ interior (convexHull ℝ (range (points (sampleMap T V n ω)))) :=
    sampleHull_image T ω ▸ mem_image_of_mem T hq
  obtain ⟨s,hs,full,inS⟩ := covered _ _ mem
  have interiorEq : T '' interior (region ω s) = interior (region (sampleMap T V n ω) s) :=
    (T.toHomeomorph.image_interior _).trans (congrArg interior (region_image T ω s))
  refine ⟨s,hs,?_,?_⟩
  · rwa [← interiorEq,Set.image_nonempty] at full
  · rw [← region_image,Set.mem_image] at inS
    obtain ⟨w,hw,eq⟩ := inS
    exact T.injective eq ▸ hw

def pulledLaw (T : E ≃L[ℝ] E) (V : Set E) (μ : Measure (T '' V)) : Measure V :=
  μ.map (siteMap T V).symm

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem map_pulledLaw (T : E ≃L[ℝ] E) (μ : Measure (T '' V)) :
    MeasurePreserving (siteMap T V) (pulledLaw T V μ) μ :=
  ⟨(siteMap T V).continuous.measurable,(siteMap T V).toMeasurableEquiv.map_map_symm⟩

omit [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
theorem prob_pulledLaw (T : E ≃L[ℝ] E) (μ : Measure (T '' V)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (pulledLaw T V μ) := by
  unfold pulledLaw
  infer_instance

theorem axis_ratio {k : ℕ} {R a : ℝ} (hR : 0<R) (ha : 0<a) (x y : Site (k+1)) :
    |(stretch k R a hR ha y) 0 - (stretch k R a hR ha x) 0|/R = |y 0-x 0| := by
  rw [AxialSpheroid.axis,AxialSpheroid.axis,← mul_sub,abs_mul,abs_of_pos hR]
  field_simp

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem segment_pull (T : E ≃L[ℝ] E) {Q : Set E} {u v : E}
    (sub : segment ℝ u v ⊆ T '' Q) : segment ℝ (T.symm u) (T.symm v) ⊆ Q := by
  have eq : T '' segment ℝ (T.symm u) (T.symm v) = segment ℝ u v := by
    rw [show T '' segment ℝ (T.symm u) (T.symm v) = _ from image_segment ℝ T.toAffineMap _ _]
    simp
  intro x hx
  have hy := sub (eq ▸ mem_image_of_mem T hx)
  obtain ⟨w,hw,he⟩ := hy
  exact T.injective he ▸ hw

end Crossings.AxialSpheroidCoverage
