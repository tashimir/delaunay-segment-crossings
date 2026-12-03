-- Equation (count) for the same random-sample count integrated in RegularTheorem.expected.
import Crossings.SoCG.TransverseCellCount
import Crossings.RegularTheorem

noncomputable section
open Set MeasureTheory Crossings.SegmentCount Crossings.WindowWalk
open scoped Classical

namespace Crossings.SoCG.TransverseCellCount

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

structure SampleIncidence (S F : Finset (Finset E)) (P : Set E) : Prop where
  covers : ∀ x ∈ interior P, ∃ i ∈ S, x ∈ simplex i
  separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (interior (simplex i)) (interior (simplex j))
  boundaries : ∀ i ∈ S, ∀ x ∈ interior P, x ∈ simplex i → x ∉ interior (simplex i) →
    ∃ f ∈ F, x ∈ simplex f
  faces : ∀ f ∈ F, ∀ i ∈ S, Disjoint (simplex f) (interior (simplex i))
  relative_inside : ∀ f ∈ F, intrinsicInterior ℝ (simplex f) ⊆ interior P
  relative_apart : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
    Disjoint (intrinsicInterior ℝ (simplex f)) (intrinsicInterior ℝ (simplex g))

theorem selected_count_eq {V : Set E} {d n : ℕ} (rule : RegularTheorem.Selection V d)
    (ω : Fin n → E) (support : ω ∈ samplesIn V n) (F : Finset (Finset E)) (a b : E)
    (inc : SampleIncidence (rule.cells n ω) F (convexHull ℝ (range ω)))
    (normal : Finset E → E →ᵃ[ℝ] ℝ) (plane : ∀ f ∈ F, ∀ x ∈ simplex f, normal f x = 0)
    (ab : a ≠ b) (ends : ∀ f ∈ F, a ∉ simplex f ∧ b ∉ simplex f)
    (proper : ∀ f ∈ F, ∀ x ∈ simplex f, x ∈ segment ℝ a b → x ∈ intrinsicInterior ℝ (simplex f))
    (cross : ∀ f ∈ F, (simplex f ∩ segment ℝ a b).Nonempty → normal f a ≠ normal f b) :
    (hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card =
      (if (interior (convexHull ℝ (range ω)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
      (hits F simplex (segment ℝ a b)).card := by
  classical
  have sub : Subdivision (rule.cells n ω) simplex F simplex (convexHull ℝ (range ω)) := by
    refine ⟨convex_convexHull ℝ _,fun i _ => convex_convexHull ℝ _,?_,
      inc.separate,inc.covers,inc.boundaries,inc.faces⟩
    intro i hi
    obtain ⟨J,_,rfl⟩ := (rule.encodes n ω support i).mp hi
    apply convexHull_mono
    intro x hx
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hx
    exact ⟨j,hj⟩
  exact count_eq _ _ _ _ _ a b sub (transverse_of_relative_interior F simplex _ a b normal
    plane inc.relative_inside inc.relative_apart ab ends proper cross)

end Crossings.SoCG.TransverseCellCount
