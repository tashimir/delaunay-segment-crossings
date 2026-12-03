-- Covering a segment by axial windows at the scale 1/n.
import Crossings.SliceEnclosure
import Crossings.SegmentCount

noncomputable section

namespace Crossings.SliceSegmentCover

open Set Metric Crossings.SliceEnclosure Crossings.SegmentCount

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

def openBox (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] U) (q : E) (ρ t : ℝ) : Set E :=
  {p | |x p-x q|<ρ*t ∧ ‖y p-y q‖<ρ}

theorem segment_cover (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] U) (a b : E) {ρ t : ℝ} (hr : 0<ρ) (ht : 0<t) :
    ∃ (k : ℕ) (q : Fin k → E),
      (k:ℝ) ≤ 1 + max (|x b-x a|/t) ‖y b-y a‖ /ρ ∧
      (∀ i, q i∈segment ℝ a b) ∧
      ∀ p∈segment ℝ a b, ∃ i, p ∈ openBox x y (q i) ρ t := by
  let f := scaled x y a t
  obtain ⟨k,z,card,midpoints,cover⟩ := segment_ball_cover (f a) (f b) hr
  have img : f '' segment ℝ a b = segment ℝ (f a) (f b) := image_segment ℝ f a b
  choose q qmem fq using fun i => img.symm ▸ midpoints i
  have rescale (p q : E) : dist (f p) (f q) = max (|x p-x q|/t) ‖y p-y q‖ := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    change max (|(x p-x a)/t-(x q-x a)/t|) ‖(y p-y a)-(y q-y a)‖=_
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht, sub_sub_sub_cancel_right]
  refine ⟨k,q,?_,qmem,?_⟩
  · simpa only [dist_comm (f a),rescale] using card
  · intro p hp
    obtain ⟨i,hi⟩ := cover _ (img ▸ mem_image_of_mem f hp)
    have small : dist (f p) (f (q i)) < ρ := by simpa only [fq, mem_ball] using hi
    rw [rescale] at small
    exact ⟨i,(div_lt_iff₀ ht).mp (max_lt_iff.mp small).1,(max_lt_iff.mp small).2⟩

end Crossings.SliceSegmentCover
