-- The shortest-axis estimate for every position and orientation of the ellipsoid.
import Crossings.EllipsoidAtlas
import Crossings.EllipsoidContacts
import Crossings.SurfaceCounts
import Crossings.RigidRegular

noncomputable section

namespace Crossings.EllipsoidTheorem

open Set Metric MeasureTheory
open Crossings EllipsoidSupport RegularManifold RegularTheorem SurfaceCounts RigidRegular

variable {k : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def axis (k : ℕ) : Space k := WithLp.toLp 2 (Fin.cons (1:ℝ) (fun _ : Fin k => 0))

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem parallel_iff (T : Space k ≃ᵃⁱ[ℝ] F) (u v : F) :
    (∃ t : ℝ, v-u = t • T.linearIsometryEquiv (axis k)) ↔
    ∀ i : Fin k, (T.symm u) i.succ = (T.symm v) i.succ := by
  have move : T.linearIsometryEquiv (T.symm v - T.symm u) = v-u := by
    simpa only [vsub_eq_sub, T.apply_symm_apply] using T.map_vsub (T.symm v) (T.symm u)
  constructor
  · rintro ⟨t,ht⟩ i
    have eqn : T.symm v - T.symm u = t • axis k :=
      T.linearIsometryEquiv.injective (by rw [move,ht,map_smul])
    have he := congrArg (fun w : Space k => w i.succ) eqn
    have hzero : (T.symm v) i.succ - (T.symm u) i.succ = 0 := by simpa [axis] using he
    exact (sub_eq_zero.mp hzero).symm
  · intro h
    refine ⟨(T.symm v) 0 - (T.symm u) 0,?_⟩
    rw [← move, ← map_smul]
    apply congrArg T.linearIsometryEquiv
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [axis]
    · simp [axis,h j]

theorem proposition_4_4 (hk : 0 < k) (a : Fin (k+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hs : ∀ i : Fin k, a 0 < a i.succ)
    (T : Space k ≃ᵃⁱ[ℝ] F) :
    frontier (T '' solid a) = T '' boundary a ∧
    interior (T '' solid a) ⊆ regular (movedAtlas T (EllipsoidAtlas.atlas a ha)) ∧
    ∀ Q ⊆ interior (T '' solid a), IsCompact Q →
      ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ (rule : Selection (T '' boundary a) (k+1)) (n : ℕ), N ≤ n →
        ∀ u v : F, segment ℝ u v ⊆ Q →
          expected rule (surfaceLaw (T '' boundary a) k) n u v ≤ C*(1+dist u v*(n:ℝ)^(1/(k:ℝ))) ∧
          ((∃ t : ℝ, v-u = t • T.linearIsometryEquiv (axis k)) →
            expected rule (surfaceLaw (T '' boundary a) k) n u v ≤ C) := by
  let A : EmbeddedAtlas (EuclideanSpace ℝ (Fin k)) (boundary a) (Fin (k+1) × Bool) := EllipsoidAtlas.atlas a ha
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp
  have full : Module.finrank ℝ F = k+1 := by
    rw [← T.linearIsometryEquiv.toLinearEquiv.finrank_eq]
    simp [Space]
  have hi : T '' interior (solid a) = interior (T '' solid a) := T.toHomeomorph.image_interior _
  have hfront : frontier (T '' solid a) = T '' boundary a := by
    rw [← show T '' frontier (solid a) = frontier (T '' solid a) from T.toHomeomorph.image_frontier _,
      (show frontier (solid a) = boundary a from EllipsoidBody.frontier_solid a ha)]
  have reg : interior (T '' solid a) ⊆ regular (movedAtlas T A) := by
    rw [← hi]
    rintro _ ⟨x,hx,rfl⟩
    exact map_regular T A (EllipsoidContacts.regular_interior ha hs A dim hx)
  refine ⟨hfront,reg,?_⟩
  intro Q hQ hc
  have hV : IsCompact (T '' boundary a) := (EllipsoidBody.compact_boundary a ha).image T.continuous
  let : Nonempty (T '' boundary a) := ((EllipsoidBody.nonempty_boundary a ha).image T).coe_sort
  have H := regular_and_shared_bounds (movedAtlas T A) hV (by rwa [dim]) hc (hQ.trans reg)
  rw [dim,full] at H
  obtain ⟨C,hC,N,h⟩ := H
  refine ⟨C,hC,N,?_⟩
  intro rule n hn u v hseg
  obtain ⟨walk,shared⟩ := h rule n hn u v hseg
  refine ⟨walk,fun haxis => shared ?_⟩
  have back {w : F} (hw : w ∈ Q) : level a (T.symm w) < 1 := by
    have hw' := hQ hw
    rw [← hi] at hw'
    obtain ⟨x,hx,he⟩ := hw'
    subst w
    rw [T.symm_apply_apply]
    change x ∈ {y | level a y < 1}
    rwa [← (show interior (solid a) = {y | level a y < 1} from EllipsoidBody.interior_solid a ha)]
  have hu := hseg (left_mem_segment ℝ u v)
  have hv := hseg (right_mem_segment ℝ u v)
  let P := T ⁻¹' Q
  have hp {w : F} (hw : w ∈ Q) : T.symm w ∈ P := by
    change T (T.symm w) ∈ Q
    rwa [T.apply_symm_apply]
  obtain ⟨o,r,hou,hov⟩ := common_support ha hs (back hu) (back hv) (hp hu) (hp hv)
    ((parallel_iff T u v).mp haxis)
  have eqQ : T '' P = Q := T.surjective.image_preimage _
  refine ⟨T o,r,?_,?_⟩
  · simpa only [T.apply_symm_apply,eqQ] using (family_image T).mpr hou
  · simpa only [T.apply_symm_apply,eqQ] using (family_image T).mpr hov

end Crossings.EllipsoidTheorem
