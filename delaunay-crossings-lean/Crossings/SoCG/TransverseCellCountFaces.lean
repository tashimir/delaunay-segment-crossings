-- Building the counting interface from ordinary incidence data for a pure simplex mesh.
import Crossings.SoCG.TransverseCellCountSelection

noncomputable section
open Set Crossings.WindowWalk Crossings.SegmentCount

namespace Crossings.SoCG.TransverseCellCount

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in

theorem boundary_hits_other {ι : Type*} {P : Set E} {C : Finset ι} {cell : ι → Set E}
    (closed : ∀ i ∈ C, IsClosed (cell i)) (cover : ∀ x ∈ interior P, ∃ i ∈ C, x ∈ cell i)
    {i : ι} {x : E} (hx : x ∈ interior P) (outside : x ∉ interior (cell i)) :
    ∃ j ∈ C, j ≠ i ∧ x ∈ cell j := by
  classical
  by_contra! h
  let W := ⋃ j ∈ C.erase i, cell j
  have hW : IsClosed W := isClosed_biUnion_finset fun j hj => closed j (Finset.mem_of_mem_erase hj)
  have away : x ∉ W := by
    intro a
    obtain ⟨j,b⟩ := mem_iUnion.mp a
    obtain ⟨hj,hxj⟩ := mem_iUnion.mp b
    have m := Finset.mem_erase.mp hj
    exact h j m.2 m.1 hxj
  have sub : interior P ∩ Wᶜ ⊆ cell i := by
    intro y hy
    obtain ⟨j,hj,hxj⟩ := cover y hy.1
    by_cases e : j = i
    · exact e ▸ hxj
    · exact (hy.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨e,hj⟩,hxj⟩⟩)).elim
  exact outside (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_interior.inter hW.isOpen_compl).mem_nhds (show x ∈ interior P ∩ Wᶜ from ⟨hx,away⟩)) sub))

theorem sampleIncidence_of_shared_faces (S F : Finset (Finset E)) (P : Set E)
    (full : ∀ i ∈ S, (interior (simplex i)).Nonempty)
    (cover : ∀ x ∈ interior P, ∃ i ∈ S, x ∈ simplex i)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (interior (simplex i)) (interior (simplex j)))
    (overlap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ interior P, x ∈ simplex i → x ∈ simplex j →
      ∃ f ∈ F, x ∈ simplex f)
    (shared : ∀ f ∈ F, ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ simplex f ⊆ simplex i ∩ simplex j)
    (inside : ∀ f ∈ F, intrinsicInterior ℝ (simplex f) ⊆ interior P)
    (apart : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
      Disjoint (intrinsicInterior ℝ (simplex f)) (intrinsicInterior ℝ (simplex g))) :
    SampleIncidence S F P := by
  classical
  have close (i : Finset E) : IsClosed (simplex i) := (i.finite_toSet.isCompact_convexHull ℝ).isClosed
  refine ⟨cover,sep,?_,?_,inside,apart⟩
  · intro i hi x hx hxi outside
    obtain ⟨j,hj,ne,hxj⟩ := boundary_hits_other (fun j _ => close j) cover hx outside
    exact overlap i hi j hj ne.symm x hx hxi hxj
  · intro f hf i hi
    obtain ⟨j,hj,k,hk,ne,sub⟩ := shared f hf
    have lemma1 (l : Finset E) (hl : l ∈ S) (h : l ≠ i) : Disjoint (simplex l) (interior (simplex i)) := by
      have dis := (sep l hl i hi h).closure_left isOpen_interior
      have cvx : Convex ℝ (simplex l) := convex_convexHull ℝ _
      rwa [cvx.closure_interior_eq_closure_of_nonempty_interior (full l hl), (close l).closure_eq] at dis
    by_cases eq : j = i
    · exact (lemma1 k hk (fun h => ne (eq.trans h.symm))).mono_left (sub.trans inter_subset_right)
    · exact (lemma1 j hj eq).mono_left (sub.trans inter_subset_left)

end Crossings.SoCG.TransverseCellCount
