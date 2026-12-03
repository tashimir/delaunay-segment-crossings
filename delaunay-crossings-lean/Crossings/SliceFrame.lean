-- Finitely many physical contacts enclose a transverse disk at each full slice.
import Crossings.SliceEnclosure
import Mathlib.Analysis.Normed.Affine.Convex

noncomputable section

namespace Crossings.SliceFrame

open Set Metric
open scoped Topology

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem finite_generators {A : Set W} {q : W} (h : convexHull ℝ A ∈ 𝓝 q) :
    ∃ F : Finset W, (F:Set W) ⊆ A ∧ ∃ r > (0:ℝ), closedBall q r ⊆ convexHull ℝ (F:Set W) := by
  classical
  obtain ⟨b,hin,hsub⟩ := exists_mem_interior_convexHull_affineBasis h
  have each (i : Fin (Module.finrank ℝ W+1)) : b i ∈ convexHull ℝ A :=
    hsub (subset_convexHull ℝ _ (mem_range_self i))
  simp_rw [convexHull_eq_union_convexHull_finite_subsets (R:=ℝ) A,mem_iUnion] at each
  choose U inside mem using each
  let F := Finset.univ.biUnion U
  have inc (i) : ↑(U i) ⊆ (F:Set W) := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
  have hb : range b ⊆ convexHull ℝ (F:Set W) := by
    rintro _ ⟨i,rfl⟩
    exact convexHull_mono (inc i) (mem i)
  have nh := Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hin)
    (convexHull_min hb (convex_convexHull ℝ _))
  refine ⟨F,?_,Metric.nhds_basis_closedBall.mem_iff.mp nh⟩
  rintro p hp
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
  exact inside i hi

theorem physical_frame (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] W) (sectionMap : W →L[ℝ] E)
    (flat : ∀ w, x (sectionMap w)=0) (rightInv : ∀ w, y (sectionMap w)=w)
    {V : Set E} {q : E} (inside : q ∈ interior (convexHull ℝ V))
    (fills : ∀ p ∈ convexHull ℝ V, x p=x q → p ∈ convexHull ℝ {a ∈ V | x a=x q}) :
    ∃ F : Finset W, (∀ w ∈ F, ∃ p ∈ V, x p=x q ∧ y p-y q=w) ∧
      ∃ r > (0:ℝ), closedBall 0 r ⊆ convexHull ℝ (F:Set W) := by
  let f : E →ᵃ[ℝ] W := y.toAffineMap - AffineMap.const ℝ E (y q)
  let A := {a ∈ V | x a=x q}
  have cont : ContinuousAt (fun w : W => q+sectionMap w) 0 := continuousAt_const.add sectionMap.continuous.continuousAt
  have nh : convexHull ℝ (f '' A) ∈ 𝓝 0 := by
    rw [← f.image_convexHull]
    have hullnh : (fun w : W => q+sectionMap w) ⁻¹' convexHull ℝ V ∈ 𝓝 0 :=
      cont.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp inside)
    apply Filter.mem_of_superset hullnh
    intro w hw
    refine ⟨q+sectionMap w, fills _ hw (by simp [flat]), ?_⟩
    change y (q+sectionMap w) - y q=w
    rw [map_add,rightInv]; abel
  obtain ⟨F,sub,r,hr,disk⟩ := finite_generators nh
  refine ⟨F,?_,r,hr,disk⟩
  intro w hw
  obtain ⟨p,hp,eq⟩ := sub hw
  exact ⟨p,hp.1,hp.2,eq⟩

end Crossings.SliceFrame
