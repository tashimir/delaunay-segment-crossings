-- The measurable coherent choice triangulates a full-dimensional sample hull.
import Crossings.SoCG.CoherentApplicationRepeated
import Crossings.SoCG.CoherentFaces
import Crossings.SoCG.CoherentSelection
import Crossings.SoCG.EXA

noncomputable section
namespace Crossings.SoCG.CoherentApplication

open Set Metric CoherentFaces

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n d : ℕ}

structure Triangulates (x : Fin n → E) (d : ℕ) (cells : Finset (Finset (Fin n))) : Prop where
  covers : ∀ q ∈ convexHull ℝ (range x), ∃ I ∈ cells, q ∈ region x (I : Set (Fin n))
  size : ∀ I ∈ cells, I.card=d+1
  independent : ∀ I ∈ cells, AffineIndependent ℝ (fun i : I => x i)
  empty : ∀ I ∈ cells, ∃ o : E, ∃ R : ℝ, 0≤R ∧ Disjoint (range x) (ball o R) ∧
    ∀ i ∈ I, x i ∈ sphere o R
  compatible : ∀ I ∈ cells, ∀ J ∈ cells, I≠J →
    region x (I:Set (Fin n)) ∩ region x (J:Set (Fin n)) = region x ((I∩J : Finset _):Set _) ∧
    IsExtreme ℝ (region x (I:Set (Fin n))) (region x ((I∩J : Finset _):Set _)) ∧
    IsExtreme ℝ (region x (J:Set (Fin n))) (region x ((I∩J : Finset _):Set _)) ∧
    Disjoint (interior (region x (I:Set (Fin n)))) (interior (region x (J:Set (Fin n))))

theorem selected_triangulates {x : Fin n → E} (hd : Module.finrank ℝ E=d)
    (full : (interior (convexHull ℝ (range x))).Nonempty) :
    Triangulates x d (CoherentSelection.indices hd x) := by
  classical
  let cells := CoherentSelection.indices hd x
  have member (I : Finset (Fin n)) : I∈cells ↔
      I.card=d+1 ∧ AffineIndependent ℝ (fun i : I => x i) ∧
      CoherentTie.Lower x (CoherentSelection.score hd x) I :=
    CoherentMeasurable.members_iff _ _ x I
  constructor
  · exact covers_hull_all x (CoherentSelection.score hd x) hd full cells fun I sz hi hl =>
      (member I).mpr ⟨sz,hi,hl⟩
  · exact fun I hi => ((member I).mp hi).1
  · exact fun I hi => ((member I).mp hi).2.1
  · intro I hi
    have card := ((member I).mp hi).1
    exact sphere_for_lower (Finset.card_pos.mp (by omega)) (CoherentSelection.stable hi).1
  · intro I hi J hj different
    have contains {A : Finset (Fin n)} (hA : A∈({I,J}:Finset _)) : A∈cells := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hA
      rcases hA with rfl|rfl <;> assumption
    exact compatible_pair_of_no_lower different
      (fun A hA => (CoherentSelection.stable (contains hA)).2)
      (fun A hA => ((member A).mp (contains hA)).2.2)

theorem selected_empty_of_no_interior {x : Fin n → E} (hd : Module.finrank ℝ E=d)
    (thin : ¬ (interior (convexHull ℝ (range x))).Nonempty) :
    CoherentSelection.indices hd x=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro I hi
  obtain ⟨size,ind,_⟩ := (CoherentMeasurable.members_iff _ _ _ _).mp hi
  apply thin
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply top_unique
  rw [← solid_of_independent hd size ind]
  exact affineSpan_mono ℝ (by rintro _ ⟨i,_,rfl⟩; exact mem_range_self i)

theorem selected_space_triangulates {x : Fin n → CircleGeometry.Space}
    (full : (interior (convexHull ℝ (range x))).Nonempty) :
    EXA.IsDelaunayTriangulation x (CoherentSelection.indices (d:=3) (by simp [CircleGeometry.Space]) x) := by
  have geom := selected_triangulates (d:=3) (by simp [CircleGeometry.Space]) full
  exact ⟨geom.covers,geom.size,geom.independent,geom.empty,fun I hi J hj diff =>
    (geom.compatible I hi J hj diff).2.2.2⟩

end Crossings.SoCG.CoherentApplication
