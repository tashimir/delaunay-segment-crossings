-- A covered sample site is a vertex of each incident Delaunay simplex.
import Crossings.RegularTheorem
import Crossings.SoCG.CoherentApplication
import Mathlib.Analysis.Convex.StrictConvexSpace

noncomputable section
namespace Crossings.SoCG.CoherentVertices
open Set Metric WindowWalk
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem site_in_cell {S T : Set E} {p c : E} {r : ℝ}
    (empty : Disjoint S (ball c r)) (vertices : T ⊆ sphere c r)
    (site : p ∈ S) (hit : p ∈ convexHull ℝ T) : p∈T := by
  have hull : convexHull ℝ T ⊆ closedBall c r :=
    convexHull_min (vertices.trans sphere_subset_closedBall) (convex_closedBall c r)
  have hp : p ∈ sphere c r := (hull hit).antisymm (le_of_not_gt fun lt =>
    Set.disjoint_left.mp empty site (show p ∈ ball c r from lt))
  by_cases pos : r=0
  · rw [pos] at hp vertices
    obtain ⟨y,hy⟩ := convexHull_nonempty_iff.mp ⟨p,hit⟩
    have ep : p=c := by simpa using hp
    have ey : y=c := by simpa using vertices hy
    exact (ey.trans ep.symm) ▸ hy
  · have outside : p ∉ interior (closedBall c r) := by
      rw [interior_closedBall _ pos]
      exact Set.disjoint_left.mp empty site
    have extrem : p ∈ (closedBall c r).extremePoints ℝ := by
      refine ⟨hull hit,?_⟩
      rintro u hu v hv ⟨a,b,ha,hb,hs,comb⟩
      have same : u=v := by
        by_contra different
        exact outside (comb ▸ strictConvex_closedBall ℝ c r hu hv different ha hb hs)
      rwa [←same,←add_smul,hs,one_smul] at comb
    exact extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hull ⟨hit,extrem⟩)

variable [MeasurableSpace E]

theorem selected_site_is_vertex {V : Set E} {d n : ℕ} (rule : RegularTheorem.Selection V d)
    {ω : Fin n → E} (supp : ω ∈ samplesIn V n) {T : Finset E} (sel : T∈rule.cells n ω)
    (j : Fin n) (hit : ω j ∈ simplex T) : ω j∈T := by
  obtain ⟨c,r,hr,empty,sub⟩ := rule.emptySpheres n ω supp T sel
  exact site_in_cell empty (fun _ hz => (sub hz).2) (mem_range_self j) hit

theorem all_sites_are_vertices {V : Set E} {d n : ℕ} (rule : RegularTheorem.Selection V d)
    {ω : Fin n → E} (supp : ω ∈ samplesIn V n)
    (cover : ∀ q ∈ convexHull ℝ (range ω), ∃ T∈rule.cells n ω,q∈simplex T)
    (j : Fin n) : ∃ T∈rule.cells n ω,ω j∈T := by
  obtain ⟨T,sel,hit⟩ := cover (ω j) (subset_convexHull ℝ _ (mem_range_self j))
  exact ⟨T,sel,selected_site_is_vertex rule supp sel j hit⟩
variable [FiniteDimensional ℝ E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in

theorem canonical_all_vertices {n d : ℕ} (ω : Fin n → E) (hd : Module.finrank ℝ E=d)
    (full : (interior (convexHull ℝ (range ω))).Nonempty) (j : Fin n) :
    ∃ I∈CoherentSelection.indices hd ω, ω j ∈ ω '' (I : Set (Fin n)) := by
  have tri := CoherentApplication.selected_triangulates hd full
  obtain ⟨I,mem,hit⟩ := tri.covers _ (subset_convexHull ℝ _ (mem_range_self j))
  obtain ⟨c,r,hr,empty,verts⟩ := tri.empty I mem
  exact ⟨I,mem,site_in_cell empty (fun _ ⟨i,hi,eq⟩ => eq ▸ verts i hi)
    (mem_range_self j) hit⟩
end Crossings.SoCG.CoherentVertices
