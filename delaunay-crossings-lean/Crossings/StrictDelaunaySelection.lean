-- The forced index sets give the same simplex counts as the physical Delaunay selections.
import Crossings.StrictDelaunayCell
import Crossings.RegularTheorem
import Crossings.CurveSimultaneousPhysical

noncomputable section
namespace Crossings.StrictDelaunaySelection

open Set Function Metric MeasureTheory MeasurableSimplices RegularTheorem SegmentCount WindowWalk StrictDelaunayCell

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {V : Set E} {n d : ℕ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem vertices_coe (I : Finset (Fin n)) (x : Fin n → E) :
    (sampledVertices I x : Set E) = x '' (I:Set (Fin n)) := by
  classical
  exact Finset.coe_image

theorem cover_of_selection (rule : Selection V d) (x : Fin n → E) (sub : x∈samplesIn V n)
    (inj : Injective x)
    (cover : ∀ y∈convexHull ℝ (range x), ∃ s∈rule.cells n x, y∈simplex s) :
    Cover x d (rule.index n x) := by
  classical
  have select {I} (hi : I∈rule.index n x) := (rule.encodes n x sub _).mpr ⟨I,hi,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨s,hs,hit⟩ := cover y hy
    obtain ⟨I,hI,rfl⟩ := (rule.encodes n x sub _).mp hs
    exact ⟨I,hI,by simpa only [simplex,vertices_coe] using hit⟩
  · intro I hI
    have card := rule.size n x sub _ (select hI)
    simpa only [sampledVertices,Finset.card_image_of_injective _ inj] using card
  · intro I hI
    obtain ⟨c,r,hr,empty,points⟩ := rule.emptySpheres n x sub _ (select hI)
    refine ⟨c,r,hr,empty,fun i hi => (points ?_).2⟩
    rw [vertices_coe]
    exact ⟨i,hi,rfl⟩

theorem visited_card (rule : Selection V d) (x : Fin n → E) (sub : x∈samplesIn V n) (p : E×E) :
    (visited x (rule.index n x) p).card =
      (hits (rule.cells n x) (fun s => interior (simplex s)) (segment ℝ p.1 p.2)).card := by
  classical
  let J := visited x (rule.index n x) p
  let f := fun I => sampledVertices I x
  have eq : hits (rule.cells n x) (fun s => interior (simplex s)) (segment ℝ p.1 p.2) = J.image f := by
    ext s
    constructor
    · intro hs
      obtain ⟨inFamily,hit⟩ := Finset.mem_filter.mp hs
      obtain ⟨I,hI,rfl⟩ := (rule.encodes n x sub _).mp inFamily
      apply Finset.mem_image.mpr
      refine ⟨I,Finset.mem_filter.mpr ⟨hI,?_⟩,rfl⟩
      simpa only [simplex,vertices_coe] using hit
    · intro hs
      obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨selected,pierced⟩ := Finset.mem_filter.mp hI
      refine Finset.mem_filter.mpr ⟨(rule.encodes n x sub _).mpr ⟨I,selected,rfl⟩,?_⟩
      simpa only [f,simplex,vertices_coe] using pierced
  rw [eq,Finset.card_image_of_injOn]
  exact (rule.distinct n x sub).mono (fun _ h => (Finset.mem_filter.mp h).1)

theorem common_le_physical (rule : Selection V d) (x : Fin n → E) (sub : x∈samplesIn V n)
    (inj : Injective x)
    (cover : ∀ y∈convexHull ℝ (range x), ∃ s∈rule.cells n x, y∈simplex s)
    {segments : Set (E×E)} {p : E×E} (hp : p∈segments) :
    (commonCells x d segments).card ≤
      (hits (rule.cells n x) (fun s => interior (simplex s)) (segment ℝ p.1 p.2)).card :=
  (common_le_visited (cover_of_selection rule x sub inj cover) hp).trans_eq (visited_card rule x sub p)

theorem guarded_subset {x : Fin n → CircleGeometry.Space} {u v : CircleGeometry.Space}
    {ρ : ℝ} (hr : 0<ρ) :
    CurveSimultaneousPhysical.commonCells x u v ρ ⊆ commonCells x 3 (ball u ρ ×ˢ ball v ρ) := by
  classical
  intro I hi
  obtain ⟨⟨e,rangeEq,_⟩,⟨c,r,rpos,touches,away⟩,hitsAll⟩ := (Finset.mem_filter.mp hi).2
  have sub : I⊆Finset.univ.image e := by
    intro k hk
    obtain ⟨i,eq⟩ := rangeEq.symm ▸ (show k∈(I:Set (Fin n)) from hk)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩
  have size : I.card≤3+1 := by
    simpa using (Finset.card_le_card sub).trans (Finset.card_image_le : (Finset.univ.image e).card ≤ Finset.univ.card)
  obtain ⟨z,_,inHull⟩ := hitsAll u (mem_ball_self hr) v (mem_ball_self hr)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,fun faces K => forced K I size ⟨z,inHull⟩ rpos.le touches ?_,?_⟩
  · intro i inside
    by_contra no
    exact (not_lt.mpr (mem_closedBall.mp inside)) (away i no)
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨q,qSeg,qHull⟩ := hitsAll a ha b hb
    exact ⟨q,qHull,openSegment_subset_segment _ _ _ qSeg⟩

theorem guarded_le_physical {Γ : Set CircleGeometry.Space} (rule : Selection Γ 3)
    (x : Fin n → CircleGeometry.Space) (sample : x∈samplesIn Γ n) (inj : Injective x)
    (cover : ∀ y∈convexHull ℝ (range x), ∃ s∈rule.cells n x, y∈simplex s)
    {u v a b : CircleGeometry.Space} {ρ : ℝ} (hr : 0<ρ) (ha : a∈ball u ρ) (hb : b∈ball v ρ) :
    (CurveSimultaneousPhysical.commonCells x u v ρ).card ≤
      (hits (rule.cells n x) (fun s => interior (simplex s)) (segment ℝ a b)).card :=
  (Finset.card_le_card (guarded_subset hr)).trans
    (common_le_physical rule x sample inj cover (p:=(a,b)) (Set.mk_mem_prod ha hb))

end Crossings.StrictDelaunaySelection
