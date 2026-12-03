-- Sample-indexed Delaunay tetrahedra pierced by all queries between two balls.
import Crossings.CurveSimultaneousQuartets
import Crossings.CurveSimultaneousContactBalls
import Crossings.CurveQuartetSphere

noncomputable section
namespace Crossings.CurveSimultaneousPhysical

open Set Metric Crossings.CircleGeometry Crossings.CurveQuartetGuards
open Crossings.CurveSimultaneousQuartets Crossings.CurveSimultaneousContactBalls

variable {X : Type*} {n j : ℕ}

def commonCells (y : Fin n → Space) (u v : Space) (ρ : ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun I =>
    (∃ e : Fin 4 → Fin n, range e = (I : Set (Fin n)) ∧ AffineIndependent ℝ (y ∘ e)) ∧
    (∃ c : Space, ∃ r > (0:ℝ), (∀ k ∈ I, y k ∈ Metric.sphere c r) ∧
      ∀ k ∉ I, r < dist (y k) c) ∧
    ∀ a ∈ ball u ρ, ∀ b ∈ ball v ρ,
      (openSegment ℝ a b ∩ interior (convexHull ℝ (y '' (I : Set (Fin n))))).Nonempty

theorem exposed {y : Fin n → Space} {u v : Space} {ρ : ℝ} {I : Finset (Fin n)}
    (mem : I ∈ commonCells y u v ρ) :
    ∃ c : Space, ∃ r > (0:ℝ), Disjoint (range y) (ball c r) ∧
      ∀ p, p ∈ convexHull ℝ (y '' (I : Set (Fin n))) ↔
        (p,(Crossings.SphereSupport.powerPlane c (r^2)).eval p) ∈
          Crossings.SupportSlopes.liftedHull (range y) Crossings.SphereSupport.height := by
  classical
  obtain ⟨_,⟨c,r,hr,touch,away⟩,_⟩ := (Finset.mem_filter.mp mem).2
  have inc : y '' (I : Set (Fin n)) ⊆ range y := image_subset_range _ _
  have hit : y '' (I : Set (Fin n)) ⊆ Metric.sphere c r := by
    rintro p ⟨k,hk,rfl⟩
    exact touch k hk
  have localized : range y ∩ closedBall c r ⊆ y '' (I : Set (Fin n)) := by
    rintro p ⟨⟨k,rfl⟩,hp⟩
    have hk : k ∈ I := by
      by_contra no
      exact (not_lt.mpr (mem_closedBall.mp hp)) (away k no)
    exact ⟨k,hk,rfl⟩
  obtain ⟨_,dis,face⟩ := Crossings.CurveQuartetSphere.isolated_quartet_cell hr.le
    (Set.Subset.rfl (s:=range y)) inc hit localized inter_subset_right
  exact ⟨c,r,hr,dis,face⟩

theorem localized_sample {x : Fin n → X} {y : Fin n → Space} {P R G W : Set X} {p : Pair n}
    (rear : x ∈ assigned P R G p) (phase : Fin n → ℝ)
    (ties : (x ⁻¹' W).InjOn phase) {v w : Fin n} (hv : x v∈W) (hw : x w∈W)
    (next : ∀ k, x k∈W → phase v<phase k → phase k<phase w → False)
    {c : Space} {r : ℝ}
    (loc : ∀ k, y k ∈ closedBall c r → x k∈G ∨ (x k∈W ∧ phase v≤phase k ∧ phase k≤phase w)) :
    ∀ k ∉ quartet p.val.1 p.val.2 v w, r < dist (y k) c := by
  classical
  intro k hk
  by_contra! hdist
  rcases loc k (mem_closedBall.mpr hdist) with hG | ⟨hW,hl,hr⟩
  · have hs := rear k (mem_univ k)
    have n₁ : k≠p.val.1 := fun e => hk (by simp [quartet,e])
    have n₂ : k≠p.val.2 := fun e => hk (by simp [quartet,e])
    exact (show x k∉G by simpa [coordinate,n₁,n₂] using hs) hG
  · have nv : k≠v := fun e => hk (by simp [quartet,e])
    have nw : k≠w := fun e => hk (by simp [quartet,e])
    exact next k hW (lt_of_le_of_ne hl (fun eq => nv (ties hv hW eq).symm))
      (lt_of_le_of_ne hr (fun eq => nw (ties hW hw eq)))

theorem realizes {Γ : Set Space} (A B F : ℝ → Space) (crossed : PhaseBalls Γ A B F) :
    ∃ u v : Space, ∃ ρ > (0:ℝ), ∃ η > (0:ℝ), closure (ball u ρ) ⊆ interior (convexHull ℝ Γ) ∧
      closure (ball v ρ) ⊆ interior (convexHull ℝ Γ) ∧ Disjoint (closure (ball u ρ)) (closure (ball v ρ)) ∧
      ∀ {n j : ℕ}
    (x : Fin n → X) (position : X → Space) (phase : Fin n → ℝ)
    (P R G W : Fin j → Set X)
    (_ties : ∀ i, (x ⁻¹' W i).InjOn phase)
    (_patch : ∀ i, (∀ k, x k∈P i → position (x k)=A (phase k)) ∧
      (∀ k, x k∈R i → position (x k)=B (phase k)) ∧
      ∀ k, x k∈W i → position (x k)=F (phase k))
    (_physical : ∀ i (p : Pair n), x∈assigned (P i) (R i) (G i) p → ∀ v w,
      x v∈W i → x w∈W i → phase v<phase w →
      let e : Fin 4 → Fin n := ![p.val.1,p.val.2,v,w]
      let y := position ∘ x
      AffineIndependent ℝ (y ∘ e) ∧ ∃ c : Space, ∃ r > (0:ℝ),
        (∀ k ∈ quartet p.val.1 p.val.2 v w, y k ∈ Metric.sphere c r) ∧
        (∀ k, y k ∈ closedBall c r → x k∈G i ∨
          (x k∈W i ∧ phase v≤phase k ∧ phase k≤phase w))),
      (∀ i k, x k∈P i ∪ R i ∪ W i → phase k ∈ ball (0:ℝ) η) →
        Realizes x P R G W phase (commonCells (position ∘ x) u v ρ) := by
  classical
  obtain ⟨u,v,ρ,hρ,η,hη,hU,hV,duv,cross⟩ := crossed
  refine ⟨u,v,ρ,hρ,η,hη,hU,hV,duv,?_⟩
  intro n j x position phase P R G W ties patch physical small i p rear f g hf hg hfg next
  let e : Fin 4 → Fin n := ![p.val.1,p.val.2,f,g]
  let I := quartet p.val.1 p.val.2 f g
  let y := position ∘ x
  have hE : range e = (I:Set (Fin n)) := by
    ext t
    constructor
    · rintro ⟨k,rfl⟩; fin_cases k <;> simp [e,I,quartet]
    · intro ht
      simp only [I,quartet,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  have hd := (Finset.mem_offDiag.mp p.property).2.2
  have hP : x p.val.1∈P i := by simpa [coordinate] using rear _ (mem_univ p.val.1)
  have hR : x p.val.2∈R i := by simpa [coordinate,hd.symm] using rear _ (mem_univ p.val.2)
  obtain ⟨ind,c,r,hr,onS,loc⟩ := physical i p rear f g hf hg hfg
  let t : Fin 4 → Space := ![A (phase p.val.1),B (phase p.val.2),F (phase f),F (phase g)]
  have ref : y ∘ e = t := by
    funext k
    fin_cases k
    · exact (patch i).1 _ hP
    · exact (patch i).2.1 _ hR
    · exact (patch i).2.2 _ hf
    · exact (patch i).2.2 _ hg
  have footprint : y '' (I:Set (Fin n)) = range t := by rw [←hE,←range_comp,ref]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,⟨e,hE,ind⟩,⟨c,r,hr,onS,localized_sample rear phase (ties i) hf hg next loc⟩,?_⟩
  change ∀ a ∈ ball u ρ, ∀ b ∈ ball v ρ, (openSegment ℝ a b ∩ interior (convexHull ℝ (y '' (I:Set (Fin n))))).Nonempty
  rw [footprint]
  exact cross _ (small _ _ (Or.inl (Or.inl hP))) _ (small _ _ (Or.inl (Or.inr hR)))
    _ (small _ _ (Or.inr hf)) _ (small _ _ (Or.inr hg)) (show AffineIndependent ℝ t by rw [←ref]; exact ind)

end Crossings.CurveSimultaneousPhysical
