-- Inclusion-minimal contact representations and limits with vanishing weights.
import Crossings.SupportFamily
import Crossings.UniformFrame

noncomputable section

namespace Crossings.RegularContacts

open Set Metric Crossings.SupportFamily
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def MinimalRep (q : E) (F : Finset E) : Prop :=
  q ∈ convexHull ℝ (F : Set E) ∧ ∀ G : Finset E, G ⊂ F → q ∉ convexHull ℝ (G : Set E)

def contactSpan (T : E → Submodule ℝ E) (S : Set E) : Submodule ℝ E :=
  Submodule.span ℝ ({v | ∃ x ∈ S, ∃ y ∈ S, v = x-y} ∪ ⋃ x ∈ S, (T x : Set E))

theorem minimal_subset {q : E} {S : Set E} (hq : q ∈ convexHull ℝ S) :
    ∃ F : Finset E, ↑F ⊆ S ∧ MinimalRep q F ∧ AffineIndependent ℝ ((↑) : F → E) := by
  let F := Caratheodory.minCardFinsetOfMemConvexHull hq
  have hS := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hq
  refine ⟨F, hS, ⟨Caratheodory.mem_minCardFinsetOfMemConvexHull hq, ?_⟩,
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hq⟩
  intro G hG hqG
  have hcard := Caratheodory.minCardFinsetOfMemConvexHull_card_le_card hq
    (Finset.coe_subset.mpr hG.subset |>.trans hS) hqG
  exact (Finset.card_lt_card hG).not_ge hcard

theorem span_positive_of_minimal {ι κ : Type*} [Fintype ι]
    (q : E) (contacts : Set E) (T : E → Submodule ℝ E)
    (p : ι → E) (w : ι → ℝ) (e : ι → κ → E)
    (hreg : ∀ F : Finset E, ↑F ⊆ contacts → MinimalRep q F → contactSpan T F = ⊤)
    (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hb : ∑ i, w i • p i = q)
    (hp : ∀ i, 0 < w i → p i ∈ contacts)
    (ht : ∀ i, 0 < w i → T (p i) ≤ Submodule.span ℝ (range (e i))) :
    Submodule.span ℝ (range (fun i : {i // 0 < w i} => p i - q) ∪
      ⋃ i : {i // 0 < w i}, range (e i)) = ⊤ := by
  classical
  let P := range (fun i : {i // 0 < w i} => p i)
  let F := Finset.univ.filter fun i => 0 < w i
  have vanish (i : ι) (hi : i ∉ F) : w i = 0 :=
    le_antisymm (le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hn i)
  have hsum : ∑ i ∈ F, w i = 1 := by
    rw [← hs]
    exact Finset.sum_subset (Finset.subset_univ F) (fun i _ hi => vanish i hi)
  have hbary : ∑ i ∈ F, w i • p i = q := by
    rw [← hb]
    exact Finset.sum_subset (Finset.subset_univ F) (fun i _ hi => by rw [vanish i hi, zero_smul])
  have hq : q ∈ convexHull ℝ P := by
    rw [← hbary]
    exact (convex_convexHull ℝ P).sum_mem (fun i _ => hn i) hsum
      (fun i hi => subset_convexHull ℝ P ⟨⟨i,(Finset.mem_filter.mp hi).2⟩,rfl⟩)
  obtain ⟨A, hA, hmin, _⟩ := minimal_subset hq
  have htop := hreg A (hA.trans (by rintro _ ⟨i,rfl⟩; exact hp _ i.property)) hmin
  apply top_unique
  rw [← htop]
  apply Submodule.span_le.mpr
  let X := range (fun i : {i // 0 < w i} => p i - q) ∪ ⋃ i : {i // 0 < w i}, range (e i)
  have hch (x : E) (hx : x ∈ A) : x - q ∈ Submodule.span ℝ X := by
    obtain ⟨i, rfl⟩ := hA hx
    exact Submodule.subset_span (Or.inl (mem_range_self i))
  change _ ⊆ (Submodule.span ℝ X : Set E)
  rintro v (⟨x,hx,y,hy,rfl⟩ | hv)
  · change x - y ∈ Submodule.span ℝ X
    rw [← sub_sub_sub_cancel_right x y q]
    exact (Submodule.span ℝ X).sub_mem (hch x hx) (hch y hy)
  · obtain ⟨x, hx⟩ := mem_iUnion.mp hv
    obtain ⟨hxA,hv⟩ := mem_iUnion.mp hx
    obtain ⟨i,rfl⟩ := hA hxA
    have sub : range (e i) ⊆ X := fun v hv => Or.inr (mem_iUnion.mpr ⟨i,hv⟩)
    exact (Submodule.span_mono sub) (ht i i.property hv)

end Crossings.RegularContacts
