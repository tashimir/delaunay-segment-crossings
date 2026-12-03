-- An interior sample-hull mark avoiding every span of d sites falls in the interior of each full simplex containing it.
import Crossings.SliceWalkUpper
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

noncomputable section

namespace Crossings.SliceSimplexInterior

open Set Crossings.SliceWalkUpper

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem interior_of_avoids_facets {n d : ℕ} {V : Set E} (ω : Fin n → V) (s : Finset (Fin n))
    (q : E) (hd : Module.finrank ℝ E=d) (sz : s.card=d+1)
    (full : (interior (region ω s)).Nonempty) (hq : q∈region ω s)
    (avoids : ∀ F : Fin d ↪ Fin n, q∉convexHull ℝ (range fun i => (ω (F i):E))) :
    q ∈ interior (region ω s) := by
  classical
  let e : Fin (d+1) ≃ s := (Fintype.equivFinOfCardEq (by simpa using sz)).symm
  let f (i:Fin (d+1)) : E := ω (e i).val
  have eqn : region ω s = convexHull ℝ (range f) := by
    apply congrArg (convexHull ℝ)
    ext p
    constructor
    · intro hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨e.symm ⟨j,hj⟩,by simp [f,Crossings.SliceWalkUpper.points]⟩
    · rintro ⟨i,rfl⟩
      exact Finset.mem_image.mpr ⟨(e i).val,(e i).property,rfl⟩
  rw [eqn] at hq full ⊢
  have span := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp full
  have ind : AffineIndependent ℝ f := by
    apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ f (n:=d) (by simp)).mpr
    rw [←direction_affineSpan,span,AffineSubspace.direction_top,finrank_top,hd]
  let b : AffineBasis (Fin (d+1)) ℝ E := ⟨f,ind,span⟩
  change q ∈ interior (convexHull ℝ (range b))
  rw [b.interior_convexHull]
  have nonneg : ∀ i, 0≤b.coord i q := by
    change q ∈ {p | ∀ i, 0≤b.coord i p}
    rwa [←b.convexHull_eq_nonneg_coord]
  intro j
  by_contra! notPos
  have zero := le_antisymm notPos (nonneg j)
  let F : Fin d ↪ Fin n := (Fin.succAboveEmb j).trans (e.toEmbedding.trans (Function.Embedding.subtype _))
  have sum1 := b.sum_coord_apply_eq_one q
  rw [Fin.sum_univ_succAbove (fun i => b.coord i q) j,zero,zero_add] at sum1
  have sumq := b.linear_combination_coord_eq_self q
  rw [Fin.sum_univ_succAbove (fun i => b.coord i q • b i) j,zero,zero_smul,zero_add] at sumq
  apply avoids F
  rw [←sumq]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => nonneg (j.succAbove i)) sum1
  exact fun i _ => subset_convexHull ℝ _ (mem_range_self (f:=fun i => (ω (F i):E)) i)

end Crossings.SliceSimplexInterior
