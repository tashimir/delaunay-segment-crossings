-- Used in crossing counts along ellipsoid axes.
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory
open scoped BigOperators

namespace Crossings.SegmentCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem segment_ball_cover (a b : E) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (q : Fin k → E), (k : ℝ) ≤ 1 + dist a b / r ∧
      (∀ i, q i ∈ segment ℝ a b) ∧
      ∀ x ∈ segment ℝ a b, ∃ i, x ∈ ball (q i) r := by
  by_cases hab : a = b
  · subst b
    refine ⟨1, fun _ => a, by simp, fun _ => left_mem_segment ℝ a a, ?_⟩
    simpa [segment_same] using (show ∀ x ∈ ({a} : Set E), ∃ _ : Fin 1, dist x a < r by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      exact ⟨0, by simpa [hx] using hr⟩)
  let L := dist a b / r
  have hL : 0 < L := div_pos (dist_pos.mpr hab) hr
  let k := ⌊L⌋₊ + 1
  let q : Fin k → E := fun i => AffineMap.lineMap a b ((i.val : ℝ) / L)
  have hfloor := Nat.floor_le hL.le
  refine ⟨k, q, ?_, ?_, ?_⟩
  · dsimp [k]
    push_cast
    linarith
  · intro i
    apply lineMap_mem_segment
    refine ⟨div_nonneg (Nat.cast_nonneg _) hL.le, (div_le_one hL).2 ?_⟩
    exact le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)) hfloor
  · intro x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    have hindex : ⌊t*L⌋₊ < k :=
      Nat.lt_succ_of_le (Nat.floor_mono (by nlinarith : t*L ≤ L))
    let i : Fin k := ⟨⌊t*L⌋₊, hindex⟩
    have hlo := Nat.floor_le (mul_nonneg ht0 hL.le)
    have hhi := Nat.lt_floor_add_one (t*L)
    have hdiff : 0 ≤ t - (i.val : ℝ)/L :=
      sub_nonneg.mpr ((div_le_iff₀ hL).mpr hlo)
    have hdist : dist a b = L*r := by dsimp [L]; field_simp
    refine ⟨i, ?_⟩
    change dist (AffineMap.lineMap a b t) (AffineMap.lineMap a b ((i.val : ℝ)/L)) < r
    rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonneg hdiff, hdist, ← mul_assoc]
    apply (mul_lt_iff_lt_one_left hr).2
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    dsimp [i]
    linarith

noncomputable def hits {ι : Type*} (cells : Finset ι) (region : ι → Set E) (query : Set E) :
    Finset ι := by
  classical
  exact cells.filter (fun c => (region c ∩ query).Nonempty)

omit [NormedSpace ℝ E] in
theorem count_le_sum_of_cover {ι : Type*} (cells : Finset ι) (region : ι → Set E)
    {s : Set E} {k : ℕ} {B : Fin k → Set E} (cover : ∀ x ∈ s, ∃ i, x ∈ B i) :
    (hits cells (fun c => interior (region c)) s).card ≤
      ∑ i, (hits cells region (B i)).card := by
  classical
  apply le_trans (Finset.card_le_card (t := Finset.univ.biUnion (fun i => hits cells region (B i))) ?_)
    Finset.card_biUnion_le
  intro c hc
  obtain ⟨hc, x, hx, hs⟩ := Finset.mem_filter.mp hc
  obtain ⟨i, hi⟩ := cover x hs
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨hc, x, interior_subset hx, hi⟩⟩

variable {Ω ι : Type*} [MeasurableSpace Ω]

theorem integral_segmentCount_le (μ : Measure Ω) (cells : Ω → Finset ι)
    (region : Ω → ι → Set E) {Q : Set E} {a b : E} (hs : segment ℝ a b ⊆ Q)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable (fun ω =>
      ((hits (cells ω) (fun c => interior (region ω c)) (segment ℝ a b)).card : ℝ)) μ)
    (localInt : ∀ y ∈ Q, Integrable (fun ω => ((hits (cells ω) (region ω) (ball y r)).card : ℝ)) μ)
    (localBound : ∀ y ∈ Q, (∫ ω, ((hits (cells ω) (region ω) (ball y r)).card : ℝ) ∂μ) ≤ C) :
    (∫ ω, ((hits (cells ω) (fun c => interior (region ω c)) (segment ℝ a b)).card : ℝ) ∂μ)
      ≤ (1 + dist a b / r)*C := by
  classical
  obtain ⟨k, q, hk, hq, hcover⟩ := segment_ball_cover a b hr
  let f := fun (i : Fin k) (ω : Ω) => ((hits (cells ω) (region ω) (ball (q i) r)).card : ℝ)
  have hint (i : Fin k) : Integrable (f i) μ := localInt _ (hs (hq i))
  have hsum := integrable_finsetSum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hint i)
  have hle (ω : Ω) : ((hits (cells ω) (fun c => interior (region ω c)) (segment ℝ a b)).card : ℝ)
      ≤ ∑ i, f i ω := by
    dsimp [f]
    exact_mod_cast count_le_sum_of_cover (cells ω) (region ω) hcover
  have hseg := hsum.mono' hmeas (Filter.Eventually.of_forall (fun ω => by
    simpa using hle ω))
  calc
    _ ≤ ∫ ω, (∑ i, f i ω) ∂μ := integral_mono hseg hsum hle
    _ = ∑ i, ∫ ω, f i ω ∂μ := integral_finsetSum _ (fun i _ => hint i)
    _ ≤ ∑ _ : Fin k, C := Finset.sum_le_sum (fun i _ => localBound _ (hs (hq i)))
    _ = (k : ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hk hC

end Crossings.SegmentCount
