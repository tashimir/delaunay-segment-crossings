-- Used in window estimates for regular contacts.
import Crossings.Window

open MeasureTheory Set
open scoped BigOperators

namespace Crossings.Occupancy

private theorem capped_le_sum (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (y : ℝ) (N : ℕ) :
    min y (w N) ≤ w 0 + ∑ i ∈ Finset.range N, if w i < y then w (i+1) else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h
    · have hs : 0 ≤ ∑ i ∈ Finset.range N, if w i < y then w (i+1) else 0 :=
        Finset.sum_nonneg (fun i _ => by split <;> simp [hw])
      linarith [hw 0, min_le_right y (w (N+1))]
    · rw [min_eq_left (le_of_not_gt h)] at ih
      linarith [min_le_left y (w (N+1))]

theorem uniform_mean_from_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : Ω → ℝ) (hM : Measurable M) (hpos : ∀ x, 0 ≤ M x)
    {B c D : ℝ} (hB : 0 < B) (hc : 0 < c) (hD : 0 ≤ D) (k N : ℕ)
    (hbound : ∀ x, M x ≤ B * ((N:ℝ)+1)^k)
    (ht : ∀ i : ℕ, P.real {x | B * ((i:ℝ)+1)^k < M x} ≤ D * Real.exp (-c * (i+1))) :
    ∫ x, M x ∂P ≤ B + B * 2^k * D *
      ∑' i : ℕ, ((i:ℝ)+1)^k * Real.exp (-c * (i+1)) := by
  classical
  let w (i : ℕ) := B * ((i:ℝ)+1)^k
  let g (i : ℕ) := {x | w i < M x}.indicator (fun _ => w (i+1))
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have hset i : MeasurableSet {x | w i < M x} := measurableSet_lt measurable_const hM
  have hg i : Integrable (g i) P := (integrable_const _).indicator (hset i)
  have hint : Integrable M P := Integrable.of_bound hM.aestronglyMeasurable (w N)
    (.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hpos x)] using hbound x)
  have hpoint (x : Ω) : M x ≤ w 0 + ∑ i ∈ Finset.range N, g i x := by
    simpa [min_eq_left (hbound x), w, g, Set.indicator] using capped_le_sum w hw (M x) N
  have hi (i : ℕ) : ∫ x, g i x ∂P ≤ B * 2^k * D *
      (((i:ℝ)+1)^k * Real.exp (-c * (i+1))) := by
    rw [show (∫ x, g i x ∂P) = P.real {x | w i < M x} * w (i+1) by
      simpa [g, smul_eq_mul] using integral_indicator_const (μ := P) (w (i+1)) (hset i)]
    have hw' : w (i+1) ≤ B * (2 * ((i:ℝ)+1))^k := by
      dsimp [w]
      push_cast
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) i]
    calc
      _ ≤ (D * Real.exp (-c * (i+1))) * (B * (2 * ((i:ℝ)+1))^k) :=
        mul_le_mul (ht i) hw' (hw _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hsum : Summable (fun i : ℕ => ((i:ℝ)+1)^k * Real.exp (-c * (i+1))) := by
    simpa [Function.comp_def] using
      (Real.summable_pow_mul_exp_neg_nat_mul k hc).comp_injective Nat.succ_injective
  calc
    _ ≤ ∫ x, w 0 + ∑ i ∈ Finset.range N, g i x ∂P := integral_mono hint
      ((integrable_const _).add (integrable_finsetSum _ (fun i _ => hg i))) hpoint
    _ = B + ∑ i ∈ Finset.range N, ∫ x, g i x ∂P := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hg i)),
        integral_finsetSum _ (fun i _ => hg i)]
      simp [w]
    _ ≤ B + ∑ i ∈ Finset.range N, B * 2^k * D *
        (((i:ℝ)+1)^k * Real.exp (-c * (i+1))) :=
      add_le_add le_rfl (Finset.sum_le_sum fun i _ => hi i)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum (Finset.range N) (fun i _ => by positivity))
          (by positivity : 0 ≤ B * 2^k * D))

end Crossings.Occupancy
