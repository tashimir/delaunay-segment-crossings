-- Used in window estimates for regular contacts.
import Crossings.WindowMoments
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set
open scoped BigOperators

namespace Crossings.Occupancy

def WindowPatches {X : Type*} [MeasurableSpace X] (μ : Measure X) {n : ℕ}
    (cells : (Fin n → X) → Finset (Finset (Fin n))) (a A v₀ : ℝ) (J : ℕ) : Prop :=
  ∀ v : ℝ, 1 / (n:ℝ) ≤ v → v ≤ v₀ →
    ∃ j ≤ J, ∃ (P : Fin j → Set X) (R : Set X),
      (∀ i, MeasurableSet (P i) ∧ a*v ≤ μ.real (P i)) ∧
      MeasurableSet R ∧ μ.real R ≤ A*v ∧
      ∀ x, (∀ i, x ∉ missed n (P i)) → ∀ c ∈ cells x, c ⊆ collectorIndices R x

theorem window_tail_inputs (d J : ℕ) {a A v₀ : ℝ}
    (_ha : 0 < a) (_hA : 0 < A) (hv : 0 < v₀) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (n : ℕ), 0 < n → ∀ (cells : (Fin n → X) → Finset (Finset (Fin n))),
      (∀ x, ∀ c ∈ cells x, c.card = d+1) →
      WindowPatches μ cells a A v₀ J →
      (∀ x, ((cells x).card : ℝ) ≤ B * ((n:ℝ)+1)^(d+1)) ∧
      ∀ u : ℝ, 1 ≤ u → (sampleLaw μ n).real {x | B * u^(d+1) < ((cells x).card : ℝ)} ≤
        J * Real.exp (-(a*u)) + Real.exp (-u) := by
  let k := d+1
  let L := (Real.exp 1 - 1)*A+1
  let B := max 1 (max (L^k) ((1/v₀)^k))
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB1, ?_⟩
  intro X mX μ prob n hn cells hsize hpatch
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hcard x : ((cells x).card : ℝ) ≤ (n:ℝ)^k := by
    have hh := simplex_count_le (cells x) Finset.univ
      (fun t ht => ⟨Finset.subset_univ t, hsize x t ht⟩)
    simpa [k] using (show ((cells x).card : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ)^(d+1) by
      exact_mod_cast hh)
  constructor
  · intro x
    exact (hcard x).trans (by
      calc
        _ ≤ ((n:ℝ)+1)^k := by gcongr; linarith
        _ ≤ B * ((n:ℝ)+1)^k := le_mul_of_one_le_left (by positivity) hB1)
  · intro u hu1
    have hu : 0 ≤ u := zero_le_one.trans hu1
    by_cases h : u ≤ n*v₀
    · obtain ⟨j, hj, P, R, hP, hR, hmass, hloc⟩ := hpatch (u/n)
        (div_le_div_of_nonneg_right hu1 hn'.le) ((div_le_iff₀ hn').mpr (by linarith))
      have hpu (i : Fin j) : a*u ≤ n*μ.real (P i) := by
        have h₀ := (hP i).2
        field_simp [ne_of_gt hn'] at h₀
        nlinarith
      have hru : n*μ.real R ≤ A*u := by
        field_simp [ne_of_gt hn'] at hmass
        nlinarith
      have ht := window_tail_at_scale μ cells P R (fun i => (hP i).1) hR hpu hru
        (fun x hx t ht => ⟨hloc x hx t ht, hsize x t ht⟩)
      have hLB : L^k ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
      have hsub : {x | B*u^k < ((cells x).card : ℝ)} ⊆
          {x | (L*u)^k < ((cells x).card : ℝ)} := by
        intro x hx
        change (L*u)^k < _
        rw [mul_pow]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hLB (pow_nonneg hu _)) hx
      calc
        _ ≤ _ := (measureReal_mono hsub).trans ht
        _ ≤ _ := by gcongr
    · have hu' : (n:ℝ) ≤ (1/v₀)*u := by
        have := (le_div_iff₀ hv).mpr (le_of_not_ge h)
        linarith [show u/v₀ = (1/v₀)*u by ring]
      have hBB : (1/v₀)^k ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
      have hlarge : (n:ℝ)^k ≤ B*u^k := by
        calc
          _ ≤ ((1/v₀)*u)^k := pow_le_pow_left₀ hn'.le hu' k
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hBB (pow_nonneg hu k)
      have hempty : {x | B*u^k < ((cells x).card : ℝ)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x => not_lt_of_ge ((hcard x).trans hlarge)
      change (sampleLaw μ n).real {x | B*u^k < _} ≤ J * Real.exp (-(a*u)) + Real.exp (-u)
      rw [hempty, measureReal_empty]
      positivity

theorem window_count_uniform_moment (d J : ℕ) {a A v₀ p : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hv : 0 < v₀) (hp : 0 ≤ p) :
    ∃ C : ℝ, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (n : ℕ), 0 < n → ∀ (cells : (Fin n → X) → Finset (Finset (Fin n))),
      (∀ x, ∀ c ∈ cells x, c.card = d+1) →
      Measurable (fun x => ((cells x).card : ℝ)) →
      WindowPatches μ cells a A v₀ J →
      Integrable (fun x => ((cells x).card : ℝ)^p) (sampleLaw μ n) ∧
      (∫ x, ((cells x).card : ℝ)^p ∂sampleLaw μ n) ≤ C := by
  obtain ⟨B, hB, h⟩ := window_tail_inputs d J ha hA hv
  let c := min a 1
  let D := (J:ℝ)+1
  have hc : 0 < c := lt_min ha zero_lt_one
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨momentBound B c D (d+1) p, ?_⟩
  intro X mX μ prob n hn cells hsize hM hpatch
  obtain ⟨hbound, ht⟩ := h μ n hn cells hsize hpatch
  apply uniform_real_moment_from_tail (sampleLaw μ n) _ hM
    (fun x => Nat.cast_nonneg _) hB hc hD hp (d+1) n hbound
  intro i
  let u := (i:ℝ)+1
  have hu1 : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hu := zero_le_one.trans hu1
  have h₁ : Real.exp (-(a*u)) ≤ Real.exp (-c*u) := Real.exp_le_exp.mpr
    (by have := mul_le_mul_of_nonneg_right (min_le_left a 1) hu; dsimp [c]; linarith)
  have h₂ : Real.exp (-u) ≤ Real.exp (-c*u) := Real.exp_le_exp.mpr
    (by have := mul_le_mul_of_nonneg_right (min_le_right a 1) hu; dsimp [c]; linarith)
  calc
    _ ≤ _ := ht u hu1
    _ ≤ (J:ℝ)*Real.exp (-c*u) + Real.exp (-c*u) := by gcongr
    _ = _ := by dsimp [D,u]; ring

theorem window_count_uniform (d J : ℕ) {a A v₀ : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hv : 0 < v₀) :
    ∃ C : ℝ, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (n : ℕ), 0 < n → ∀ (cells : (Fin n → X) → Finset (Finset (Fin n))),
      (∀ x, ∀ c ∈ cells x, c.card = d+1) →
      Measurable (fun x => ((cells x).card : ℝ)) →
      WindowPatches μ cells a A v₀ J →
      (∫ x, ((cells x).card : ℝ) ∂sampleLaw μ n) ≤ C := by
  obtain ⟨C, h⟩ := window_count_uniform_moment d J ha hA hv (p := 1) zero_le_one
  refine ⟨C, ?_⟩
  intro X mX μ prob n hn cells hsize hM hpatch
  simpa only [Real.rpow_one] using (h μ n hn cells hsize hM hpatch).2

theorem window_count_uniform_Lp (d J : ℕ) {a A v₀ p : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hv : 0 < v₀) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (n : ℕ), 0 < n → ∀ (cells : (Fin n → X) → Finset (Finset (Fin n))),
      (∀ x, ∀ c ∈ cells x, c.card = d+1) →
      Measurable (fun x => ((cells x).card : ℝ)) →
      WindowPatches μ cells a A v₀ J →
      (∫ x, ((cells x).card : ℝ)^p ∂sampleLaw μ n) ^ (1/p) ≤ C := by
  have hp₀ := zero_le_one.trans hp
  obtain ⟨C, h⟩ := window_count_uniform_moment d J ha hA hv hp₀
  refine ⟨C^(1/p), ?_⟩
  intro X mX μ prob n hn cells hsize hM hpatch
  apply Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (h μ n hn cells hsize hM hpatch).2 (div_nonneg zero_le_one hp₀)

end Crossings.Occupancy
