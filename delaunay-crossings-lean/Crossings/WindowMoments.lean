-- Uniform real moments of nonnegative crossing counts with a polynomial-threshold, exponentially decaying tail.
import Crossings.WindowMean
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Crossings.Occupancy
open MeasureTheory Set

noncomputable def momentBound (B c D : ℝ) (k : ℕ) (p : ℝ) : ℝ :=
  let q := ⌈p⌉₊
  B^q + B^q * 2^(k*q) * D *
    ∑' i : ℕ, ((i:ℝ)+1)^(k*q) * Real.exp (-c * (i+1))

theorem uniform_real_moment_from_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Ω → ℝ)
    (hM : Measurable M) (hpos : ∀ x, 0 ≤ M x)
    {B c D p : ℝ} (hB : 1 ≤ B) (hc : 0 < c) (hD : 0 ≤ D) (hp : 0 ≤ p) (k N : ℕ)
    (hbound : ∀ x, M x ≤ B * ((N:ℝ)+1)^k)
    (ht : ∀ i : ℕ, P.real {x | B * ((i:ℝ)+1)^k < M x} ≤ D * Real.exp (-c * (i+1))) :
    Integrable (fun x => M x ^ p) P ∧
      (∫ x, M x ^ p ∂P) ≤ momentBound B c D k p := by
  let q := ⌈p⌉₊
  let t (i : ℕ) := B * ((i:ℝ)+1)^k
  have ht₁ (i : ℕ) : 1 ≤ t i :=
    one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]))
  have lift (i) (x) (hm : M x ≤ t i) :
      M x ^ p ≤ B^q * ((i:ℝ) + 1)^(k*q) := by
    calc
      _ ≤ (t i)^p := Real.rpow_le_rpow (hpos x) hm hp
      _ ≤ (t i)^(q:ℝ) := Real.rpow_le_rpow_of_exponent_le (ht₁ i) (Nat.le_ceil p)
      _ = _ := by rw [Real.rpow_natCast]; simp only [t, mul_pow, pow_mul]
  have hmeas : Measurable fun x => M x ^ p :=
    (Real.continuous_rpow_const hp).measurable.comp hM
  have hnn (x) : 0 ≤ M x ^ p := Real.rpow_nonneg (hpos x) p
  have hfinite x := lift N x (hbound x)
  refine ⟨Integrable.of_bound hmeas.aestronglyMeasurable
    (B^q * ((N:ℝ)+1)^(k*q)) (.of_forall ?_), ?_⟩
  · intro x
    simpa [Real.norm_eq_abs, abs_of_nonneg (hnn x)] using hfinite x
  · apply uniform_mean_from_tail P _ hmeas hnn
      (pow_pos (lt_of_lt_of_le zero_lt_one hB) q) hc hD (k*q) N hfinite
    intro i
    refine (measureReal_mono (μ := P) (s₂ := {x | t i < M x}) ?_).trans (ht i)
    intro x hx
    by_contra hout
    exact (not_lt_of_ge (lift i x (le_of_not_gt hout))) hx

end Crossings.Occupancy
