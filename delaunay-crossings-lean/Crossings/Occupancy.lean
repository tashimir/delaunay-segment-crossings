-- Finite independent samples and the probability estimates in the window-count lemma.
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped BigOperators

namespace Crossings.Occupancy

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

noncomputable abbrev sampleLaw (n : ℕ) : Measure (Fin n → X) := Measure.pi fun _ => μ

def missed (n : ℕ) (P : Set X) : Set (Fin n → X) :=
  Set.univ.pi (fun _ => Pᶜ)

theorem miss_probability (n : ℕ) {P : Set X} (hP : MeasurableSet P) :
    (sampleLaw μ n).real (missed n P) = (1 - μ.real P)^n := by
  rw [← probReal_compl_eq_one_sub (μ := μ) hP]
  simp [measureReal_def, missed, sampleLaw, Measure.pi_pi]

theorem miss_probability_le (n : ℕ) {P : Set X} (hP : MeasurableSet P) {q : ℝ}
    (hq : q ≤ μ.real P) :
    (sampleLaw μ n).real (missed n P) ≤ Real.exp (-(n : ℝ) * q) := by
  rw [miss_probability μ n hP, show -(n : ℝ) * q = n * (-q) by ring, Real.exp_nat_mul]
  have hp : 0 ≤ 1 - μ.real P := by
    rw [← probReal_compl_eq_one_sub hP]
    exact measureReal_nonneg
  exact pow_le_pow_left₀ hp (by linarith [Real.add_one_le_exp (-q)]) _

theorem any_miss_probability_le {n j : ℕ} (P : Fin j → Set X) (hP : ∀ i, MeasurableSet (P i))
    {q : ℝ} (hq : ∀ i, q ≤ μ.real (P i)) :
    (sampleLaw μ n).real (⋃ i, missed n (P i)) ≤ j * Real.exp (-(n : ℝ) * q) := by
  calc
    _ ≤ ∑ i, (sampleLaw μ n).real (missed n (P i)) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin j, Real.exp (-(n : ℝ) * q) :=
      Finset.sum_le_sum fun i _ => miss_probability_le μ n (hP i) (hq i)
    _ = _ := by simp

noncomputable def countIn {n : ℕ} (R : Set X) (x : Fin n → X) : ℝ :=
  ∑ i, R.indicator (fun _ => (1 : ℝ)) (x i)

omit [MeasurableSpace X] in
private theorem weight_identity (R : Set X) (x : X) :
    Real.exp (R.indicator (fun _ => (1 : ℝ)) x) =
      1 + R.indicator (fun _ => Real.exp 1 - 1) x := by
  classical
  by_cases hx : x ∈ R <;> simp [hx]

theorem collector_mgf {n : ℕ} {R : Set X} (hR : MeasurableSet R) :
    ∫ x : Fin n → X, Real.exp (countIn R x) ∂sampleLaw μ n =
      (1 + μ.real R * (Real.exp 1 - 1))^n := by
  simp_rw [countIn, Real.exp_sum, weight_identity]
  unfold sampleLaw
  rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ)
    (fun x : X => 1 + R.indicator (fun _ => Real.exp 1 - 1) x), integral_add (integrable_const _)
    ((integrable_const _).indicator hR), integral_const, integral_indicator_const _ hR]
  simp [smul_eq_mul]

theorem collector_tail {n : ℕ} {R : Set X} (hR : MeasurableSet R)
    {A u : ℝ} (hmass : n * μ.real R ≤ A * u) :
    (sampleLaw μ n).real {x | ((Real.exp 1 - 1) * A + 1) * u < countIn R x} ≤
      Real.exp (-u) := by
  let t := ((Real.exp 1 - 1) * A + 1) * u
  let f : (Fin n → X) → ℝ := fun x => Real.exp (countIn R x)
  have hf : Integrable f (sampleLaw μ n) := by
    have hi : Integrable (fun x : X => 1 + R.indicator (fun _ => Real.exp 1 - 1) x) μ :=
      (integrable_const _).add ((integrable_const _).indicator hR)
    simpa [f, countIn, Real.exp_sum, weight_identity] using
      (Integrable.fintype_prod (fun _ : Fin n => hi))
  have hE : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
  have hM : ∫ x, f x ∂sampleLaw μ n ≤ Real.exp (n * (μ.real R * (Real.exp 1 - 1))) := by
    rw [show (∫ x, f x ∂sampleLaw μ n) = _ from collector_mgf μ hR, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp (μ.real R * (Real.exp 1 - 1))]
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw μ n)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos (countIn R x)).le) hf (Real.exp t)
  apply (le_of_mul_le_mul_left (a := Real.exp t) _ (Real.exp_pos _))
  calc
    _ ≤ Real.exp t * (sampleLaw μ n).real {x | Real.exp t ≤ f x} := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
      apply measureReal_mono
      · intro x hx
        exact Real.exp_le_exp.mpr (le_of_lt hx)
      · exact measure_ne_top _ _
    _ ≤ ∫ x, f x ∂sampleLaw μ n := hmark
    _ ≤ _ := hM
    _ ≤ Real.exp t * Real.exp (-u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [t]
      nlinarith [mul_le_mul_of_nonneg_right hmass hE]

end Crossings.Occupancy
