-- Used in window estimates for regular contacts.
import Crossings.Occupancy
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

open MeasureTheory Set
open scoped BigOperators

namespace Crossings.Occupancy

theorem simplex_count_le {n k : ℕ} (cells : Finset (Finset (Fin n))) (sites : Finset (Fin n))
    (h : ∀ c ∈ cells, c ⊆ sites ∧ c.card = k) : cells.card ≤ sites.card ^ k := by
  calc
    _ ≤ (sites.powersetCard k).card :=
      Finset.card_le_card (fun c hc => Finset.mem_powersetCard.mpr (h c hc))
    _ = sites.card.choose k := Finset.card_powersetCard _ _
    _ ≤ _ := Nat.choose_le_pow _ _

noncomputable def collectorIndices {X : Type*} {n : ℕ} (R : Set X) (x : Fin n → X) :
    Finset (Fin n) := by classical exact Finset.univ.filter (fun i => x i ∈ R)

theorem card_collectorIndices {X : Type*} {n : ℕ} (R : Set X) (x : Fin n → X) :
    ((collectorIndices R x).card : ℝ) = countIn R x := by
  classical
  simp [collectorIndices, countIn, Set.indicator]

theorem window_tail_at_scale {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n k j : ℕ} (cells : (Fin n → X) → Finset (Finset (Fin n)))
    (P : Fin j → Set X) (R : Set X) (hP : ∀ i, MeasurableSet (P i)) (hR : MeasurableSet R)
    {a A u : ℝ}
    (hmP : ∀ i, a * u ≤ n * μ.real (P i)) (hmR : n * μ.real R ≤ A * u)
    (hlocal : ∀ x, (∀ i, x ∉ missed n (P i)) →
      ∀ c ∈ cells x, c ⊆ collectorIndices R x ∧ c.card = k) :
    (sampleLaw μ n).real {x | (((Real.exp 1 - 1) * A + 1) * u)^k < ((cells x).card : ℝ)} ≤
      j * Real.exp (-(a * u)) + Real.exp (-u) := by
  classical
  let t := ((Real.exp 1 - 1) * A + 1) * u
  let E := ⋃ i, missed n (P i)
  let F := {x : Fin n → X | t < countIn R x}
  have hsub : {x | t^k < ((cells x).card : ℝ)} ⊆ E ∪ F := by
    intro x hx
    by_contra hout
    have h₁ : x ∉ E := fun h => hout (Or.inl h)
    have h₂ : countIn R x ≤ t := le_of_not_gt (fun h => hout (Or.inr h))
    have hcard := simplex_count_le _ _ (hlocal x (fun i hi => h₁ (mem_iUnion.mpr ⟨i, hi⟩)))
    have hreal : ((cells x).card : ℝ) ≤ ((collectorIndices R x).card : ℝ)^k := by
      exact_mod_cast hcard
    rw [card_collectorIndices] at hreal
    have hnn : 0 ≤ countIn R x := by rw [← card_collectorIndices]; positivity
    exact (not_lt_of_ge (hreal.trans (pow_le_pow_left₀ hnn h₂ _))) hx
  have hmiss : (sampleLaw μ n).real E ≤ j * Real.exp (-(a*u)) := by
    calc
      _ ≤ ∑ i, (sampleLaw μ n).real (missed n (P i)) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin j, Real.exp (-(a*u)) := Finset.sum_le_sum (fun i _ =>
        (miss_probability_le μ n (hP i) le_rfl).trans (Real.exp_le_exp.mpr (by linarith [hmP i])))
      _ = _ := by simp
  exact (measureReal_mono hsub).trans ((measureReal_union_le E F).trans
    (add_le_add hmiss (collector_tail μ hR hmR)))

end Crossings.Occupancy
