-- Global supports of the pencil through a fixed tuple of sites.
import Crossings.EndpointPower

noncomputable section

namespace Crossings.PencilInterval

open Set Metric Crossings.EndpointPower
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem empty_iff_power {V : Set E} (c p₁ ν : E) (a : ℝ) :
    Disjoint V (ball (c+(a/2) • ν) (dist p₁ (c+(a/2) • ν))) ↔
      ∀ p ∈ V, 0 ≤ power c p₁ ν a p := by
  rw [Set.disjoint_left]
  simp only [Metric.mem_ball, not_lt, power, dist_eq_norm, sub_nonneg]
  constructor <;> intro h p hp
  · exact pow_le_pow_left₀ (norm_nonneg _) (h hp) 2
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h _ hp)

theorem exact_interval {V : Set E} {c p₁ ν pL pR : E} {l r : ℝ}
    (hL : ∀ p ∈ V, 0 ≤ power c p₁ ν l p) (hR : ∀ p ∈ V, 0 ≤ power c p₁ ν r p)
    (hpL : pL ∈ V) (hpR : pR ∈ V)
    (hzL : power c p₁ ν l pL = 0) (hzR : power c p₁ ν r pR = 0)
    (hnL : ⟪ν,pL-p₁⟫_ℝ < 0) (hnR : 0 < ⟪ν,pR-p₁⟫_ℝ) :
    {a | Disjoint V (ball (c+(a/2) • ν) (dist p₁ (c+(a/2) • ν)))} = Icc l r := by
  ext a
  change Disjoint _ _ ↔ l ≤ a ∧ a ≤ r
  rw [empty_iff_power]
  constructor
  · intro h
    constructor
    · by_contra! ha
      have hp := h pL hpL
      rw [power_increment c p₁ ν pL l a, hzL] at hp
      linarith [mul_pos_of_neg_of_neg (sub_neg.mpr ha) hnL]
    · by_contra! ha
      have hp := h pR hpR
      rw [power_increment c p₁ ν pR r a, hzR] at hp
      linarith [mul_pos (sub_pos.mpr ha) hnR]
  · rintro ⟨hla,har⟩ p hp
    by_cases hs : 0 ≤ ⟪ν,p-p₁⟫_ℝ
    · rw [power_increment c p₁ ν p r a]
      linarith [hR p hp, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr har) hs]
    · rw [power_increment c p₁ ν p l a]
      linarith [hL p hp, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hla) (le_of_not_ge hs)]

theorem interior_contacts {V : Set E} {c p₁ ν : E} {l a r : ℝ} (hla : l < a) (har : a < r)
    (hL : ∀ p ∈ V, 0 ≤ power c p₁ ν l p) (hR : ∀ p ∈ V, 0 ≤ power c p₁ ν r p) :
    {p ∈ V | power c p₁ ν a p = 0} =
      {p ∈ V | power c p₁ ν l p = 0 ∧ power c p₁ ν r p = 0} := by
  ext p
  change (_ ∧ _) ↔ _ ∧ _ ∧ _
  constructor
  · rintro ⟨hp,hz⟩
    have hleft := hL p hp
    have hright := hR p hp
    rw [power_increment c p₁ ν p a l, hz] at hleft
    rw [power_increment c p₁ ν p a r, hz] at hright
    have hh : ⟪ν,p-p₁⟫_ℝ = 0 := by
      rcases lt_trichotomy ⟪ν,p-p₁⟫_ℝ 0 with h | h | h
      · linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hla) h]
      · exact h
      · linarith [mul_pos (sub_pos.mpr har) h]
    exact ⟨hp, by simp [power_increment c p₁ ν p a l, hh,hz],
      by simp [power_increment c p₁ ν p a r, hh,hz]⟩
  · rintro ⟨hp,hl,hr⟩
    have h := power_increment c p₁ ν p l r
    rw [hl,hr] at h
    have hprod : (r-l)*⟪ν,p-p₁⟫_ℝ = 0 := by linarith
    have hh := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hla.trans har).ne')
    exact ⟨hp, by simp [power_increment c p₁ ν p l a, hl, hh]⟩

end Crossings.PencilInterval
