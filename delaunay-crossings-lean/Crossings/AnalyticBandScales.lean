-- The derivative errors on the shrinking phase band are uniformly smaller than h².
import Crossings.AnalyticBandJets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Crossings.AnalyticBandJets
open Set Filter Metric CircleGeometry
open scoped ContDiff Topology

theorem shrinking_band {γ : Fin 3 → ℝ → Space} {M : ℕ} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (jets : Matches M γ) (hM : 2 ≤ M) {ε : ℝ} (hε : 0 < ε)
    (exponent : 2 < ε * ((M-1 : ℕ) : ℝ)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, j ≤ 2 → ∀ t u : ℝ, |t| ≤ (n:ℝ)^(-ε) →
      |u| ≤ 2*(n:ℝ)^(-ε) → |errorJet γ i j t u| ≤ a*(1/(n:ℝ))^2 := by
  obtain ⟨C,hC,bound⟩ := uniform_taylor smooth jets
  let k := M-1
  have gap : 0 < ε * (k:ℝ) - 2 := sub_pos.mpr exponent
  have bandLimit : Tendsto (fun n : ℕ => (n:ℝ)^(-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  have rateLimit : Tendsto (fun n : ℕ => (n:ℝ)^(-(ε*(k:ℝ)-2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop gap).comp tendsto_natCast_atTop_atTop
  have pref : 0 < C*2^k := by positivity
  filter_upwards [eventually_gt_atTop 0,bandLimit.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    rateLimit.eventually_lt_const (div_pos ha pref)] with n hn small rate
  intro i j hj t u ht hu
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have ub : |u| ≤ 1 := by linarith
  have tb : |t| ≤ 1 := by linarith
  have coeff : C * 2^k * (n:ℝ)^(-(ε*(k:ℝ)-2)) ≤ a := by
    have := (lt_div_iff₀ pref).mp rate
    linarith
  have ident : (n:ℝ)^(-(ε*(k:ℝ)-2)) =
      ((n:ℝ)^(-ε))^k * (n:ℝ)^2 := by
    rw [show -(ε*(k:ℝ)-2) = (-ε)*(k:ℝ)+2 by ring,Real.rpow_add pn,
      Real.rpow_mul_natCast pn.le,Real.rpow_two]
  rw [ident] at coeff
  calc
    _ ≤ C * |u|^(M+1-j) := bound i j (by omega) t u tb ub
    _ ≤ C * |u|^k := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact pow_le_pow_of_le_one (abs_nonneg u) ub (by dsimp [k]; omega)
    _ ≤ C * (2*(n:ℝ)^(-ε))^k := by gcongr
    _ ≤ _ := by
      rw [mul_pow,one_div,inv_pow,← div_eq_mul_inv]
      apply (le_div_iff₀ (sq_pos_of_pos pn)).mpr
      linarith only [show C * (2^k * ((n:ℝ)^(-ε))^k) * (n:ℝ)^2 =
        C * 2^k * (((n:ℝ)^(-ε))^k * (n:ℝ)^2) by ring,coeff]

end Crossings.AnalyticBandJets
