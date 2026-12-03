-- Containment of every sampling interval in a common compact parameter chart.
import Crossings.CurvePhaseGrid

noncomputable section
namespace Crossings.CurvePhaseGridFit

open Set Filter Real CurvePhaseGrid
open scoped Topology

theorem windows {D L T ε b c₁ c₂ : ℝ} (hL : 0<L) (hT : 0<T) (hε : 0≤ε) (hb : 0<b) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin (count (T/(3*L)) ε n),
      guard D L n i.val ⊆ Icc (-b) (T+b) ∧ front c₁ c₂ L n i.val ⊆ Icc (-b) (T+b) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ => D/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hs : Tendsto (fun n : ℕ => (n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp hn
  have hsmall (a : ℝ) : ∀ᶠ n : ℕ in atTop, a*(n:ℝ)^(-(2/3:ℝ)) ∈ Ioo (-b) b := by
    have hlim : Tendsto (fun n : ℕ => a*(n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 0) := by simpa using hs.const_mul a
    exact hlim.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hb) hb)
  filter_upwards [hg.eventually_lt_const hb,hsmall c₁,hsmall c₂,eventually_ge_atTop 1] with n hg' h1 h2 hn1
  intro i
  have h := center_in_range hT hL (show 0<n by omega) i
  have p : (1:ℝ)≤n := by exact_mod_cast hn1
  have r : (n:ℝ)^(-ε) ≤ 1 := by
    convert Real.rpow_le_rpow_of_exponent_le p (neg_nonpos.mpr hε) using 1
    simp
  have hi : center L n i.val ≤ T := by
    have := mul_le_mul_of_nonneg_left r hT.le
    linarith [h.2]
  exact ⟨Icc_subset_Icc (by linarith [h.1]) (by linarith),
    Icc_subset_Icc (by linarith [h.1,h1.1]) (by linarith [h2.2])⟩

end Crossings.CurvePhaseGridFit
