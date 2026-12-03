-- Expected crossings beyond the intrinsic-spacing bound.
import Crossings.SoCG.Supplement.Base

noncomputable section

namespace Crossings.SoCG.IntrinsicFailure

open Set Metric MeasureTheory
open Crossings.SliceWalkUpper Crossings.SliceWalkLower Crossings.SegmentCount Crossings.Occupancy
open Crossings.WindowWalk
open scoped Pointwise

theorem linear_beats (k : ℕ) (hk : 1 ≤ k) {c x C L : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (1 + L * (n:ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) < c * (1 + n * x) := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((C + C * L + 1) / (c * x))
  set m : ℕ := max (max N K) 1 with hm
  refine ⟨m ^ 2, ?_, ?_⟩
  · calc N ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
      _ ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
  · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast le_max_right (max N K) 1
    have hmK : (K:ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right N K) (le_max_left _ _)
    have hcx : 0 < c * x := mul_pos hc hx
    have h1 : C + C * L + 1 ≤ c * x * m := by
      have := (div_le_iff₀ hcx).mp (hK.trans hmK)
      linarith
    have h2 : (C + C * L + 1) * m ≤ c * x * m * m :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have hn1 : (1:ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; nlinarith
    have hexp : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (2:ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
      exact this
    have hpow : ((m ^ 2 : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ m := by
      calc ((m ^ 2 : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))
          ≤ ((m ^ 2 : ℕ) : ℝ) ^ (1 / (2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hexp
        _ = m := by
          rw [← Real.sqrt_eq_rpow, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)]
    have hCm : C ≤ C * m := by nlinarith
    calc C * (1 + L * ((m ^ 2 : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)))
        ≤ C * (1 + L * m) := by
          apply mul_le_mul_of_nonneg_left _ hC
          nlinarith [mul_le_mul_of_nonneg_left hpow hL]
      _ = C + C * L * m := by ring
      _ < c + C * m + C * L * m + m := by nlinarith
      _ = c + (C + C * L + 1) * m := by ring
      _ ≤ c + c * x * m * m := by linarith
      _ = c * (1 + ((m ^ 2 : ℕ) : ℝ) * x) := by push_cast; ring

theorem spheroid_intrinsic_bound_fails (k : ℕ) (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    (a R : ℝ) (ha : 0 < a) (hR : a < R)
    (rule : Selection {p : EuclideanSpace ℝ (Fin (k+2)) |
        (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 = 1} (fun p => ‖p‖ ^ 2) (k+2))
    (cov : ∀ n, CoversHull rule n) (u v : EuclideanSpace ℝ (Fin (k+2)))
    (hs : segment ℝ u v ⊆ κ • {p : EuclideanSpace ℝ (Fin (k+2)) |
        (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 ≤ 1})
    (hΔ : u 0 ≠ v 0) (C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    ∃ n ≥ N, C * (1 + dist u v * (n:ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) <
      ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ u v)).card : ℝ)
        ∂sampleLaw (ChartMass.normalizedIntrinsic {p : EuclideanSpace ℝ (Fin (k+2)) |
          (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 = 1} (k+1)) n := by
  obtain ⟨c, hc, C', -, n₀, h⟩ := corollary_D_3 k hκ hκ1
  have hx : 0 < |v 0 - u 0| / R :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hΔ))) (ha.trans hR)
  obtain ⟨n, hn, hlt⟩ := linear_beats k hk hc hx hC (dist_nonneg (x := u) (y := v)) (max N n₀)
  refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
  have hall := h a R ha hR
  dsimp only at hall
  have hb := (hall.2.2.2 rule n (le_trans (le_max_right _ _) hn) (cov n) u v hs).1
  exact lt_of_lt_of_le hlt hb

example (k : ℕ) (a R : ℝ) :
    ∀ n, CoversHull (ELL.delaunayRule {p : EuclideanSpace ℝ (Fin (k+2)) |
        (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 = 1} (k+2)) n :=
  fun n => ELL.delaunayRule_covers _ (by simp) n

theorem solid_ball_baseline (d : ℕ) (hd : 1 ≤ d) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (hQ : IsCompact Q) (hQK : Q ⊆ ball 0 1) :
    ∃ C > (0:ℝ), ∀ rule : RegularTheorem.Selection (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) d,
      VolumeTheorem.disjointInteriors rule →
      ∀ n : ℕ, 1 ≤ n → ∀ a b : EuclideanSpace ℝ (Fin d), segment ℝ a b ⊆ Q →
        RegularTheorem.expected rule (ProbabilityTheory.cond volume (closedBall 0 1)) n a b ≤
          1 + C * dist a b * (n:ℝ) ^ (1/(d:ℝ)) := by
  have hint : (interior (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩
  obtain ⟨-, hcomp⟩ := proposition_A_1 hd (isCompact_closedBall _ _) (convex_closedBall _ _) hint
    (m₀ := 1) (M₀ := 1) one_pos one_pos
  obtain ⟨C, hC, h⟩ := hcomp Q hQ (by rwa [interior_closedBall _ one_ne_zero])
  obtain ⟨prob, dens⟩ := VOL.uniform_density (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    hint
  exact ⟨C, hC, fun rule tri n hn a b hab => (h _ dens rule tri n hn a b hab).2⟩

theorem liminf_beats_linear {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : (c : EReal) ≤ Filter.liminf (fun n : ℕ => ((a n / (n:ℝ) ^ (4/3:ℝ) : ℝ) : EReal))
      Filter.atTop) (C L : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, C * (1 + L * n) < a n := by
  have half : ((c / 2 : ℝ) : EReal) <
      Filter.liminf (fun n : ℕ => ((a n / (n:ℝ) ^ (4/3:ℝ) : ℝ) : EReal)) Filter.atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (half_lt_self hc)) h
  have h1 := Filter.eventually_lt_of_lt_liminf half
  have h3 : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (|C| * (1 + |L|)) / c + 1 < (n:ℝ) ^ (1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  filter_upwards [h1, h3, Filter.eventually_ge_atTop 1] with n h1 h3 hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have npos : (0:ℝ) < n := by linarith
  have hpos : 0 < (n:ℝ) ^ (4/3:ℝ) := Real.rpow_pos_of_pos npos _
  have hsplit : (n:ℝ) ^ (4/3:ℝ) = n * (n:ℝ) ^ (1/3:ℝ) := by
    rw [show (4/3:ℝ) = 1 + 1/3 by norm_num, Real.rpow_add npos, Real.rpow_one]
  have ha : c / 2 * (n:ℝ) ^ (4/3:ℝ) < a n := by
    have := EReal.coe_lt_coe_iff.mp h1
    rwa [lt_div_iff₀ hpos] at this
  have hb : C * (1 + L * n) ≤ |C| * (1 + |L|) * n := by
    have e1 : C * (1 + L * n) ≤ |C| * |1 + L * n| := by
      rw [← abs_mul]; exact le_abs_self _
    have e2 : |1 + L * n| ≤ (1 + |L|) * n := by
      calc |1 + L * n| ≤ |(1:ℝ)| + |L * n| := abs_add_le _ _
        _ = 1 + |L| * n := by rw [abs_one, abs_mul, abs_of_pos npos]
        _ ≤ (1 + |L|) * n := by nlinarith [abs_nonneg L]
    calc C * (1 + L * n) ≤ |C| * |1 + L * n| := e1
      _ ≤ |C| * ((1 + |L|) * n) := mul_le_mul_of_nonneg_left e2 (abs_nonneg C)
      _ = |C| * (1 + |L|) * n := by ring
  have hc2 : |C| * (1 + |L|) < c / 2 * (n:ℝ) ^ (1/3:ℝ) := by
    have hK : 2 * (|C| * (1 + |L|)) / c < (n:ℝ) ^ (1/3:ℝ) := by linarith
    rw [div_lt_iff₀ hc] at hK
    linarith
  have key : |C| * (1 + |L|) * n < c / 2 * (n:ℝ) ^ (4/3:ℝ) := by
    rw [hsplit]
    calc |C| * (1 + |L|) * n < (c / 2 * (n:ℝ) ^ (1/3:ℝ)) * n := mul_lt_mul_of_pos_right hc2 npos
      _ = c / 2 * (n * (n:ℝ) ^ (1/3:ℝ)) := by ring
  linarith

theorem curve_intrinsic_bound_fails :
    ∃ L : SmoothCircleLength.Loop, ∃ cm cp : Crossings.CircleGeometry.Space, ∃ ρ > (0:ℝ),
      ∀ rule : RegularTheorem.Selection L.Γ 3,
        (∀ᶠ n : ℕ in Filter.atTop, ∀ᵐ y ∂Occupancy.sampleLaw L.sampling n,
          (interior (convexHull ℝ (range y))).Nonempty →
          ∀ q ∈ convexHull ℝ (range y), ∃ T ∈ rule.cells n y, q ∈ WindowWalk.simplex T) →
        ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ, ∀ C : ℝ,
          ∀ᶠ n : ℕ in Filter.atTop,
            C * (1 + dist a b * n) < RegularTheorem.expected rule L.sampling n a b := by
  obtain ⟨L, -, -, -, -, -, cm, cp, ρ, hρ, -, -, -, hcount⟩ := corollary_F_2
  obtain ⟨c, hc, -, -, -, -, -, hrule, -⟩ := hcount
  exact ⟨L, cm, cp, ρ, hρ, fun rule cov a ha b hb C =>
    liminf_beats_linear hc (hrule rule cov a ha b hb) C (dist a b)⟩

end Crossings.SoCG.IntrinsicFailure
