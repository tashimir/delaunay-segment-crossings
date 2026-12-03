-- Used in crossing counts along ellipsoid axes.
import Crossings.SegmentCount
import Mathlib.Topology.Compactness.Compact

open Set Metric MeasureTheory
open scoped Topology

namespace Crossings.CompactWalk

open Crossings.SegmentCount

theorem uniform_parameters {X : Type*} [TopologicalSpace X] {Q : Set X} (hQ : IsCompact Q)
    (P : X → ℝ → ℝ → ℕ → Prop)
    (mono : ∀ x {b b' C C' : ℝ} {n n' : ℕ}, 0 < b' → b' ≤ b → C ≤ C' → n ≤ n' →
      P x b C n → P x b' C' n')
    (loc : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ b > 0, ∃ C > 0, ∃ n, ∀ y ∈ U, P y b C n) :
    ∃ b > 0, ∃ C > 0, ∃ n, ∀ y ∈ Q, P y b C n := by
  classical
  choose U hU b hb C hC n hn using loc
  obtain ⟨t, ht⟩ := hQ.elim_nhds_subcover' U hU
  have params (s : Finset Q) : ∃ β > (0 : ℝ), ∃ D > (0 : ℝ), ∃ N : ℕ,
      ∀ i ∈ s, β ≤ b i i.2 ∧ C i i.2 ≤ D ∧ n i i.2 ≤ N := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, 1, one_pos, 0, by simp⟩
    | insert i s _ ih =>
      obtain ⟨β, hβ, D, hD, N, hN⟩ := ih
      refine ⟨min β (b i i.2), lt_min hβ (hb i i.2), max D (C i i.2),
        hD.trans_le (le_max_left ..), max N (n i i.2), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨min_le_right .., le_max_right .., le_max_right ..⟩
      · obtain ⟨hr, hD', hn'⟩ := hN j hj
        exact ⟨(min_le_left ..).trans hr, hD'.trans (le_max_left ..),
          hn'.trans (le_max_left ..)⟩
  obtain ⟨β, hβ, D, hD, N, hN⟩ := params t
  refine ⟨β, hβ, D, hD, N, ?_⟩
  intro y hy
  obtain ⟨i, hi, hiy⟩ := Set.mem_iUnion₂.mp (ht hy)
  obtain ⟨hr, hD', hn'⟩ := hN i hi
  exact mono y hβ hr hD' hn' (hn i i.2 y hiy)

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_segment_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (cells : (n : ℕ) → Ω n → Finset ι)
    (region : (n : ℕ) → Ω n → ι → Set E) (δ : ℕ) {Q : Set E} (hQ : IsCompact Q)
    (ballMeas : ∀ n y r, AEStronglyMeasurable
      (fun ω => ((hits (cells n ω) (region n ω) (ball y r)).card : ℝ)) (μ n))
    (segMeas : ∀ n a b, AEStronglyMeasurable (fun ω =>
      ((hits (cells n ω) (fun c => interior (region n ω c)) (segment ℝ a b)).card : ℝ)) (μ n))
    (loc : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ β > (0 : ℝ), ∃ D > (0 : ℝ), ∃ N : ℕ,
      ∀ y ∈ U, ∀ n ≥ N,
        let f := fun ω => ((hits (cells n ω) (region n ω)
          (ball y (β / (n : ℝ)^(1/(δ : ℝ))))).card : ℝ)
        Integrable f (μ n) ∧ (∫ ω, f ω ∂μ n) ≤ D) :
    ∃ C > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : E, segment ℝ a b ⊆ Q →
      (∫ ω, ((hits (cells n ω) (fun c => interior (region n ω c)) (segment ℝ a b)).card : ℝ)
        ∂μ n) ≤ C * (1 + dist a b * (n : ℝ)^(1/(δ : ℝ))) := by
  classical
  let scale := fun n : ℕ => (n : ℝ)^(1/(δ : ℝ))
  let F := fun (y : E) (β : ℝ) (n : ℕ) (ω : Ω n) =>
    ((hits (cells n ω) (region n ω) (ball y (β/scale n))).card : ℝ)
  let P := fun (y : E) (β D : ℝ) (N : ℕ) => ∀ n ≥ N,
    Integrable (F y β n) (μ n) ∧ (∫ ω, F y β n ω ∂μ n) ≤ D
  have mono : ∀ y {β β' D D' : ℝ} {N N' : ℕ}, 0 < β' → β' ≤ β → D ≤ D' → N ≤ N' →
      P y β D N → P y β' D' N' := by
    intro y β β' D D' N N' _ hr hD hN h n hn
    obtain ⟨hi, he⟩ := h n (hN.trans hn)
    have hs : 0 ≤ scale n := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have leF (ω : Ω n) : F y β' n ω ≤ F y β n ω := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro c hc
      obtain ⟨hc, x, hx, hball⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hc, x, hx, (ball_subset_ball (div_le_div_of_nonneg_right hr hs)) hball⟩
    have hi' : Integrable (F y β' n) (μ n) := hi.mono' (ballMeas ..)
      (Filter.Eventually.of_forall (fun ω => by simpa [F] using leF ω))
    exact ⟨hi', (integral_mono hi' hi leF).trans (he.trans hD)⟩
  obtain ⟨β, hβ, D, hD, N, h⟩ := uniform_parameters hQ P mono loc
  let K := max 1 (1/β)
  have hK : 1 ≤ K := le_max_left ..
  have hβK : 1/β ≤ K := le_max_right ..
  refine ⟨D*K, mul_pos hD (zero_lt_one.trans_le hK), max 1 N, ?_⟩
  intro n hn a b hs
  have hn' := (le_max_right 1 N).trans hn
  have hnp : 0 < n := (le_max_left 1 N).trans hn
  have hsc : 0 < scale n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnp) _
  have bound := integral_segmentCount_le (μ n) (cells n) (region n) hs (div_pos hβ hsc)
    hD.le (segMeas ..) (fun y hy => (h y hy n hn').1) (fun y hy => (h y hy n hn').2)
  have hfactor : 0 ≤ dist a b * scale n := mul_nonneg dist_nonneg hsc.le
  change _ ≤ D * K * (1 + dist a b * scale n)
  calc
    _ ≤ (1 + dist a b / (β/scale n))*D := bound
    _ = D * (1 + (dist a b * scale n)*(1/β)) := by rw [div_div_eq_mul_div]; ring
    _ ≤ D * (K + (dist a b * scale n)*K) := mul_le_mul_of_nonneg_left
      (add_le_add hK (mul_le_mul_of_nonneg_left hβK hfactor)) hD.le
    _ = _ := by ring

end Crossings.CompactWalk
