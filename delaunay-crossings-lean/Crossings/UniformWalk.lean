-- Walk estimates for a class of sampling laws.
import Crossings.WindowWalk

namespace Crossings.UniformWalk

open Set Metric MeasureTheory
open scoped Topology
open Crossings.SegmentCount Crossings.CompactWalk Crossings.Occupancy Crossings.WindowWalk

private theorem measurable_extended_card {X I : Type*} [MeasurableSpace X]
    {V : Set X} (hV : MeasurableSet V) {n : ℕ} (cells : (Fin n → X) → Finset I)
    (hm : Measurable (fun ω : samplesIn V n => ((cells ω.1).card : ℝ))) :
    Measurable (fun ω => ((cellsOnSamples V cells ω).card : ℝ)) := by
  apply measurable_of_restrict_of_restrict_compl (measurableSet_samplesIn hV n)
  · change Measurable (fun ω : samplesIn V n => ((cellsOnSamples V cells ω.1).card : ℝ))
    simpa only [cellsOnSamples, Subtype.coe_prop, ite_true] using hm
  · let outside : Set (Fin n → X) := (samplesIn V n)ᶜ
    change Measurable (fun ω : outside => ((cellsOnSamples V cells ω.1).card : ℝ))
    have hzero (ω : outside) : cellsOnSamples V cells ω.1 = ∅ := by
      have hout : ω.1 ∉ samplesIn V n := ω.2
      simp [cellsOnSamples, hout]
    simpa only [hzero, Finset.card_empty, Nat.cast_zero] using
      (measurable_const : Measurable (fun _ : outside => (0 : ℝ)))

private theorem ae_card_extended {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {V : Set X} (hμ : μ Vᶜ = 0)
    {n : ℕ} (cells : (Fin n → X) → Finset I) :
    (fun ω => ((cellsOnSamples V cells ω).card : ℝ)) =ᵐ[sampleLaw μ n]
      (fun ω => ((cells ω).card : ℝ)) := by
  filter_upwards [ae_samplesIn μ hμ n] with ω hω
  simp [cellsOnSamples, hω]

theorem window_count_on_support (d J : ℕ) {a A v₀ : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hv : 0 < v₀) :
    ∃ D > (0 : ℝ), ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      {V : Set X}, MeasurableSet V → μ Vᶜ = 0 → ∀ n : ℕ, 0 < n →
      ∀ cells : (Fin n → X) → Finset (Finset X),
      (∀ ω ∈ samplesIn V n, ∀ c ∈ cells ω, c.card = d+1 ∧ ∀ p ∈ c, p ∈ range ω) →
      Measurable (fun ω : samplesIn V n => ((cells ω.1).card : ℝ)) →
      SitePatchesOn μ V cells a A v₀ J →
      Integrable (fun ω => ((cells ω).card : ℝ)) (sampleLaw μ n) ∧
      (∫ ω, ((cells ω).card : ℝ) ∂sampleLaw μ n) ≤ D := by
  obtain ⟨D, hD⟩ := window_count_sites_moment d J ha hA hv (p := 1) zero_le_one
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro X m μ prob V hV hμ n hn cells hsites hm hpatch
  have hext : ∀ ω, ∀ c ∈ cellsOnSamples V cells ω,
      c.card = d+1 ∧ ∀ p ∈ c, p ∈ range ω := by
    intro ω c hc
    by_cases hω : ω ∈ samplesIn V n
    · exact hsites ω hω c (by simpa [cellsOnSamples, hω] using hc)
    · simp [cellsOnSamples, hω] at hc
  obtain ⟨hi, hb⟩ := hD μ n hn (cellsOnSamples V cells) hext
    (measurable_extended_card hV cells hm) (sitePatchesOn_extend hpatch)
  simp only [Real.rpow_one] at hi hb
  have heq := ae_card_extended μ hμ cells
  exact ⟨hi.congr heq, (integral_congr_ae heq).symm.trans_le (hb.trans (le_max_right ..))⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

theorem compact_walk_from_patches_on_support_uniform
    (laws : Set (Measure E)) {V : Set E} (hV : MeasurableSet V)
    (support : ∀ μ ∈ laws, μ Vᶜ = 0)
    (d δ : ℕ) (cells : (n : ℕ) → (Fin n → E) → Finset (Finset E))
    (vertices : ∀ n ω, ω ∈ samplesIn V n → ∀ v ∈ cells n ω,
      v.card = d+1 ∧ ∀ p ∈ v, p ∈ range ω)
    {Q : Set E} (hQ : IsCompact Q)
    (ballMeas : ∀ n y r, Measurable (fun ω : samplesIn V n =>
      ((hits (cells n ω.1) simplex (ball y r)).card : ℝ)))
    (segMeas : ∀ n a b, Measurable (fun ω : samplesIn V n =>
      ((hits (cells n ω.1) (fun v => interior (simplex v)) (segment ℝ a b)).card : ℝ)))
    (charts : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ β > (0 : ℝ), ∃ a > 0, ∃ A > 0, ∃ v₀ > 0,
      ∃ J N : ℕ, ∀ y ∈ U, ∀ n ≥ N, ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      μ ∈ laws → SitePatchesOn μ V
        (fun ω => hits (cells n ω) simplex (ball y (β/(n : ℝ)^(1/(δ : ℝ))))) a A v₀ J) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ (μ : Measure E) [IsProbabilityMeasure μ], μ ∈ laws →
      ∀ n ≥ N, ∀ a b : E, segment ℝ a b ⊆ Q →
      (∫ ω, ((hits (cells n ω) (fun v => interior (simplex v)) (segment ℝ a b)).card : ℝ)
        ∂sampleLaw μ n) ≤ C * (1 + dist a b * (n : ℝ)^(1/(δ : ℝ))) := by
  classical
  let scale := fun n : ℕ => (n : ℝ)^(1/(δ : ℝ))
  let F := fun (y : E) (β : ℝ) (n : ℕ) (ω : Fin n → E) =>
    ((hits (cells n ω) simplex (ball y (β/scale n))).card : ℝ)
  let P := fun (y : E) (β D : ℝ) (N : ℕ) => ∀ n ≥ N,
    ∀ (μ : Measure E) [IsProbabilityMeasure μ], μ ∈ laws →
    Integrable (F y β n) (sampleLaw μ n) ∧ (∫ ω, F y β n ω ∂sampleLaw μ n) ≤ D
  have hmeas {I : Type} (n : ℕ) (cs : (Fin n → E) → Finset I)
      (hm : Measurable (fun ω : samplesIn V n => ((cs ω.1).card : ℝ)))
      (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ ∈ laws) :
      AEStronglyMeasurable (fun ω => ((cs ω).card : ℝ)) (sampleLaw μ n) :=
    (measurable_extended_card hV cs hm).aestronglyMeasurable.congr
      (ae_card_extended μ (support μ hμ) cs)
  have mono : ∀ y {β β' D D' : ℝ} {N N' : ℕ}, 0 < β' → β' ≤ β → D ≤ D' → N ≤ N' →
      P y β D N → P y β' D' N' := by
    intro y β β' D D' N N' _ hr hD hN h n hn μ prob hμ
    obtain ⟨hi, hb⟩ := h n (hN.trans hn) μ hμ
    have hle (ω : Fin n → E) : F y β' n ω ≤ F y β n ω := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro c hc
      obtain ⟨hc, x, hx, hball⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hc, x, hx,
        ball_subset_ball (div_le_div_of_nonneg_right hr (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hball⟩
    have hi' := hi.mono' (hmeas n _ (ballMeas n y (β'/scale n)) μ hμ)
      (Filter.Eventually.of_forall (fun ω => by simpa [F] using hle ω))
    exact ⟨hi', (integral_mono hi' hi hle).trans (hb.trans hD)⟩
  obtain ⟨β, hβ, D, hD, N, h⟩ := uniform_parameters hQ P mono (by
    intro x hx
    obtain ⟨U, hU, β, hβ, a, ha, A, hA, v₀, hv₀, J, N, h⟩ := charts x hx
    obtain ⟨D, hD, bound⟩ := window_count_on_support d J ha hA hv₀
    refine ⟨U, hU, β, hβ, D, hD, max 1 N, ?_⟩
    intro y hy n hn μ prob hμ
    exact bound μ hV (support μ hμ) n ((le_max_left 1 N).trans hn)
      (fun ω => hits (cells n ω) simplex (ball y (β/scale n)))
      (fun ω hω v hv => vertices n ω hω v (Finset.mem_filter.mp hv).1)
      (ballMeas n y _) (h y hy n ((le_max_right 1 N).trans hn) μ hμ))
  let K := max 1 (1 / β)
  have hK : 1 ≤ K := le_max_left ..
  have hβK : 1 / β ≤ K := le_max_right ..
  refine ⟨D*K, mul_pos hD (zero_lt_one.trans_le hK), max 1 N, ?_⟩
  intro μ prob hμ n hn a b hs
  have hn' := (le_max_right 1 N).trans hn
  have hsc : 0 < scale n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr ((le_max_left 1 N).trans hn)) _
  have bound := integral_segmentCount_le (sampleLaw μ n) (cells n) (fun _ => simplex) hs
    (div_pos hβ hsc) hD.le (hmeas n _ (segMeas n a b) μ hμ)
    (fun y hy => (h y hy n hn' μ hμ).1) (fun y hy => (h y hy n hn' μ hμ).2)
  have hfactor : 0 ≤ dist a b * scale n := mul_nonneg dist_nonneg hsc.le
  change _ ≤ D * K * (1 + dist a b * scale n)
  calc
    _ ≤ (1 + dist a b / (β/scale n))*D := bound
    _ = D * (1 + (dist a b * scale n)*(1/β)) := by rw [div_div_eq_mul_div]; ring
    _ ≤ D * (K + (dist a b * scale n)*K) := mul_le_mul_of_nonneg_left
      (add_le_add hK (mul_le_mul_of_nonneg_left hβK hfactor)) hD.le
    _ = _ := by ring

theorem whole_segment_walk_from_patches (d J : ℕ) {a A v₀ : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hv : 0 < v₀) :
    ∃ D > (0 : ℝ), ∀ (μ : Measure E) [IsProbabilityMeasure μ] {V : Set E},
      MeasurableSet V → μ Vᶜ = 0 → ∀ n : ℕ, 0 < n →
      ∀ (cells : (Fin n → E) → Finset (Finset E)) (u v : E),
      (∀ ω ∈ samplesIn V n, ∀ c ∈ cells ω, c.card = d+1 ∧ ∀ p ∈ c, p ∈ range ω) →
      Measurable (fun ω : samplesIn V n =>
        ((hits (cells ω.1) (fun c => interior (simplex c)) (segment ℝ u v)).card : ℝ)) →
      SitePatchesOn μ V (fun ω => hits (cells ω) simplex (segment ℝ u v)) a A v₀ J →
      (∫ ω, ((hits (cells ω) (fun c => interior (simplex c)) (segment ℝ u v)).card : ℝ)
        ∂sampleLaw μ n) ≤ D := by
  classical
  obtain ⟨D, hD, h⟩ := window_count_on_support d J ha hA hv
  refine ⟨D, hD, ?_⟩
  intro μ prob V hV hμ n hn cells u v hsites hm hpatch
  apply (h μ hV hμ n hn _ (fun ω hω c hc => hsites ω hω c (Finset.mem_filter.mp hc).1) hm ?_).2
  intro s hs hs₀
  obtain ⟨j, hj, P, R, hP, hR, hmass, hloc⟩ := hpatch s hs hs₀
  refine ⟨j, hj, P, R, hP, hR, hmass, ?_⟩
  intro ω hω hocc c hc
  obtain ⟨hc, x, hxc, hxs⟩ := Finset.mem_filter.mp hc
  exact hloc ω hω hocc c (Finset.mem_filter.mpr ⟨hc, x, interior_subset hxc, hxs⟩)

end Crossings.UniformWalk
