-- Used in crossing counts along ellipsoid axes.
import Crossings.CompactWalk
import Crossings.WindowSites
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

open Set Metric MeasureTheory
open scoped Topology ENNReal BigOperators

namespace Crossings.WindowWalk

open Crossings.SegmentCount Crossings.CompactWalk Crossings.Occupancy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def simplex (v : Finset E) : Set E := convexHull ℝ (v : Set E)

theorem compact_walk_from_patches [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (d δ : ℕ) (cells : (n : ℕ) → (Fin n → E) → Finset (Finset E))
    (vertices : ∀ n ω, ∀ v ∈ cells n ω, v.card = d+1 ∧ ∀ p ∈ v, p ∈ range ω)
    {Q : Set E} (hQ : IsCompact Q)
    (ballMeas : ∀ n y r, Measurable (fun ω => ((hits (cells n ω) simplex (ball y r)).card : ℝ)))
    (segMeas : ∀ n a b, Measurable (fun ω =>
      ((hits (cells n ω) (fun v => interior (simplex v)) (segment ℝ a b)).card : ℝ)))
    (charts : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ β > (0 : ℝ), ∃ a > 0, ∃ A > 0, ∃ v₀ > 0,
      ∃ J N : ℕ, ∀ y ∈ U, ∀ n ≥ N, SitePatches μ
        (fun ω => hits (cells n ω) simplex (ball y (β/(n : ℝ)^(1/(δ : ℝ))))) a A v₀ J) :
    ∃ C > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : E, segment ℝ a b ⊆ Q →
      (∫ ω, ((hits (cells n ω) (fun v => interior (simplex v)) (segment ℝ a b)).card : ℝ)
        ∂sampleLaw μ n) ≤ C * (1 + dist a b * (n : ℝ)^(1/(δ : ℝ))) := by
  classical
  apply compact_segment_bound (sampleLaw μ) cells (fun _ _ => simplex) δ hQ
    (fun n y r => (ballMeas n y r).aestronglyMeasurable)
    (fun n a b => (segMeas n a b).aestronglyMeasurable)
  intro x hx
  obtain ⟨U, hU, β, hβ, a, ha, A, hA, v₀, hv₀, J, N, h⟩ := charts x hx
  obtain ⟨D, bound⟩ := window_count_sites_moment d J ha hA hv₀ (p := 1) zero_le_one
  refine ⟨U, hU, β, hβ, max 1 D, zero_lt_one.trans_le (le_max_left ..), max 1 N, ?_⟩
  intro y hy n hn
  let r := β/(n : ℝ)^(1/(δ : ℝ))
  have hn₁ : 0 < n := (le_max_left 1 N).trans hn
  have hnN : N ≤ n := (le_max_right 1 N).trans hn
  have res := bound μ n hn₁ (fun ω => hits (cells n ω) simplex (ball y r))
    (fun ω v hv => vertices n ω v (Finset.mem_filter.mp hv).1) (ballMeas n y r) (h y hy n hnN)
  simp only [Real.rpow_one] at res
  exact ⟨res.1, res.2.trans (le_max_right ..)⟩

theorem eLpNorm_segment_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cells : Ω → Finset ι) (region : Ω → ι → Set E)
    {a b : E} {Q : Set E} (hs : segment ℝ a b ⊆ Q) {r : ℝ} (hr : 0 < r)
    {C p : ℝ≥0∞} (hp : 1 ≤ p)
    (hmeas : AEStronglyMeasurable (fun ω =>
      ((hits (cells ω) (fun c => interior (region ω c)) (segment ℝ a b)).card : ℝ)) μ)
    (hloc : ∀ y ∈ Q, eLpNorm (fun ω => ((hits (cells ω) (region ω) (ball y r)).card : ℝ)) p μ ≤ C) :
    eLpNorm (fun ω => ((hits (cells ω) (fun c => interior (region ω c)) (segment ℝ a b)).card : ℝ))
      p μ ≤ ENNReal.ofReal (1 + dist a b / r) * C := by
  classical
  obtain ⟨k, q, hk, hq, hcover⟩ := segment_ball_cover a b hr
  let f := fun (i : Fin k) (ω : Ω) => ((hits (cells ω) (region ω) (ball (q i) r)).card : ℝ)
  have hk' : (k : ℝ≥0∞) ≤ ENNReal.ofReal (1 + dist a b / r) := by
    simpa using ENNReal.ofReal_le_ofReal hk
  calc
    _ ≤ eLpNorm (∑ i, f i) p μ := by
      apply eLpNorm_mono_ae_real hmeas
      apply Filter.Eventually.of_forall
      intro ω
      simp only [Finset.sum_apply, f, Real.norm_natCast]
      exact_mod_cast count_le_sum_of_cover (cells ω) (region ω) hcover
    _ ≤ ∑ i, eLpNorm (f i) p μ := eLpNorm_sum_le hp
    _ ≤ ∑ _ : Fin k, C := Finset.sum_le_sum (fun i _ => hloc _ (hs (hq i)))
    _ = (k : ℝ≥0∞)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hk' zero_le

def samplesIn {X : Type*} (V : Set X) (n : ℕ) : Set (Fin n → X) :=
  {ω | ∀ i, ω i ∈ V}

theorem measurableSet_samplesIn {X : Type*} [MeasurableSpace X] {V : Set X}
    (hV : MeasurableSet V) (n : ℕ) : MeasurableSet (samplesIn V n) := by
  change MeasurableSet {ω : Fin n → X | ∀ i, ω i ∈ V}
  rw [ofPred_forall]
  exact MeasurableSet.iInter (fun i => hV.preimage (measurable_pi_apply i))

theorem ae_samplesIn {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {V : Set X} (hV : μ Vᶜ = 0) (n : ℕ) : ∀ᵐ ω ∂sampleLaw μ n, ω ∈ samplesIn V n := by
  apply ae_all_iff.2
  intro i
  exact ae_iff.2 (Measure.pi_eval_preimage_null (fun _ : Fin n => μ) (i := i) hV)

noncomputable def cellsOnSamples {X ι : Type*} (V : Set X) {n : ℕ}
    (cells : (Fin n → X) → Finset ι) (ω : Fin n → X) : Finset ι := by
  classical
  exact if ω ∈ samplesIn V n then cells ω else ∅

theorem integral_cellsOnSamples {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {V : Set X} (hV : μ Vᶜ = 0)
    {n : ℕ} (cells : (Fin n → X) → Finset ι) (F : Finset ι → ℝ) :
    (∫ ω, F (cellsOnSamples V cells ω) ∂sampleLaw μ n) =
      ∫ ω, F (cells ω) ∂sampleLaw μ n := by
  apply integral_congr_ae
  filter_upwards [ae_samplesIn μ hV n] with ω hω
  simp [cellsOnSamples, hω]

def SitePatchesOn {X : Type*} [MeasurableSpace X] (μ : Measure X) (V : Set X) {n : ℕ}
    (cells : (Fin n → X) → Finset (Finset X)) (a A v₀ : ℝ) (J : ℕ) : Prop :=
  ∀ v : ℝ, 1 / (n : ℝ) ≤ v → v ≤ v₀ →
    ∃ j ≤ J, ∃ (P : Fin j → Set X) (R : Set X),
      (∀ i, MeasurableSet (P i) ∧ a * v ≤ μ.real (P i)) ∧ MeasurableSet R ∧
      μ.real R ≤ A * v ∧ ∀ ω ∈ samplesIn V n, (∀ i, ω ∉ missed n (P i)) →
        ∀ c ∈ cells ω, ∀ p ∈ c, p ∈ R

theorem sitePatchesOn_extend {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Set X}
    {n J : ℕ} {a A v₀ : ℝ} {cells : (Fin n → X) → Finset (Finset X)}
    (hp : SitePatchesOn μ V cells a A v₀ J) :
    SitePatches μ (cellsOnSamples V cells) a A v₀ J := by
  intro v hv hv₀
  obtain ⟨j, hj, P, R, hP, hR, hmass, hloc⟩ := hp v hv hv₀
  refine ⟨j, hj, P, R, hP, hR, hmass, ?_⟩
  intro ω hoccupied c hc
  by_cases hω : ω ∈ samplesIn V n
  · exact hloc ω hω hoccupied c (by simpa [cellsOnSamples, hω] using hc)
  · simp [cellsOnSamples, hω] at hc

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem hits_cellsOnSamples {ι : Type*} {n : ℕ} {V : Set E}
    (cells : (Fin n → E) → Finset ι) (region : ι → Set E) (D : Set E) (ω : Fin n → E) :
    hits (cellsOnSamples V cells ω) region D =
      cellsOnSamples V (fun η => hits (cells η) region D) ω := by
  by_cases hω : ω ∈ samplesIn V n <;> simp [cellsOnSamples, hω, hits]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem measurable_supported_count {ι : Type*} [MeasurableSpace E] {n : ℕ} {V : Set E}
    (hV : MeasurableSet V) (cells : (Fin n → E) → Finset ι) (region : ι → Set E) (D : Set E)
    (hm : Measurable (fun ω : samplesIn V n => ((hits (cells ω.1) region D).card : ℝ))) :
    Measurable fun ω => ((hits (cellsOnSamples V cells ω) region D).card : ℝ) := by
  apply measurable_of_restrict_of_restrict_compl (measurableSet_samplesIn hV n)
  · change Measurable (fun ω : samplesIn V n => ((hits (cellsOnSamples V cells ω.1) region D).card : ℝ))
    have heq (ω : samplesIn V n) : cellsOnSamples V cells ω.1 = cells ω.1 := by
      simp [cellsOnSamples, ω.2]
    simpa only [heq] using hm
  · let outside : Set (Fin n → E) := (samplesIn V n)ᶜ
    change Measurable (fun ω : outside => ((hits (cellsOnSamples V cells ω.1) region D).card : ℝ))
    have heq (ω : outside) : cellsOnSamples V cells ω.1 = ∅ := by
      have hω : ω.1 ∉ samplesIn V n := ω.2
      simp [cellsOnSamples, hω]
    simpa only [heq, hits, Finset.filter_empty, Finset.card_empty, Nat.cast_zero] using
      (measurable_const : Measurable (fun _ : outside => (0 : ℝ)))

theorem compact_walk_from_patches_on_support [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {V : Set E} (hVm : MeasurableSet V) (hV : μ Vᶜ = 0)
    (d δ : ℕ) (cells : (n : ℕ) → (Fin n → E) → Finset (Finset E))
    (vertices : ∀ n ω, ω ∈ samplesIn V n → ∀ v ∈ cells n ω,
      v.card = d+1 ∧ ∀ p ∈ v, p ∈ range ω)
    {Q : Set E} (hQ : IsCompact Q)
    (ballMeas : ∀ n y r, Measurable (fun ω : samplesIn V n =>
      ((hits (cells n ω.1) simplex (ball y r)).card : ℝ)))
    (segMeas : ∀ n a b, Measurable (fun ω : samplesIn V n =>
      ((hits (cells n ω.1) (fun v => interior (simplex v)) (segment ℝ a b)).card : ℝ)))
    (charts : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ β > (0 : ℝ), ∃ a > 0, ∃ A > 0, ∃ v₀ > 0,
      ∃ J N : ℕ, ∀ y ∈ U, ∀ n ≥ N, SitePatchesOn μ V
        (fun ω => hits (cells n ω) simplex (ball y (β/(n : ℝ)^(1/(δ : ℝ))))) a A v₀ J) :
    ∃ C > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : E, segment ℝ a b ⊆ Q →
      (∫ ω, ((hits (cells n ω) (fun v => interior (simplex v)) (segment ℝ a b)).card : ℝ)
        ∂sampleLaw μ n) ≤ C * (1 + dist a b * (n : ℝ)^(1/(δ : ℝ))) := by
  let extCells := fun n => cellsOnSamples V (cells n)
  have hverts : ∀ n ω, ∀ v ∈ extCells n ω, v.card = d+1 ∧ ∀ p ∈ v, p ∈ range ω := by
    intro n ω v hv
    by_cases hω : ω ∈ samplesIn V n
    · exact vertices n ω hω v (by simpa [extCells, cellsOnSamples, hω] using hv)
    · simp [extCells, cellsOnSamples, hω] at hv
  obtain ⟨C, hC, N, hbound⟩ := compact_walk_from_patches μ d δ extCells hverts hQ
    (fun n y r => measurable_supported_count hVm _ _ _ (ballMeas n y r))
    (fun n a b => measurable_supported_count hVm _ _ _ (segMeas n a b)) (by
      intro x hx
      obtain ⟨U, hU, β, hβ, a, ha, A, hA, v₀, hv₀, J, N, h⟩ := charts x hx
      refine ⟨U, hU, β, hβ, a, ha, A, hA, v₀, hv₀, J, N, ?_⟩
      intro y hy n hn
      simpa only [extCells, hits_cellsOnSamples] using sitePatchesOn_extend (h y hy n hn))
  refine ⟨C, hC, N, ?_⟩
  intro n hn a b hs
  have heq := integral_cellsOnSamples μ hV (cells n)
    (fun family => ((hits family (fun v => interior (simplex v)) (segment ℝ a b)).card : ℝ))
  exact heq ▸ hbound n hn a b hs

end Crossings.WindowWalk
