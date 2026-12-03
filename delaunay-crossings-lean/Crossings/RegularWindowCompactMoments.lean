-- Minkowski's inequality for a compact segment covered by regular and interface windows.
import Crossings.RegularWindowMoments

noncomputable section
namespace Crossings.RegularWindowCompactMoments
open Set Filter Metric MeasureTheory MeasureTheory.Measure SegmentCount WindowWalk Occupancy
open RegularTheorem SamplingLaw MeasurableSimplices RegularManifold RegularPatches RegularWindowMoments
open MixedWindowWalk (ballCount)
open scoped Topology ENNReal

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem ambient_meas {V : Set E} (hV : MeasurableSet V) (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : μ Vᶜ = 0) {n : ℕ} {f : (Fin n → E) → ℝ}
    (hf : Measurable (fun ω : samplesIn V n => f ω.val)) : AEStronglyMeasurable f (sampleLaw μ n) := by
  have h := (aemeasurable_restrict_of_measurable_subtype (f:=f) (μ:=sampleLaw μ n)
    (measurableSet_samplesIn hV n) hf).aestronglyMeasurable
  rwa [restrict_eq_self_of_ae_mem (ae_samplesIn μ hμ n)] at h

private theorem shrink {V : Set E} (hV : MeasurableSet V) {d δ : ℕ} {m M p : ℝ} (y : E)
    {b b' A A' : ℝ} {N N' : ℕ} (_ : 0 < b') (hb : b' ≤ b) (hA : A ≤ A') (hN : N ≤ N')
    (h : BallEstimate V d δ m M p y b A N) : BallEstimate V d δ m M p y b' A' N' := by
  classical
  intro rule μ _ hμ n hn
  obtain ⟨hint,H⟩ := h rule μ hμ n (hN.trans hn)
  have hm := (measurable_ball_and_segment_counts (fun I : Finset (Fin n) => I)
    (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)).1
  let sc := (n:ℝ)^(1/(δ:ℝ))
  have hsc : 0 ≤ sc := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have inc : ball y (b'/sc) ⊆ ball y (b/sc) := ball_subset_ball (div_le_div_of_nonneg_right hb hsc)
  have le (ω) : ballCount rule n y (b'/sc) ω ≤ ballCount rule n y (b/sc) ω := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hin,p,hc,hp⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hin,p,hc,inc hp⟩
  have sm : AEStronglyMeasurable (ballCount rule n y (b'/sc)) (sampleLaw μ n) := ambient_meas hV μ hμ.1 (hm y (b'/sc))
  refine ⟨sm,(eLpNorm_mono_ae_real sm (Filter.Eventually.of_forall fun ω => ?_)).trans
    (H.trans (ENNReal.ofReal_le_ofReal hA))⟩
  simpa [ballCount,sc] using le ω

theorem compact_estimate {V Q : Set E} {d δ : ℕ} {m M p : ℝ}
    (hp : 1≤p) (hV : MeasurableSet V) (hQ : IsCompact Q) (hgood : Q ⊆ good V d δ m M p) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V d) (μ : Measure E) [IsProbabilityMeasure μ],
      OnSupport V δ μ m M → ∀ n ≥ N, ∀ a b : E, segment ℝ a b ⊆ Q →
      eLpNorm (fun ω => ((hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ)) (ENNReal.ofReal p) (sampleLaw μ n) ≤ ENNReal.ofReal (C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ)))) := by
  obtain ⟨β,hβ,A,hA,N,H⟩ := CompactWalk.uniform_parameters hQ (BallEstimate V d δ m M p)
    (shrink hV) hgood
  let K := max 1 (1/β)
  have hK : 1 ≤ K := le_max_left ..
  have hr : 1/β ≤ K := le_max_right ..
  refine ⟨A*K,mul_pos hA (zero_lt_one.trans_le hK),max 1 N,?_⟩
  intro rule μ _ hμ n hn a b hs
  let sc := (n:ℝ)^(1/(δ:ℝ))
  have hnp : 0 < n := (le_max_left 1 N).trans hn
  have hsc : 0 < sc := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnp) _
  have hlocal q hq := H q hq rule μ hμ n ((le_max_right 1 N).trans hn)
  have ms := (measurable_ball_and_segment_counts (fun I : Finset (Fin n) => I)
    (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)).2
  have hp' : (1:ℝ≥0∞)≤ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have walk := eLpNorm_segment_le (sampleLaw μ n) (rule.cells n) (fun _ => simplex) hs
    (div_pos hβ hsc) hp' (ambient_meas hV μ hμ.1 (ms a b))
    (fun q hq => (hlocal q hq).2)
  apply walk.trans
  rw [← ENNReal.ofReal_mul (by positivity : 0≤1+dist a b/(β/sc))]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1+dist a b/(β/sc))*A = A*(1+(dist a b*sc)*(1/β)) := by rw [div_div_eq_mul_div]; ring
    _ ≤ A*(K+(dist a b*sc)*K) := mul_le_mul_of_nonneg_left
      (add_le_add hK (mul_le_mul_of_nonneg_left hr (mul_nonneg dist_nonneg hsc.le))) hA.le
    _ = _ := by change _ = A*K*(1+dist a b*sc); ring

end Crossings.RegularWindowCompactMoments
