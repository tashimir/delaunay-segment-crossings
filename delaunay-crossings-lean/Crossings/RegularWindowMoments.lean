-- Finite-order moments on sampled regular windows, before fixing the law or a triangulation.
import Crossings.MixedWindowWalk
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
namespace Crossings.RegularWindowMoments
open Set Filter Metric MeasureTheory MeasureTheory.Measure SegmentCount WindowWalk Occupancy
open RegularTheorem SamplingLaw MeasurableSimplices RegularManifold RegularPatches
open scoped Topology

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

theorem window_count_on_support (d J : ℕ) {a A v₀ p : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hv : 0 < v₀) (hp : 1 ≤ p) :
    ∃ D > (0 : ℝ), ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      {V : Set X}, MeasurableSet V → μ Vᶜ = 0 → ∀ n : ℕ, 0 < n →
      ∀ cells : (Fin n → X) → Finset (Finset X),
      (∀ ω ∈ samplesIn V n, ∀ c ∈ cells ω, c.card = d+1 ∧ ∀ p ∈ c, p ∈ range ω) →
      Measurable (fun ω : samplesIn V n => ((cells ω.1).card : ℝ)) →
      SitePatchesOn μ V cells a A v₀ J →
      AEStronglyMeasurable (fun ω => ((cells ω).card : ℝ)) (sampleLaw μ n) ∧
      eLpNorm (fun ω => ((cells ω).card : ℝ)) (ENNReal.ofReal p) (sampleLaw μ n) ≤ ENNReal.ofReal D := by
  obtain ⟨D, hD⟩ := window_count_sites_moment d J ha hA hv (p := p) (zero_le_one.trans hp)
  refine ⟨max 1 (D ^ (1/p)), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro X m μ prob V hV hμ n hn cells hsites hm hpatch
  have hext : ∀ ω, ∀ c ∈ cellsOnSamples V cells ω,
      c.card = d+1 ∧ ∀ p ∈ c, p ∈ range ω := by
    intro ω c hc
    by_cases hω : ω ∈ samplesIn V n
    · exact hsites ω hω c (by simpa [cellsOnSamples, hω] using hc)
    · simp [cellsOnSamples, hω] at hc
  obtain ⟨hi, hb⟩ := hD μ n hn (cellsOnSamples V cells) hext
    (measurable_extended_card hV cells hm) (sitePatchesOn_extend hpatch)
  let f := fun ω => ((cellsOnSamples V cells ω).card : ℝ)
  let q := ENNReal.ofReal p
  have ep : 0 < p := zero_lt_one.trans_le hp
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr ep).ne'
  have qtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht : q.toReal=p := ENNReal.toReal_ofReal ep.le
  have mf : AEStronglyMeasurable f (sampleLaw μ n) := (measurable_extended_card hV cells hm).aestronglyMeasurable
  have eqn : ∀ ω, ‖f ω‖=f ω := fun ω => Real.norm_natCast _
  have mem : MemLp f q (sampleLaw μ n) := by
    apply (integrable_norm_rpow_iff mf hq qtop).mp
    simpa only [ht,eqn] using hi
  have same := ae_card_extended μ hμ cells
  refine ⟨mf.congr same, ?_⟩
  rw [←eLpNorm_congr_ae same, ←ofReal_lpNorm mem,lpNorm_eq_integral_norm_rpow_toReal hq qtop mf,ht]
  simp_rw [eqn,←one_div]
  exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg
    (Nat.cast_nonneg _) _) hb (by positivity : 0≤1/p)).trans (le_max_right ..))

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

def BallEstimate (V : Set E) (d δ : ℕ) (m M p : ℝ) (q : E) (β A : ℝ) (N : ℕ) : Prop :=
  ∀ (rule : Selection V d) (μ : Measure E) [IsProbabilityMeasure μ], OnSupport V δ μ m M →
    ∀ n ≥ N, let f := MixedWindowWalk.ballCount rule n q (β/(n:ℝ)^(1/(δ:ℝ)))
      AEStronglyMeasurable f (sampleLaw μ n) ∧ eLpNorm f (ENNReal.ofReal p) (sampleLaw μ n) ≤ ENNReal.ofReal A

def good (V : Set E) (d δ : ℕ) (m M p : ℝ) : Set E :=
  {x | ∃ U ∈ 𝓝 x, ∃ β > (0:ℝ), ∃ A > (0:ℝ), ∃ N : ℕ, ∀ q ∈ U, BallEstimate V d δ m M p q β A N}

omit [FiniteDimensional ℝ E] in
theorem isOpen_good (V : Set E) (d δ : ℕ) (m M p : ℝ) : IsOpen (good V d δ m M p) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hU,b,hb,A,hA,N,H⟩ := hx
  obtain ⟨O,hOU,ho,hxO⟩ := _root_.mem_nhds_iff.mp hU
  exact mem_of_superset (ho.mem_nhds hxO) fun y hy =>
    ⟨O,ho.mem_nhds hy,b,hb,A,hA,N,fun q hq => H q (hOU hq)⟩

omit [FiniteDimensional ℝ E] in

theorem of_uniform_window {V U : Set E} {d δ : ℕ} {m M p β A : ℝ} (ho : IsOpen U)
    (hβ : 0 < β) (hA : 0 < A)
    (H : ∀ (rule : Selection V d) (μ : Measure E) [IsProbabilityMeasure μ],
      OnSupport V δ μ m M → ∀ n : ℕ, 0 < n → ∀ q ∈ U,
      let f := MixedWindowWalk.ballCount rule n q (β/(n:ℝ)^(1/(δ:ℝ)))
      AEStronglyMeasurable f (sampleLaw μ n) ∧ eLpNorm f (ENNReal.ofReal p) (sampleLaw μ n) ≤ ENNReal.ofReal A) :
    U ⊆ good V d δ m M p := by
  intro x hx
  exact ⟨U,ho.mem_nhds hx,β,hβ,A,hA,1,fun q hq rule μ _ hμ n hn => H rule μ hμ n hn q hq⟩

theorem regular_subset_good {V : Set E} [Nonempty V] {ι : Type*} (atlas : EmbeddedAtlas D V ι)
    (hV : IsCompact V) (hδ : 0 < Module.finrank ℝ D) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) {p : ℝ} (hp : 1 ≤ p) :
    regular atlas ⊆ good V (Module.finrank ℝ E) (Module.finrank ℝ D) m M p := by
  classical
  intro x hx
  obtain ⟨r,hr,hreg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_regular atlas hV).mem_nhds hx)
  let Q := closedBall x r
  obtain ⟨b,windows⟩ := IntrinsicWindows.regular_windows atlas hV (isCompact_closedBall x r) hreg hδ hm hM
  obtain ⟨R,hR⟩ := hV.isBounded.exists_norm_le
  have diam (p : E) (hp : p ∈ V) (y : E) (hy : y ∈ V) : dist p y ≤ R+R :=
    (dist_le_norm_add_norm p y).trans (add_le_add (hR p hp) (hR y hy))
  obtain ⟨v₀,hv₀,patch⟩ := exists_regular_site_patches b.radius_pos b.gapCoefficient_nonneg
    b.curvature_pos b.minCoefficient_nonneg b.exclusion_pos b.scale_pos b.massUpper_pos.le
    diam (Module.finrank ℝ D) b.count hδ b.massLower
  obtain ⟨A,hA,moment⟩ := window_count_on_support (Module.finrank ℝ E) b.count
    b.massLower_pos (mul_pos (Nat.cast_pos.mpr b.count_pos) b.massUpper_pos) hv₀ hp
  refine ⟨Q,closedBall_mem_nhds _ hr,b.radius/2,half_pos b.radius_pos,A,hA,1,?_⟩
  intro y hy rule μ _ hμ n hn
  obtain ⟨ν,hprob,heq,law⟩ := exists_intrinsic_law hV.isClosed.measurableSet μ hμ
  have := hprob
  have mb := (measurable_ball_and_segment_counts (fun I : Finset (Fin n) => I)
    (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)).1
  refine moment μ hV.isClosed.measurableSet hμ.1 n hn _ ?_ (mb y _) ?_
  · intro ω hω s hs
    have hv := (Finset.mem_filter.mp hs).1
    obtain ⟨_,_,_,_,ht⟩ := rule.emptySpheres n ω hω s hv
    exact ⟨rule.size n ω hω s hv,fun p hp => (ht hp).1⟩
  · refine patch y μ ?_ n hn _ (rule.emptySpheres n)
    intro t ht
    obtain ⟨j,k,hjk,g,hg⟩ := windows y hy t ht
    exact ⟨j,k,hjk,g,heq ▸ hg ν law⟩

end Crossings.RegularWindowMoments
