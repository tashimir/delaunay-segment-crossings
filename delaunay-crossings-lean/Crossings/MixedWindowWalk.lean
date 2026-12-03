-- Local estimates may use regular windows on one part of a segment and ordinary two-sided windows on another.
import Crossings.RegularTheorem
import Crossings.InterfaceWindow

noncomputable section

namespace Crossings.MixedWindowWalk

open Set Filter Metric MeasureTheory MeasureTheory.Measure Crossings.SegmentCount Crossings.WindowWalk Crossings.Occupancy
open Crossings.RegularTheorem Crossings.SamplingLaw Crossings.MeasurableSimplices
open Crossings.RegularManifold Crossings.RegularPatches
open scoped Topology

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

def ballCount {V : Set E} {d : ℕ} (rule : Selection V d) (n : ℕ) (q : E) (r : ℝ) (ω : Fin n → E) : ℝ :=
  (hits (rule.cells n ω) simplex (ball q r)).card

def BallEstimate (V : Set E) (d δ : ℕ) (m M : ℝ) (q : E) (β A : ℝ) (N : ℕ) : Prop :=
  ∀ (rule : Selection V d) (μ : Measure E) [IsProbabilityMeasure μ], OnSupport V δ μ m M →
    ∀ n ≥ N, let f := ballCount rule n q (β/(n:ℝ)^(1/(δ:ℝ)))
      Integrable f (sampleLaw μ n) ∧ (∫ ω, f ω ∂sampleLaw μ n) ≤ A

def good (V : Set E) (d δ : ℕ) (m M : ℝ) : Set E :=
  {x | ∃ U ∈ 𝓝 x, ∃ β > (0:ℝ), ∃ A > (0:ℝ), ∃ N : ℕ, ∀ q ∈ U, BallEstimate V d δ m M q β A N}

omit [FiniteDimensional ℝ E] in
theorem isOpen_good (V : Set E) (d δ : ℕ) (m M : ℝ) : IsOpen (good V d δ m M) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hU,b,hb,A,hA,N,H⟩ := hx
  obtain ⟨O,hOU,ho,hxO⟩ := _root_.mem_nhds_iff.mp hU
  exact mem_of_superset (ho.mem_nhds hxO) fun y hy =>
    ⟨O,ho.mem_nhds hy,b,hb,A,hA,N,fun q hq => H q (hOU hq)⟩

omit [FiniteDimensional ℝ E] in

theorem of_uniform_window {V U : Set E} {d δ : ℕ} {m M β A : ℝ} (ho : IsOpen U)
    (hβ : 0 < β) (hA : 0 < A)
    (H : ∀ (rule : Selection V d) (μ : Measure E) [IsProbabilityMeasure μ],
      OnSupport V δ μ m M → ∀ n : ℕ, 0 < n → ∀ q ∈ U,
      let f := ballCount rule n q (β/(n:ℝ)^(1/(δ:ℝ)))
      Integrable f (sampleLaw μ n) ∧ (∫ ω, f ω ∂sampleLaw μ n) ≤ A) :
    U ⊆ good V d δ m M := by
  intro x hx
  exact ⟨U,ho.mem_nhds hx,β,hβ,A,hA,1,fun q hq rule μ _ hμ n hn => H rule μ hμ n hn q hq⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem ambient_meas {V : Set E} (hV : MeasurableSet V) (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : μ Vᶜ = 0) {n : ℕ} {f : (Fin n → E) → ℝ}
    (hf : Measurable (fun ω : samplesIn V n => f ω.val)) : AEStronglyMeasurable f (sampleLaw μ n) := by
  have h := (aemeasurable_restrict_of_measurable_subtype (f:=f) (μ:=sampleLaw μ n)
    (measurableSet_samplesIn hV n) hf).aestronglyMeasurable
  rwa [restrict_eq_self_of_ae_mem (ae_samplesIn μ hμ n)] at h

private theorem shrink {V : Set E} (hV : MeasurableSet V) {d δ : ℕ} {m M : ℝ} (y : E)
    {b b' A A' : ℝ} {N N' : ℕ} (_ : 0 < b') (hb : b' ≤ b) (hA : A ≤ A') (hN : N ≤ N')
    (h : BallEstimate V d δ m M y b A N) : BallEstimate V d δ m M y b' A' N' := by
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
  have hsmall : Integrable (ballCount rule n y (b'/sc)) (sampleLaw μ n) := hint.mono' (ambient_meas hV μ hμ.1 (hm y (b'/sc)))
    (Filter.Eventually.of_forall (fun ω => by simpa [ballCount,sc] using le ω))
  exact ⟨hsmall,(integral_mono hsmall hint le).trans (H.trans hA)⟩

theorem compact_estimate {V Q : Set E} {d δ : ℕ} {m M : ℝ}
    (hV : MeasurableSet V) (hQ : IsCompact Q) (hgood : Q ⊆ good V d δ m M) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V d) (μ : Measure E) [IsProbabilityMeasure μ],
      OnSupport V δ μ m M → ∀ n ≥ N, ∀ a b : E, segment ℝ a b ⊆ Q →
      expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ))) := by
  obtain ⟨β,hβ,A,hA,N,H⟩ := CompactWalk.uniform_parameters hQ (BallEstimate V d δ m M)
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
  have walk := integral_segmentCount_le (sampleLaw μ n) (rule.cells n) (fun _ => simplex) hs
    (div_pos hβ hsc) hA.le (ambient_meas hV μ hμ.1 (ms a b))
    (fun q hq => (hlocal q hq).1) (fun q hq => (hlocal q hq).2)
  calc
    expected rule μ n a b ≤ (1+dist a b/(β/sc))*A := walk
    _ = A*(1+(dist a b*sc)*(1/β)) := by rw [div_div_eq_mul_div]; ring
    _ ≤ A*(K+(dist a b*sc)*K) := mul_le_mul_of_nonneg_left
      (add_le_add hK (mul_le_mul_of_nonneg_left hr (mul_nonneg dist_nonneg hsc.le))) hA.le
    _ = _ := by change _ = A*K*(1+dist a b*sc); ring

theorem ae_segment_estimate {k δ : ℕ} {d : ℕ} {m M : ℝ} {V U : Set (AvoidanceSpace k)}
    (hV : MeasurableSet V) (hU : IsOpen U) (hc : Convex ℝ U)
    (hnull : μH[(k:ℝ)] (U \ good V d δ m M) = 0) :
    ∀ᵐ p : AvoidanceSpace k × AvoidanceSpace k ∂(volume.prod volume), p.1 ∈ U → p.2 ∈ U →
      ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V d) (μ : Measure (AvoidanceSpace k))
      [IsProbabilityMeasure μ], OnSupport V δ μ m M → ∀ n ≥ N,
        expected rule μ n p.1 p.2 ≤ C*(1+dist p.1 p.2*(n:ℝ)^(1/(δ:ℝ))) := by
  filter_upwards [ae_segment_subset_of_hausdorff_null hU hc (isOpen_good V d δ m M) hnull] with p hp
  intro h1 h2
  have hseg : IsCompact (segment ℝ p.1 p.2) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨C,hC,N,H⟩ := compact_estimate hV hseg (hp h1 h2)
  exact ⟨C,hC,N,fun rule μ _ hμ n hn => H rule μ hμ n hn p.1 p.2 Subset.rfl⟩

theorem regular_subset_good {V : Set E} [Nonempty V] {ι : Type*} (atlas : EmbeddedAtlas D V ι)
    (hV : IsCompact V) (hδ : 0 < Module.finrank ℝ D) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    regular atlas ⊆ good V (Module.finrank ℝ E) (Module.finrank ℝ D) m M := by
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
  obtain ⟨A,hA,moment⟩ := UniformWalk.window_count_on_support (Module.finrank ℝ E) b.count
    b.massLower_pos (mul_pos (Nat.cast_pos.mpr b.count_pos) b.massUpper_pos) hv₀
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

end Crossings.MixedWindowWalk
