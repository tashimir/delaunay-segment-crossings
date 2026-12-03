-- Almost every interior segment avoids a set of zero Hausdorff measure.
import Crossings.SegmentAvoidance
import Crossings.HausdorffBallCover

noncomputable section

namespace Crossings

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem badDisplacements_mono {s t : Set V} (h : s ⊆ t) :
    badDisplacements s ⊆ badDisplacements t :=
  fun _ ⟨u, hu⟩ => ⟨u, h hu⟩

theorem isOpen_badDisplacements {obstacle : Set V} (ho : IsOpen obstacle) :
    IsOpen (badDisplacements obstacle) := by
  let f : (V × V) × unitInterval → V := fun p => p.1.1 + (p.2 : ℝ) • p.1.2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hset : badDisplacements obstacle = Prod.fst '' (f ⁻¹' obstacle) := by
    ext p
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨(p, t), ht, rfl⟩
    · rintro ⟨⟨p, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
  rw [hset]
  exact isOpenMap_fst _ (ho.preimage hf)

theorem badEndpoints_eq_preimage (obstacle : Set V) :
    badEndpoints obstacle =
      (fun z : V × V => (z.1, -z.1 + z.2)) ⁻¹' badDisplacements obstacle := by
  ext p
  simp only [badEndpoints, badDisplacements, mem_ofPred_eq, mem_preimage, neg_add_eq_sub]

end General

theorem eq_empty_of_hausdorffMeasure_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set X} (h : μH[0] S = 0) : S = ∅ := by
  by_contra hne
  have h1 := one_le_hausdorffMeasure_zero_of_nonempty (nonempty_iff_ne_empty.mpr hne)
  rw [h] at h1
  exact absurd h1 (by norm_num)

variable {k : ℕ}

theorem tube_subset_iUnion_ball (x v : AvoidanceSpace k) {r : ℝ} {N : ℕ} (hN : 0 < N)
    (hv : ‖v‖ ≤ N * r) :
    {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ ball x r} ⊆
      ⋃ j ∈ Finset.range (N + 1), ball (x - ((j : ℝ) / N) • v) (2 * r) := by
  rintro a ⟨t, ht⟩
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊(t : ℝ) * N⌋₊ := ⟨_, rfl⟩
  have hj1 : (j : ℝ) ≤ t * N := hj ▸ Nat.floor_le (by positivity)
  have hj2 : (t : ℝ) * N < j + 1 := hj ▸ Nat.lt_floor_add_one _
  have hjN : j ≤ N := hj ▸ Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) ht1)
  have hd0 : 0 ≤ (t : ℝ) - j / N := by
    rw [sub_nonneg, div_le_iff₀ hNr]
    exact hj1
  have hd1 : (t : ℝ) - j / N ≤ 1 / N := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNr]
    linarith
  refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjN), ?_⟩
  rw [mem_ball, dist_eq_norm] at ht ⊢
  have key : a - (x - ((j : ℝ) / N) • v) = (a + (t : ℝ) • v - x) - ((t : ℝ) - j / N) • v := by
    rw [sub_smul]
    abel
  rw [key]
  have hsmall : ‖((t : ℝ) - j / N) • v‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd0]
    calc ((t : ℝ) - j / N) * ‖v‖ ≤ 1 / N * (N * r) :=
          mul_le_mul hd1 hv (norm_nonneg v) (by positivity)
      _ = r := by rw [one_div, inv_mul_cancel_left₀ hNr.ne']
  calc ‖(a + (t : ℝ) • v - x) - ((t : ℝ) - j / N) • v‖
      ≤ ‖a + (t : ℝ) • v - x‖ + ‖((t : ℝ) - j / N) • v‖ := norm_sub_le _ _
    _ < r + r := add_lt_add_of_lt_of_le ht hsmall
    _ = 2 * r := by ring

theorem volume_tube_ball_le (x v : AvoidanceSpace k) {r : ℝ} (hr : 0 < r) :
    volume {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ ball x r} ≤
      ENNReal.ofReal (‖v‖ / r + 3) * volume (ball (0 : AvoidanceSpace k) (2 * r)) := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈‖v‖ / r⌉₊ + 1 := ⟨_, rfl⟩
  have hN : 0 < N := hNdef ▸ Nat.succ_pos _
  have hceil : ‖v‖ / r ≤ ⌈‖v‖ / r⌉₊ := Nat.le_ceil _
  have hceil' : (⌈‖v‖ / r⌉₊ : ℝ) < ‖v‖ / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNcast : (N : ℝ) = ⌈‖v‖ / r⌉₊ + 1 := by rw [hNdef, Nat.cast_add, Nat.cast_one]
  have hv : ‖v‖ ≤ N * r := by
    have h1 : ‖v‖ / r ≤ N := by rw [hNcast]; linarith
    rwa [div_le_iff₀ hr] at h1
  calc volume {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ ball x r}
      ≤ volume (⋃ j ∈ Finset.range (N + 1), ball (x - ((j : ℝ) / N) • v) (2 * r)) :=
        measure_mono (tube_subset_iUnion_ball x v hN hv)
    _ ≤ ∑ j ∈ Finset.range (N + 1), volume (ball (x - ((j : ℝ) / N) • v) (2 * r)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _j ∈ Finset.range (N + 1), volume (ball (0 : AvoidanceSpace k) (2 * r)) :=
        Finset.sum_congr rfl fun _ _ => addHaar_ball_center volume _ _
    _ = ((N + 1 : ℕ) : ℝ≥0∞) * volume (ball (0 : AvoidanceSpace k) (2 * r)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (‖v‖ / r + 3) * volume (ball (0 : AvoidanceSpace k) (2 * r)) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        apply ENNReal.ofReal_le_ofReal
        push_cast
        linarith

theorem volume_tube_ball_le_pow (x v : AvoidanceSpace k) {r D : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hv : ‖v‖ ≤ D) :
    volume {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ ball x r} ≤
      ENNReal.ofReal (2 ^ (k + 1) * (D + 3) * r ^ k) * volume (ball (0 : AvoidanceSpace k) 1) := by
  have hfin : Module.finrank ℝ (AvoidanceSpace k) = k + 1 := by simp [AvoidanceSpace]
  have hball : volume (ball (0 : AvoidanceSpace k) (2 * r)) =
      ENNReal.ofReal ((2 * r) ^ (k + 1)) * volume (ball (0 : AvoidanceSpace k) 1) := by
    rw [addHaar_ball_of_pos volume _ (by positivity : (0 : ℝ) < 2 * r), hfin]
  have hnn : (0 : ℝ) ≤ ‖v‖ / r + 3 := by positivity
  have e1 : (‖v‖ / r + 3) * r = ‖v‖ + 3 * r := by
    rw [add_mul, div_mul_cancel₀ _ hr.ne']
  have e2 : (‖v‖ / r + 3) * (2 * r) ^ (k + 1) = 2 ^ (k + 1) * r ^ k * ((‖v‖ / r + 3) * r) := by
    ring
  have hreal : (‖v‖ / r + 3) * (2 * r) ^ (k + 1) ≤ 2 ^ (k + 1) * (D + 3) * r ^ k := by
    rw [e2, e1]
    have h3 : ‖v‖ + 3 * r ≤ D + 3 := by linarith
    calc 2 ^ (k + 1) * r ^ k * (‖v‖ + 3 * r) ≤ 2 ^ (k + 1) * r ^ k * (D + 3) := by gcongr
      _ = 2 ^ (k + 1) * (D + 3) * r ^ k := by ring
  calc volume {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ ball x r}
      ≤ ENNReal.ofReal (‖v‖ / r + 3) * volume (ball (0 : AvoidanceSpace k) (2 * r)) :=
        volume_tube_ball_le x v hr
    _ = ENNReal.ofReal ((‖v‖ / r + 3) * (2 * r) ^ (k + 1)) *
          volume (ball (0 : AvoidanceSpace k) 1) := by
        rw [hball, ← mul_assoc, ENNReal.ofReal_mul hnn]
    _ ≤ ENNReal.ofReal (2 ^ (k + 1) * (D + 3) * r ^ k) *
          volume (ball (0 : AvoidanceSpace k) 1) := by
        gcongr

theorem volume_tube_iUnion_ball_le (c : ℕ → AvoidanceSpace k) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hr1 : ∀ i, r i ≤ 1) (hsum : Summable fun i => r i ^ k) {v : AvoidanceSpace k} {D : ℝ}
    (hv : ‖v‖ ≤ D) :
    volume {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ ⋃ i, ball (c i) (r i)} ≤
      ENNReal.ofReal (2 ^ (k + 1) * (D + 3) * ∑' i, r i ^ k) *
        volume (ball (0 : AvoidanceSpace k) 1) := by
  have hD : 0 ≤ D + 3 := by linarith [norm_nonneg v]
  have hC : (0 : ℝ) ≤ 2 ^ (k + 1) * (D + 3) := mul_nonneg (by positivity) hD
  have hsub : {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ ⋃ i, ball (c i) (r i)} ⊆
      ⋃ i, {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ ball (c i) (r i)} := by
    rintro a ⟨t, ht⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨i, t, hi⟩
  calc volume {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ ⋃ i, ball (c i) (r i)}
      ≤ volume (⋃ i, {a : AvoidanceSpace k |
          ∃ t : unitInterval, a + (t : ℝ) • v ∈ ball (c i) (r i)}) := measure_mono hsub
    _ ≤ ∑' i, volume {a : AvoidanceSpace k |
          ∃ t : unitInterval, a + (t : ℝ) • v ∈ ball (c i) (r i)} := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (2 ^ (k + 1) * (D + 3) * r i ^ k) *
          volume (ball (0 : AvoidanceSpace k) 1) :=
        ENNReal.tsum_le_tsum fun i => volume_tube_ball_le_pow (c i) v (hr i) (hr1 i) hv
    _ = ENNReal.ofReal (∑' i, 2 ^ (k + 1) * (D + 3) * r i ^ k) *
          volume (ball (0 : AvoidanceSpace k) 1) := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
          (fun i => mul_nonneg hC (pow_nonneg (hr i).le k)) (hsum.mul_left _)]
    _ = ENNReal.ofReal (2 ^ (k + 1) * (D + 3) * ∑' i, r i ^ k) *
          volume (ball (0 : AvoidanceSpace k) 1) := by
        rw [tsum_mul_left]

theorem prod_bounded_badDisplacements_le {U : Set (AvoidanceSpace k)} (hU : IsOpen U) (D : ℝ)
    (M : ℝ≥0∞) (hM : ∀ v : AvoidanceSpace k, ‖v‖ ≤ D →
      volume {a : AvoidanceSpace k | ∃ t : unitInterval, a + (t : ℝ) • v ∈ U} ≤ M) :
    (volume.prod volume) ({p : AvoidanceSpace k × AvoidanceSpace k | ‖p.2‖ ≤ D} ∩
        badDisplacements U) ≤ M * volume (closedBall (0 : AvoidanceSpace k) D) := by
  have hmeas : MeasurableSet ({p : AvoidanceSpace k × AvoidanceSpace k | ‖p.2‖ ≤ D} ∩
      badDisplacements U) :=
    (isClosed_le (continuous_norm.comp continuous_snd) continuous_const).measurableSet.inter
      (isOpen_badDisplacements hU).measurableSet
  rw [Measure.prod_apply_symm hmeas, ← lintegral_indicator_const measurableSet_closedBall M]
  apply lintegral_mono
  intro v
  by_cases hv : ‖v‖ ≤ D
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hv)]
    refine le_trans (measure_mono ?_) (hM v hv)
    rintro a ⟨-, ha⟩
    exact ha
  · have h0 : volume ((fun a : AvoidanceSpace k => (a, v)) ⁻¹'
        ({p : AvoidanceSpace k × AvoidanceSpace k | ‖p.2‖ ≤ D} ∩ badDisplacements U)) = 0 :=
      measure_mono_null (fun a ha => absurd ha.1 hv) measure_empty
    exact h0.le.trans zero_le

theorem prod_bounded_badDisplacements_null (hk : 0 < k) {obstacle : Set (AvoidanceSpace k)}
    (hzero : μH[(k : ℝ)] obstacle = 0) {D : ℝ} (hD : 0 ≤ D) :
    (volume.prod volume) ({p : AvoidanceSpace k × AvoidanceSpace k | ‖p.2‖ ≤ D} ∩
        badDisplacements obstacle) = 0 := by
  have hC : (0 : ℝ) ≤ 2 ^ (k + 1) * (D + 3) := by positivity
  have hB : volume (ball (0 : AvoidanceSpace k) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hcB : volume (closedBall (0 : AvoidanceSpace k) D) ≠ ∞ := measure_closedBall_lt_top.ne
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (volume.prod volume) ({p : AvoidanceSpace k × AvoidanceSpace k | ‖p.2‖ ≤ D} ∩
        badDisplacements obstacle) ≤
      ENNReal.ofReal (2 ^ (k + 1) * (D + 3) * ε) * volume (ball (0 : AvoidanceSpace k) 1) *
        volume (closedBall (0 : AvoidanceSpace k) D) := by
    intro ε hε hε1
    obtain ⟨c, r, hr, hcov, hsum, hlt⟩ := HausdorffBallCover.open_balls hk hzero hε
    have hr1 : ∀ i, r i ≤ 1 := by
      intro i
      have h1 : r i ^ k ≤ ∑' j, r j ^ k := hsum.le_tsum i fun j _ => pow_nonneg (hr j).le k
      exact ((pow_lt_one_iff_of_nonneg (hr i).le hk.ne').mp (by linarith)).le
    calc (volume.prod volume) ({p : AvoidanceSpace k × AvoidanceSpace k | ‖p.2‖ ≤ D} ∩
          badDisplacements obstacle)
        ≤ (volume.prod volume) ({p : AvoidanceSpace k × AvoidanceSpace k | ‖p.2‖ ≤ D} ∩
          badDisplacements (⋃ i, ball (c i) (r i))) :=
          measure_mono (inter_subset_inter_right _ (badDisplacements_mono hcov))
      _ ≤ ENNReal.ofReal (2 ^ (k + 1) * (D + 3) * ∑' i, r i ^ k) *
            volume (ball (0 : AvoidanceSpace k) 1) *
            volume (closedBall (0 : AvoidanceSpace k) D) :=
          prod_bounded_badDisplacements_le (isOpen_iUnion fun i => isOpen_ball) D _
            fun v hv => volume_tube_iUnion_ball_le c r hr hr1 hsum hv
      _ ≤ ENNReal.ofReal (2 ^ (k + 1) * (D + 3) * ε) * volume (ball (0 : AvoidanceSpace k) 1) *
            volume (closedBall (0 : AvoidanceSpace k) D) := by
          gcongr
  have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 ^ (k + 1) * (D + 3) * ε) *
      volume (ball (0 : AvoidanceSpace k) 1) * volume (closedBall (0 : AvoidanceSpace k) D))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => 2 ^ (k + 1) * (D + 3) * ε) (𝓝[>] 0)
        (𝓝 (2 ^ (k + 1) * (D + 3) * 0)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hB)) (Or.inr hcB)
    simpa using h2
  refine le_antisymm (ge_of_tendsto htend ?_) zero_le
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact hbound ε hε.1 hε.2.le

theorem badDisplacements_null_of_hausdorff_null_arbitrary (obstacle : Set (AvoidanceSpace k))
    (hzero : μH[(k : ℝ)] obstacle = 0) :
    (volume.prod volume) (badDisplacements obstacle) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero] at hzero
    rw [eq_empty_of_hausdorffMeasure_zero hzero]
    refine measure_mono_null ?_ measure_empty
    rintro p ⟨t, ht⟩
    simp at ht
  · have hsub : badDisplacements obstacle ⊆ ⋃ n : ℕ,
        ({p : AvoidanceSpace k × AvoidanceSpace k | ‖p.2‖ ≤ n} ∩ badDisplacements obstacle) :=
      fun p hp => mem_iUnion.mpr ⟨⌈‖p.2‖⌉₊, mem_inter (Nat.le_ceil ‖p.2‖) hp⟩
    exact measure_mono_null hsub (measure_iUnion_null fun n =>
      prod_bounded_badDisplacements_null hk hzero (Nat.cast_nonneg n))

theorem badEndpoints_null_of_hausdorff_null_arbitrary (obstacle : Set (AvoidanceSpace k))
    (hzero : μH[(k : ℝ)] obstacle = 0) :
    (volume.prod volume) (badEndpoints obstacle) = 0 := by
  rw [badEndpoints_eq_preimage]
  exact le_antisymm (((measurePreserving_prod_neg_add volume volume).measure_preimage_le _).trans
    (badDisplacements_null_of_hausdorff_null_arbitrary obstacle hzero).le) zero_le

namespace SoCG

theorem segment_meets_null {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hnull : μH[((d - 1 : ℕ) : ℝ)] E = 0) :
    (volume.prod volume) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      (segment ℝ p.1 p.2 ∩ E).Nonempty} = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.zero_sub, Nat.cast_zero] at hnull
    rw [eq_empty_of_hausdorffMeasure_zero hnull]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hnull
    refine measure_mono_null ?_ (badEndpoints_null_of_hausdorff_null_arbitrary (k := k) E hnull)
    rintro ⟨a, b⟩ ⟨q, hq, hqE⟩
    rw [segment_eq_image'] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact ⟨⟨t, ht⟩, hqE⟩

theorem segment_avoidance {d : ℕ} (_hd : 2 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (_hK : IsCompact K) (_hconv : Convex ℝ K) {E : Set (EuclideanSpace ℝ (Fin d))}
    (_hE : E ⊆ interior K) (hnull : μH[((d - 1 : ℕ) : ℝ)] E = 0) :
    (volume.prod volume) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ interior K ∧ p.2 ∈ interior K ∧ (segment ℝ p.1 p.2 ∩ E).Nonempty} = 0 :=
  measure_mono_null (fun _ hp => hp.2.2) (segment_meets_null hnull)

theorem ae_segment_avoids {d : ℕ} (hd : 2 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hconv : Convex ℝ K) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ interior K) (hnull : μH[((d - 1 : ℕ) : ℝ)] E = 0) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(volume.prod volume),
      p.1 ∈ interior K → p.2 ∈ interior K → segment ℝ p.1 p.2 ∩ E = ∅ := by
  have h := segment_avoidance hd hK hconv hE hnull
  rw [measure_eq_zero_iff_ae_notMem] at h
  filter_upwards [h] with p hp h1 h2
  by_contra hne
  exact hp ⟨h1, h2, nonempty_iff_ne_empty.mpr hne⟩

theorem ae_segment_subset_of_null_diff {d : ℕ} (hd : 2 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hconv : Convex ℝ K) {R : Set (EuclideanSpace ℝ (Fin d))}
    (hnull : μH[((d - 1 : ℕ) : ℝ)] (interior K \ R) = 0) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(volume.prod volume),
      p.1 ∈ interior K → p.2 ∈ interior K → segment ℝ p.1 p.2 ⊆ R := by
  filter_upwards [ae_segment_avoids hd hK hconv sdiff_subset hnull] with p hp h1 h2 q hq
  by_contra hqR
  have hqK : q ∈ interior K := hconv.interior.segment_subset h1 h2 hq
  simpa using (hp h1 h2).subset ⟨hq, hqK, hqR⟩

end SoCG

end Crossings
