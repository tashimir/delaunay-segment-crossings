-- Crossings for sites sampled in a convex body.
import Crossings.VolumeTheorem

noncomputable section

namespace Crossings.SoCG

open Set Metric MeasureTheory
open Crossings.RegularTheorem Crossings.WindowWalk Crossings.SegmentCount Crossings.VolumeTheorem

namespace VOL

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def count {V : Set E} {d : ℕ} (rule : Selection V d) (n : ℕ) (a b : E) (ω : Fin n → E) : ℕ :=
  (hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card

omit [FiniteDimensional ℝ E] [BorelSpace E] in

theorem expected_eq_integral {V : Set E} {d : ℕ} (rule : Selection V d) (ν : Measure E)
    [IsProbabilityMeasure ν] (n : ℕ) (a b : E) :
    expected rule ν n a b = ∫ ω, (count rule n a b ω : ℝ) ∂(Measure.pi fun _ : Fin n => ν) :=
  rfl

omit [BorelSpace E] in

theorem count_eq_zero_of_not_span {V : Set E} {d : ℕ} (rule : Selection V d) {n : ℕ}
    {ω : Fin n → E} (hω : ω ∈ samplesIn V n) (hspan : affineSpan ℝ (range ω) ≠ ⊤) (a b : E) :
    count rule n a b ω = 0 := by
  classical
  unfold count hits
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hhit
  obtain ⟨x, hx, -⟩ := hhit
  obtain ⟨z, r, -, -, sub⟩ := rule.emptySpheres n ω hω c hc
  have hsub : (c : Set E) ⊆ range ω := fun p hp => (sub hp).1
  have hne : (interior (convexHull ℝ (c : Set E))).Nonempty := ⟨x, hx⟩
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top] at hne
  exact hspan (eq_top_iff.mpr (hne.symm.le.trans (affineSpan_mono ℝ hsub)))

theorem main_bound {d : ℕ} (hd : Module.finrank ℝ E = d) (hd1 : 1 ≤ d) {K : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0:ℝ), ∀ (ν : Measure E) [IsProbabilityMeasure ν], Density K ν m₀ M₀ →
      ∀ rule : Selection K d, disjointInteriors rule →
      ∀ n : ℕ, 1 ≤ n → ∀ a b : E, segment ℝ a b ⊆ K →
      (∀ y ∈ segment ℝ a b, ∀ w ∈ frontier K, A * (n:ℝ) ^ (-(1/(d:ℝ))) ≤ dist y w) →
      Integrable (fun ω => (count rule n a b ω : ℝ)) (Measure.pi fun _ : Fin n => ν) ∧
      expected rule ν n a b ≤ 1 + C * dist a b * (n:ℝ) ^ (1/(d:ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, hC, bound⟩ := proposition_2_1 hd hK hconv hint hA hm₀ hM₀
  refine ⟨C, hC, ?_⟩
  intro ν hν law rule tri n hn a b inside margin
  have far : ∀ y ∈ segment ℝ a b, ∀ w ∈ frontier K,
      A / (n:ℝ) ^ (1/((k+1:ℕ):ℝ)) ≤ dist w y := by
    intro y hy w hw
    have h := margin y hy w hw
    rwa [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv, dist_comm] at h
  have closed : IsClosed (segment ℝ a b) := by
    rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed
  refine ⟨?_, bound n hn a b inside far ν law rule tri⟩
  exact (VolumeWalkFacets.expected_le_label_sum hd rule ν hK.isClosed.measurableSet law.1
    ((ae_samplesIn ν law.1 n).mono fun ω h => tri n ω h) a b
    (VolumeLabels.measurable_label hd hK.isClosed closed)).1

theorem compact_bound {d : ℕ} (hd : Module.finrank ℝ E = d) (hd1 : 1 ≤ d) {K Q : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hQ : IsCompact Q) (hQK : Q ⊆ interior K) {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) :
    ∃ C > (0:ℝ), ∀ (ν : Measure E) [IsProbabilityMeasure ν], Density K ν m₀ M₀ →
      ∀ rule : Selection K d, disjointInteriors rule →
      ∀ n : ℕ, 1 ≤ n → ∀ a b : E, segment ℝ a b ⊆ Q →
      Integrable (fun ω => (count rule n a b ω : ℝ)) (Measure.pi fun _ : Fin n => ν) ∧
      expected rule ν n a b ≤ 1 + C * dist a b * (n:ℝ) ^ (1/(d:ℝ)) := by
  obtain ⟨A, hA, padded⟩ := hQ.exists_thickening_subset_open isOpen_interior hQK
  obtain ⟨C, hC, bound⟩ := main_bound hd hd1 hK hconv hint hm₀ hM₀ hA
  refine ⟨C, hC, ?_⟩
  intro ν hν law rule tri n hn a b seg
  apply bound ν law rule tri n hn a b (seg.trans (hQK.trans interior_subset))
  intro y hy w hw
  have far : A ≤ dist y w := le_of_not_gt fun h =>
    hw.2 (padded (mem_thickening_iff.mpr ⟨y, seg hy, by rw [dist_comm]; exact h⟩))
  have small : (n:ℝ) ^ (-(1/(d:ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by
      have : (0:ℝ) ≤ 1/(d:ℝ) := by positivity
      linarith)
  calc A * (n:ℝ) ^ (-(1/(d:ℝ))) ≤ A * 1 := mul_le_mul_of_nonneg_left small hA.le
    _ = A := mul_one A
    _ ≤ dist y w := far

theorem uniform_density {K : Set E} (hK : IsCompact K) (hint : (interior K).Nonempty) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume K) ∧
      Density K (ProbabilityTheory.cond volume K) 1 1 := by
  have h0 : volume K ≠ 0 := (Measure.measure_pos_of_nonempty_interior volume hint).ne'
  have htop : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hmeas : MeasurableSet K := hK.isClosed.measurableSet
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 htop, ?_, ?_⟩
  · rw [ProbabilityTheory.cond_apply hmeas, Set.inter_compl_self, measure_empty, mul_zero]
  · intro W hW _
    have key : (ProbabilityTheory.cond volume K).real W = volume.real W / volume.real K := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hmeas, Set.inter_eq_right.mpr hW,
        ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def, measureReal_def]
    rw [key, one_mul]
    exact ⟨le_rfl, le_rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

theorem margin_in_unit_ball (d : ℕ) {a b : E} (ha : ‖a‖ ≤ 1/4) (hb : ‖b‖ ≤ 1/4) (n : ℕ)
    (hn : 1 ≤ n) :
    ∀ y ∈ segment ℝ a b, ∀ w ∈ frontier (closedBall (0:E) 1),
      (1/2:ℝ) * (n:ℝ) ^ (-(1/(d:ℝ))) ≤ dist y w := by
  intro y hy w hw
  have hy' : ‖y‖ ≤ 1/4 := by
    have h := (convex_closedBall (0:E) (1/4)).segment_subset
      (mem_closedBall_zero_iff.mpr ha) (mem_closedBall_zero_iff.mpr hb) hy
    exact mem_closedBall_zero_iff.mp h
  have hw' : 1 ≤ ‖w‖ := by
    by_contra h
    exact hw.2 (ball_subset_interior_closedBall (mem_ball_zero_iff.mpr (lt_of_not_ge h)))
  have hpow : (n:ℝ) ^ (-(1/(d:ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by
      have : (0:ℝ) ≤ 1/(d:ℝ) := by positivity
      linarith)
  have hdist : ‖w‖ - ‖y‖ ≤ dist y w := by
    rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le w y
  linarith

def emptyRule (V : Set E) (d : ℕ) : Selection V d where
  cells _ _ := ∅
  index _ _ := ∅
  decision _ _ := by simp
  encodes _ _ _ _ := by simp
  distinct _ _ _ := by simp
  emptySpheres _ := by
    intro ω _ s hs
    simp at hs
  size _ _ _ v hv := by simp at hv

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem emptyRule_disjointInteriors (V : Set E) (d : ℕ) : disjointInteriors (emptyRule V d) := by
  intro n ω _
  simp [emptyRule]

omit [FiniteDimensional ℝ E] [BorelSpace E] in

theorem count_eq_zero_of_disjoint {K : Set E} (hconv : Convex ℝ K) {d : ℕ} (rule : Selection K d)
    {n : ℕ} {ω : Fin n → E} (hω : ω ∈ samplesIn K n) {a b : E}
    (hdisj : Disjoint (segment ℝ a b) K) : count rule n a b ω = 0 := by
  classical
  unfold count hits
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hhit
  obtain ⟨x, hx, hxs⟩ := hhit
  obtain ⟨z, r, -, -, sub⟩ := rule.emptySpheres n ω hω c hc
  have hcK : (c : Set E) ⊆ K := fun p hp => by
    obtain ⟨i, rfl⟩ := (sub hp).1
    exact hω i
  exact Set.disjoint_left.mp hdisj hxs (convexHull_min hcK hconv (interior_subset hx))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

theorem segment_subset_or_disjoint [NormedSpace ℝ E] {K : Set E} (hKc : IsClosed K) {a b : E}
    {δ : ℝ} (hδ : 0 < δ) (margin : ∀ y ∈ segment ℝ a b, ∀ w ∈ frontier K, δ ≤ dist y w) :
    segment ℝ a b ⊆ K ∨ Disjoint (segment ℝ a b) K := by
  have hcover : segment ℝ a b ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_contra h
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at h
    have hfr : y ∈ frontier K := ⟨subset_closure h.2, h.1⟩
    have hle := margin y hy y hfr
    rw [dist_self] at hle
    linarith
  rcases (convex_segment a b).isPreconnected.subset_or_subset isOpen_interior hKc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover with h | h
  · exact Or.inl (h.trans interior_subset)
  · exact Or.inr (Set.subset_compl_iff_disjoint_right.mp h)

theorem abstract_uniform {d : ℕ} (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0:ℝ), ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν],
      ν = ProbabilityTheory.cond volume K →
      ∀ rule : Selection K d, disjointInteriors rule →
      ∀ n : ℕ, 1 ≤ n → ∀ a b : EuclideanSpace ℝ (Fin d),
      (∀ y ∈ segment ℝ a b, ∀ w ∈ frontier K, A * (n:ℝ) ^ (-(1/(d:ℝ))) ≤ dist y w) →
      Integrable (fun ω => (count rule n a b ω : ℝ)) (Measure.pi fun _ : Fin n => ν) ∧
      expected rule ν n a b ≤ 1 + C * dist a b * (n:ℝ) ^ (1/(d:ℝ)) := by
  obtain ⟨C, hC, bound⟩ :=
    main_bound finrank_euclideanSpace_fin hd hK hconv hint one_pos one_pos hA
  refine ⟨C, hC, ?_⟩
  intro ν hν hunif rule tri n hn a b margin
  have law : Density K ν 1 1 := by
    subst hunif
    exact (uniform_density hK hint).2
  have hδ : 0 < A * (n:ℝ) ^ (-(1/(d:ℝ))) :=
    mul_pos hA (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  rcases segment_subset_or_disjoint hK.isClosed hδ margin with hs | hs
  · exact bound ν law rule tri n hn a b hs margin
  · have hae : (fun ω => (count rule n a b ω : ℝ)) =ᵐ[Measure.pi fun _ : Fin n => ν] 0 := by
      filter_upwards [ae_samplesIn ν law.1 n] with ω hω
      simp [count_eq_zero_of_disjoint hconv rule hω hs]
    refine ⟨(integrable_zero _ _ _).congr hae.symm, ?_⟩
    have zero : expected rule ν n a b = 0 := by
      rw [expected_eq_integral]
      exact integral_eq_zero_of_ae hae
    rw [zero]
    have hnn : 0 ≤ C * dist a b * (n:ℝ) ^ (1/(d:ℝ)) :=
      mul_nonneg (mul_nonneg hC.le dist_nonneg) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    linarith

end VOL

theorem proposition_A_1 {d : ℕ} (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) :
    (∀ A > (0:ℝ), ∃ C > (0:ℝ),
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν], Density K ν m₀ M₀ →
      ∀ rule : Selection K d, disjointInteriors rule →
      ∀ n : ℕ, 1 ≤ n → ∀ a b : EuclideanSpace ℝ (Fin d), segment ℝ a b ⊆ K →
      (∀ y ∈ segment ℝ a b, ∀ w ∈ frontier K, A * (n:ℝ) ^ (-(1/(d:ℝ))) ≤ dist y w) →
      Integrable (fun ω => (VOL.count rule n a b ω : ℝ)) (Measure.pi fun _ : Fin n => ν) ∧
      expected rule ν n a b ≤ 1 + C * dist a b * (n:ℝ) ^ (1/(d:ℝ))) ∧
    (∀ Q : Set (EuclideanSpace ℝ (Fin d)), IsCompact Q → Q ⊆ interior K → ∃ C > (0:ℝ),
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν], Density K ν m₀ M₀ →
      ∀ rule : Selection K d, disjointInteriors rule →
      ∀ n : ℕ, 1 ≤ n → ∀ a b : EuclideanSpace ℝ (Fin d), segment ℝ a b ⊆ Q →
      Integrable (fun ω => (VOL.count rule n a b ω : ℝ)) (Measure.pi fun _ : Fin n => ν) ∧
      expected rule ν n a b ≤ 1 + C * dist a b * (n:ℝ) ^ (1/(d:ℝ))) :=
  ⟨fun _ hA => VOL.main_bound finrank_euclideanSpace_fin hd hK hconv hint hm₀ hM₀ hA,
    fun _ hQ hQK => VOL.compact_bound finrank_euclideanSpace_fin hd hK hconv hint hQ hQK hm₀ hM₀⟩

end Crossings.SoCG
