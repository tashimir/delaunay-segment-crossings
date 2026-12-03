-- Uniform enclosure by signed witnesses in a compact family of contact configurations.
import Crossings.InterfaceCone

namespace Crossings

open Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X ι κ : Type*} [TopologicalSpace X] [Fintype ι] [Fintype κ]

theorem exists_uniform_closedBall_in_finite_hulls {K : Set X} (hK : IsCompact K)
    (g : X → ι → E) (hg : ∀ i, ContinuousOn (fun x => g x i) K)
    (hball : ∀ x ∈ K, ∃ r > (0 : ℝ), Metric.closedBall 0 r ⊆ convexHull ℝ (range (g x))) :
    ∃ R > (0 : ℝ), ∀ x ∈ K, Metric.closedBall 0 R ⊆ convexHull ℝ (range (g x)) := by
  classical
  apply hK.induction_on (p := fun s => ∃ R > (0 : ℝ), ∀ x ∈ s,
    Metric.closedBall 0 R ⊆ convexHull ℝ (range (g x)))
  · exact ⟨1, zero_lt_one, by simp⟩
  · rintro s t hst ⟨r, hr, h⟩
    exact ⟨r, hr, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨r, hr, hs⟩ ⟨u, hu, ht⟩
    refine ⟨min r u, lt_min hr hu, ?_⟩
    rintro x (hx | hx)
    · exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans (hs x hx)
    · exact (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans (ht x hx)
  · intro x hx
    obtain ⟨r, hr, h⟩ := hball x hx
    have hnear (i : ι) : ∀ᶠ y in 𝓝[K] x, dist (g y i) (g x i) < r / 2 :=
      (Metric.tendsto_nhds.1 (hg i x hx)) _ (half_pos hr)
    refine ⟨{y | ∀ i, dist (g y i) (g x i) < r / 2}, Filter.eventually_all.2 hnear,
      r / 2, half_pos hr, ?_⟩
    intro y hy
    have hpert : ∀ v ∈ range (g x), ∃ w ∈ range (g y), ‖v - w‖ ≤ r / 2 := by
      rintro _ ⟨i, rfl⟩
      exact ⟨g y i, mem_range_self i, by simpa [← dist_eq_norm, dist_comm] using (hy i).le⟩
    convert closedBall_subset_convexHull_of_perturbation hr (finite_range (g y)) h hpert using 2
    ring

private theorem sum_positive_weights {A : Type*} [AddCommMonoid A]
    (w : ι → ℝ) (f : ι → A) (hz : ∀ i, ¬ 0 < w i → f i = 0) :
    ∑ i : {i // 0 < w i}, f i = ∑ i, f i := by
  classical
  have hzero : ∑ i : {i // ¬ 0 < w i}, f i = 0 :=
    Finset.sum_eq_zero fun i _ => hz i i.property
  simpa only [hzero, add_zero] using Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) f

private def weightedFrame (p : ι → E) (w : ι → ℝ) (e : ι → κ → E) : ι ⊕ (ι × κ) → E
  | .inl i => p i
  | .inr (i, j) => w i • e i j

omit [Fintype ι] [Fintype κ] in
private theorem range_weightedFrame (p : ι → E) (w : ι → ℝ) (e : ι → κ → E) :
    range (weightedFrame p w e) = range p ∪ ⋃ i, (fun v => w i • v) '' range (e i) := by
  ext v
  constructor
  · rintro ⟨i | ⟨i, j⟩, rfl⟩
    · exact Or.inl (mem_range_self i)
    · exact Or.inr (mem_iUnion.mpr ⟨i, _, mem_range_self j, rfl⟩)
  · rintro (⟨i, rfl⟩ | hv)
    · exact ⟨.inl i, rfl⟩
    · obtain ⟨i, _, ⟨j, rfl⟩, rfl⟩ := mem_iUnion.mp hv
      exact ⟨.inr (i, j), rfl⟩

theorem exists_uniform_signed_frame_inradius [FiniteDimensional ℝ E]
    {K : Set X} (hK : IsCompact K) (p : X → ι → E) (w : X → ι → ℝ) (e : X → ι → κ → E)
    (hp : ∀ i, ContinuousOn (fun x => p x i) K)
    (hw : ∀ i, ContinuousOn (fun x => w x i) K)
    (he : ∀ i j, ContinuousOn (fun x => e x i j) K)
    (hnonneg : ∀ x ∈ K, ∀ i, 0 ≤ w x i) (hsum : ∀ x ∈ K, ∑ i, w x i = 1)
    (hbary : ∀ x ∈ K, ∑ i, w x i • p x i = 0)
    (hsym : ∀ x ∈ K, ∀ i j, ∃ l, e x i l = -e x i j)
    (hspan : ∀ x ∈ K, Submodule.span ℝ
      (range (fun i : {i // 0 < w x i} => p x i) ∪
        ⋃ i : {i // 0 < w x i}, range (e x i)) = ⊤) :
    ∃ R > (0 : ℝ), ∀ x ∈ K, Metric.closedBall 0 R ⊆ convexHull ℝ
      (range (p x) ∪ ⋃ i, (fun v => w x i • v) '' range (e x i)) := by
  classical
  simp_rw [← range_weightedFrame]
  apply exists_uniform_closedBall_in_finite_hulls hK
  · rintro (i | ⟨i, j⟩)
    · exact hp i
    · exact (hw i).smul (he i j)
  · intro x hx
    have hzero (i) (hi : ¬ 0 < w x i) : w x i = 0 :=
      le_antisymm (le_of_not_gt hi) (hnonneg x hx i)
    obtain ⟨r, hr, hin⟩ := exists_closedBall_in_signed_frame_of_span
      (fun i : {i // 0 < w x i} => p x i) (fun i => w x i) (fun i => range (e x i))
      (fun i => i.property)
      ((sum_positive_weights (w x) (w x) hzero).trans (hsum x hx))
      ((sum_positive_weights (w x) (fun i => w x i • p x i)
        (fun i hi => by rw [hzero i hi, zero_smul])).trans (hbary x hx))
      (by rintro i _ ⟨j, rfl⟩; exact hsym x hx i j) (hspan x hx)
    refine ⟨r, hr, hin.trans (convexHull_mono ?_)⟩
    rw [range_weightedFrame]
    rintro v (⟨i, rfl⟩ | hv)
    · exact Or.inl (mem_range_self i.val)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      exact Or.inr (mem_iUnion.mpr ⟨i.val, hi⟩)

theorem exists_uniform_sampled_witness_ball [FiniteDimensional ℝ E] [Nonempty κ]
    {K : Set X} (hK : IsCompact K) (p : X → ι → E) (w : X → ι → ℝ) (e : X → ι → κ → E)
    (hp : ∀ i, ContinuousOn (fun x => p x i) K)
    (hw : ∀ i, ContinuousOn (fun x => w x i) K)
    (he : ∀ i j, ContinuousOn (fun x => e x i j) K)
    (hnonneg : ∀ x ∈ K, ∀ i, 0 ≤ w x i) (hsum : ∀ x ∈ K, ∑ i, w x i = 1)
    (hbary : ∀ x ∈ K, ∑ i, w x i • p x i = 0)
    (hsym : ∀ x ∈ K, ∀ i j, ∃ l, e x i l = -e x i j)
    (hspan : ∀ x ∈ K, Submodule.span ℝ
      (range (fun i : {i // 0 < w x i} => p x i) ∪
        ⋃ i : {i // 0 < w x i}, range (e x i)) = ⊤) :
    ∃ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ C ≥ (0 : ℝ), ∃ t₀ > (0 : ℝ),
      ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ S : Set E, S.Finite →
      (∀ i j, ∃ a ∈ S, ‖(p x i + t • e x i j) - a‖ ≤ ε * t + C * t ^ 2) →
      Metric.closedBall 0 (γ * t) ⊆ convexHull ℝ S := by
  obtain ⟨R, hR, hball⟩ := exists_uniform_signed_frame_inradius hK p w e hp hw he
    hnonneg hsum hbary hsym hspan
  refine ⟨R / 4, by positivity, R / 2, half_pos hR, ?_⟩
  intro C hC
  have hden : 0 < C + 1 := by linarith
  refine ⟨min 1 (R / 4 / (C + 1)), lt_min zero_lt_one (by positivity), ?_⟩
  intro x hx t ht S hS hpert
  let T := range (fun ij : ι × κ => p x ij.1 + t • e x ij.1 ij.2)
  have hnominal : Metric.closedBall 0 (R * t) ⊆ convexHull ℝ T :=
    closedBall_subset_convexHull_signed_witnesses (p x) (w x) (fun i => range (e x i))
      (hnonneg x hx) (hsum x hx) (hbary x hx) (fun i => range_nonempty (e x i))
      (by rintro i _ ⟨j, rfl⟩; exact hsym x hx i j) ht.1 (ht.2.trans (min_le_left _ _))
      (by rintro i _ ⟨j, rfl⟩; exact ⟨(i, j), rfl⟩) (hball x hx)
  have hactual := closedBall_subset_convexHull_of_perturbation (mul_pos hR ht.1) hS hnominal
    (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact hpert i j)
  have hct := (le_div_iff₀ hden).1 (ht.2.trans (min_le_right _ _))
  apply (Metric.closedBall_subset_closedBall ?_).trans hactual
  nlinarith [mul_le_mul_of_nonneg_right hct ht.1.le, sq_nonneg t]

theorem exists_uniform_sampled_witness_ball_of_bounded
    {P : Type*} [MetricSpace P] [ProperSpace P] [FiniteDimensional ℝ E] [Nonempty κ]
    {A : Set P} (hA : Bornology.IsBounded A)
    (p : P → ι → E) (w : P → ι → ℝ) (e : P → ι → κ → E)
    (hp : ∀ i, Continuous (fun x => p x i))
    (hw : ∀ i, Continuous (fun x => w x i))
    (he : ∀ i j, Continuous (fun x => e x i j))
    (hnonneg : ∀ x ∈ A, ∀ i, 0 ≤ w x i) (hsum : ∀ x ∈ A, ∑ i, w x i = 1)
    (hbary : ∀ x ∈ A, ∑ i, w x i • p x i = 0)
    (hsym : ∀ x ∈ A, ∀ i j, ∃ l, e x i l = -e x i j)
    (hspan : ∀ x ∈ closure A, Submodule.span ℝ
      (range (fun i : {i // 0 < w x i} => p x i) ∪
        ⋃ i : {i // 0 < w x i}, range (e x i)) = ⊤) :
    ∃ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ C ≥ (0 : ℝ), ∃ t₀ > (0 : ℝ),
      ∀ x ∈ closure A, ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ S : Set E, S.Finite →
      (∀ i j, ∃ a ∈ S, ‖(p x i + t • e x i j) - a‖ ≤ ε * t + C * t ^ 2) →
      Metric.closedBall 0 (γ * t) ⊆ convexHull ℝ S := by
  apply exists_uniform_sampled_witness_ball hA.isCompact_closure p w e
    (fun i => (hp i).continuousOn) (fun i => (hw i).continuousOn)
    (fun i j => (he i j).continuousOn) _ _ _ _ hspan
  · exact fun x hx i => closure_minimal (fun y hy => hnonneg y hy i)
      (isClosed_le continuous_const (hw i)) hx
  · exact fun x hx => closure_minimal (fun y hy => hsum y hy)
      (isClosed_eq (continuous_finsetSum _ (fun i _ => hw i)) continuous_const) hx
  · exact fun x hx => closure_minimal (fun y hy => hbary y hy)
      (isClosed_eq (continuous_finsetSum _ (fun i _ => (hw i).smul (hp i))) continuous_const) hx
  · intro x hx i j
    have hsub : A ⊆ ⋃ l, {y | e y i l = -e y i j} := by
      intro y hy
      exact mem_iUnion.mpr (hsym y hy i j)
    obtain ⟨l, hl⟩ := mem_iUnion.mp (closure_minimal hsub
      (isClosed_iUnion_of_finite fun l => isClosed_eq (he i l) (he i j).neg) hx)
    exact ⟨l, hl⟩

end Crossings
