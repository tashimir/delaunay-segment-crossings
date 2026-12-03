-- Window estimates for regular contacts.
import Crossings.WindowSites
import Crossings.RegularTheorem
import Crossings.SupportSlopes
import Crossings.InterfaceProposition
import Crossings.InterfaceChartTransport
import Crossings.EllipsoidContacts
import Crossings.EllipsoidAtlas
import Crossings.EllipsoidBody
import Crossings.SurfaceCounts

open Set Metric MeasureTheory
open scoped InnerProductSpace

namespace Crossings.SoCG

namespace REG

theorem not_mem_missed {X : Type*} {n : ℕ} {P : Set X} {x : Fin n → X} :
    x ∉ Occupancy.missed n P ↔ ∃ k, x k ∈ P := by
  simp [Occupancy.missed]

theorem nonempty_of_affineSpan_eq_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : Set E} (h : affineSpan ℝ V = ⊤) : V.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  rw [AffineSubspace.span_empty] at h
  have h0 : (0 : E) ∈ ((⊤ : AffineSubspace ℝ E) : Set E) := by simp
  rw [← h, AffineSubspace.bot_coe] at h0
  simp at h0

theorem hits_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (cells : Finset ι) (region : ι → Set E) {D D' : Set E} (h : D ⊆ D') :
    SegmentCount.hits cells region D ⊆ SegmentCount.hits cells region D' := by
  classical
  intro c hc
  unfold SegmentCount.hits at hc ⊢
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.mono (inter_subset_inter_right _ h)⟩

theorem measurableSet_closedBall_hits {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
    (I : Finset (Fin n)) (y : E) (ρ : ℝ) :
    MeasurableSet {ω : Fin n → E |
      (WindowWalk.simplex (MeasurableSimplices.sampledVertices I ω) ∩ closedBall y ρ).Nonempty} := by
  have heq : {ω : Fin n → E |
      (WindowWalk.simplex (MeasurableSimplices.sampledVertices I ω) ∩ closedBall y ρ).Nonempty} =
      ⋂ k : ℕ, {ω : Fin n → E | (WindowWalk.simplex (MeasurableSimplices.sampledVertices I ω) ∩
        ball y (ρ + 1 / ((k : ℝ) + 1))).Nonempty} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨x, hx, hxy⟩ k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨x, hx, mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hxy) (by linarith))⟩
    · intro h
      obtain ⟨x₀, hx₀, -⟩ := h 0
      have hc : IsCompact (WindowWalk.simplex (MeasurableSimplices.sampledVertices I ω)) := by
        unfold WindowWalk.simplex
        exact (Finset.finite_toSet _).isCompact_convexHull ℝ
      obtain ⟨x, hx, hdist⟩ := hc.exists_infDist_eq_dist ⟨x₀, hx₀⟩ y
      refine ⟨x, hx, mem_closedBall.mpr ?_⟩
      rw [dist_comm, ← hdist]
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨z, hz, hzy⟩ := h k
      calc infDist y (WindowWalk.simplex (MeasurableSimplices.sampledVertices I ω))
          ≤ dist y z := infDist_le_dist_of_mem hz
        _ < ρ + 1 / ((k : ℝ) + 1) := by rw [dist_comm]; exact mem_ball.mp hzy
        _ < ρ + ε := by linarith
  rw [heq]
  exact MeasurableSet.iInter fun k =>
    (MeasurableSimplices.isOpen_closed_simplex_hits I isOpen_ball).measurableSet

theorem integrable_segment_count {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {V : Set E}
    (hV : MeasurableSet V) {d : ℕ} (rule : RegularTheorem.Selection V d) (μ : Measure E)
    [IsProbabilityMeasure μ] (hμ : μ Vᶜ = 0) (n : ℕ) (a b : E) :
    Integrable (fun ω => ((SegmentCount.hits (rule.cells n ω)
      (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ))
      (Measure.pi fun _ : Fin n => μ) := by
  classical
  obtain ⟨-, ms⟩ := MeasurableSimplices.measurable_ball_and_segment_counts
    (fun I : Finset (Fin n) => I) (rule.index n) (rule.cells n) (rule.decision n)
    (rule.encodes n) (rule.distinct n)
  have hmeas := (aemeasurable_restrict_of_measurable_subtype
    (f := fun ω => ((SegmentCount.hits (rule.cells n ω)
      (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ))
    (μ := Measure.pi fun _ : Fin n => μ) (WindowWalk.measurableSet_samplesIn hV n)
    (ms a b)).aestronglyMeasurable
  rw [Measure.restrict_eq_self_of_ae_mem (WindowWalk.ae_samplesIn μ hμ n)] at hmeas
  refine Integrable.mono' (integrable_const ((2 : ℝ) ^ n)) hmeas ?_
  filter_upwards [WindowWalk.ae_samplesIn μ hμ n] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (SegmentCount.hits (rule.cells n ω) (fun s => interior (WindowWalk.simplex s))
      (segment ℝ a b)).card ≤ (rule.cells n ω).card := by
    unfold SegmentCount.hits
    exact Finset.card_filter_le _ _
  have h2 : (rule.cells n ω).card ≤ (rule.index n ω).card := by
    have hsub : rule.cells n ω ⊆
        (rule.index n ω).image (fun I => MeasurableSimplices.sampledVertices I ω) := by
      intro s hs
      obtain ⟨I, hI, rfl⟩ := (rule.encodes n ω hω s).mp hs
      exact Finset.mem_image_of_mem _ hI
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h3 : (rule.index n ω).card ≤ 2 ^ n :=
    (Finset.card_le_univ _).trans (by simp [Fintype.card_finset])
  exact_mod_cast h1.trans (h2.trans h3)

theorem integrable_closedBall_count {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {V : Set E}
    (hV : MeasurableSet V) {d : ℕ} (rule : RegularTheorem.Selection V d) (μ : Measure E)
    [IsProbabilityMeasure μ] (hμ : μ Vᶜ = 0) (n : ℕ) (y : E) {ρ ρ' : ℝ} (hρ : ρ < ρ')
    (hint : Integrable (fun ω => ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
      (ball y ρ')).card : ℝ)) (Measure.pi fun _ : Fin n => μ)) :
    Integrable (fun ω => ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
      (closedBall y ρ)).card : ℝ)) (Measure.pi fun _ : Fin n => μ) ∧
    (∫ ω, ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
      (closedBall y ρ)).card : ℝ) ∂(Measure.pi fun _ : Fin n => μ)) ≤
    ∫ ω, ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
      (ball y ρ')).card : ℝ) ∂(Measure.pi fun _ : Fin n => μ) := by
  classical
  have hsub := MeasurableSimplices.measurable_indexed_hit_count (fun I : Finset (Fin n) => I)
    (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)
    WindowWalk.simplex (closedBall y ρ) (fun I => measurableSet_closedBall_hits I y ρ)
  have hmeas := (aemeasurable_restrict_of_measurable_subtype
    (f := fun ω => ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
      (closedBall y ρ)).card : ℝ))
    (μ := Measure.pi fun _ : Fin n => μ) (WindowWalk.measurableSet_samplesIn hV n)
    hsub).aestronglyMeasurable
  rw [Measure.restrict_eq_self_of_ae_mem (WindowWalk.ae_samplesIn μ hμ n)] at hmeas
  have hle : ∀ ω : Fin n → E, ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
      (closedBall y ρ)).card : ℝ) ≤ ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
      (ball y ρ')).card : ℝ) := fun ω => by
    exact_mod_cast Finset.card_le_card
      (hits_mono (rule.cells n ω) WindowWalk.simplex (closedBall_subset_ball (x := y) hρ))
  have hint' : Integrable (fun ω => ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
      (closedBall y ρ)).card : ℝ)) (Measure.pi fun _ : Fin n => μ) :=
    hint.mono' hmeas (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact hle ω)
  exact ⟨hint', integral_mono hint' hint hle⟩

theorem regular_subset_regular {D E ι ι' : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Set E} (a : RegularManifold.EmbeddedAtlas D V ι)
    (a' : RegularManifold.EmbeddedAtlas D V ι') :
    RegularManifold.regular a ⊆ RegularManifold.regular a' := by
  let u : RegularManifold.EmbeddedAtlas D V (ι ⊕ ι') :=
    { chart := Sum.elim a.chart a'.chart
      cover := fun x => by
        obtain ⟨i, hi⟩ := a.cover x
        exact ⟨Sum.inl i, hi⟩
      smooth := fun i => by
        cases i with
        | inl i => exact a.smooth i
        | inr i => exact a'.smooth i
      immersion := fun i z hz => by
        cases i with
        | inl i => exact a.immersion i z hz
        | inr i => exact a'.immersion i z hz }
  rintro q ⟨hq, hqV, hw⟩
  refine ⟨hq, hqV, fun c r hf => ⟨fun p hp => ?_, (hw c r hf).2⟩⟩
  have hr : 0 ≤ r := by obtain ⟨-, h, -, -⟩ := hf; exact h
  have hdisj : Disjoint V (ball c r) := by obtain ⟨-, -, h, -⟩ := hf; exact h
  have hs := (SphereSupport.support_iff_empty_ball V c hr).2 hdisj
  have hb : (p : E) ∈ FiniteContacts.ballContacts V (c, r) := by
    show (p : E) ∈ SupportSlopes.contacts V SphereSupport.height
      (SphereSupport.powerPlane c (r ^ 2))
    rw [SphereSupport.contacts_eq_sphere V c hr]
    exact ⟨p.2, hp⟩
  obtain ⟨i, hi⟩ := (hw c r hf).1 p hp
  obtain ⟨j, hj⟩ := a'.cover p
  have hu : OrdinaryLocus.Ordinary u.chart (c, r) p := ⟨Sum.inl i, hi⟩
  exact ⟨j, (InterfaceChartTransport.ordinary_in_chosen_chart u (Sum.inr j) p (c, r) hj hs hb).mp hu⟩

theorem base_subset_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Set E} {q c₀ c : E} {r₀ r : ℝ} {F : Finset E}
    (hB₀ : (q, c₀, r₀) ∈ SupportFamily.family V univ) (hF : (F : Set E) ⊆ V ∩ sphere c₀ r₀)
    (hrep : RegularContacts.MinimalRep q F) (hB : (q, c, r) ∈ SupportFamily.family V univ) :
    (F : Set E) ⊆ V ∩ sphere c r := by
  have hr₀ : 0 ≤ r₀ := by obtain ⟨-, h, -, -⟩ := hB₀; exact h
  have hd₀ : Disjoint V (ball c₀ r₀) := by obtain ⟨-, -, h, -⟩ := hB₀; exact h
  have hr : 0 ≤ r := by obtain ⟨-, h, -, -⟩ := hB; exact h
  have hd : Disjoint V (ball c r) := by obtain ⟨-, -, h, -⟩ := hB; exact h
  have hq : q ∈ convexHull ℝ (V ∩ sphere c r) := by obtain ⟨-, -, -, h⟩ := hB; exact h
  have hne : F.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := hrep.1
    rw [h0, Finset.coe_empty, convexHull_empty] at h1
    exact h1
  have hcard : F.card = (F.card - 1) + 1 := by have := hne.card_pos; omega
  have h := InterfaceInitial.common_base_of_supporting_cells (r := F.card - 1)
    ((SphereSupport.support_iff_empty_ball V c₀ hr₀).2 hd₀)
    ((SphereSupport.support_iff_empty_ball V c hr).2 hd) hrep hcard
    (by rw [SphereSupport.contacts_eq_sphere V c₀ hr₀]; exact hF)
    (by unfold SupportSlopes.cell; rw [SphereSupport.contacts_eq_sphere V c hr]; exact hq)
  rwa [SphereSupport.contacts_eq_sphere V c hr] at h

theorem fderiv_plane_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ ℓ : SupportSlopes.Plane E) (x : E) :
    fderiv ℝ (fun y => φ.eval y - ℓ.eval y) x = innerSL ℝ (φ.grad - ℓ.grad) := by
  have hfun : (fun y => φ.eval y - ℓ.eval y) =
      fun y => innerSL ℝ (φ.grad - ℓ.grad) y + (φ.intercept - ℓ.intercept) := by
    funext y
    simp only [SupportSlopes.Plane.eval, innerSL_apply_apply, inner_sub_left]
    ring
  rw [hfun]
  exact ((innerSL ℝ (φ.grad - ℓ.grad)).hasFDerivAt.add_const _).fderiv

theorem norm_fderiv_plane_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ ℓ : SupportSlopes.Plane E) (x : E) :
    ‖fderiv ℝ (fun y => φ.eval y - ℓ.eval y) x‖ = ‖φ.grad - ℓ.grad‖ := by
  rw [fderiv_plane_sub, innerSL_apply_norm]

end REG

theorem lemma_B_1 (d J : ℕ) {a A v₀ : ℝ} (ha : 0 < a) (hA : 0 < A) (hv₀ : 0 < v₀) :
    ∃ C : ℝ, ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (n : ℕ),
      1 ≤ n → ∀ (T : (Fin n → EuclideanSpace ℝ (Fin d)) →
          Finset (Finset (EuclideanSpace ℝ (Fin d)))) (Dn : Set (EuclideanSpace ℝ (Fin d))),
      (∀ x, ∀ c ∈ T x, c.card = d + 1 ∧ ∀ p ∈ c, ∃ i, x i = p) →
      Measurable (fun x => ((SegmentCount.hits (T x) WindowWalk.simplex Dn).card : ℝ)) →
      (∀ v : ℝ, 1 / (n : ℝ) ≤ v → v ≤ v₀ →
        ∃ j ≤ J, ∃ (P : Fin j → Set (EuclideanSpace ℝ (Fin d)))
          (R : Set (EuclideanSpace ℝ (Fin d))),
          (∀ i, MeasurableSet (P i) ∧ a * v ≤ μ.real (P i)) ∧ MeasurableSet R ∧
          μ.real R ≤ A * v ∧
          ∀ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, ∃ k, x k ∈ P i) →
            ∀ c ∈ SegmentCount.hits (T x) WindowWalk.simplex Dn, ∀ p ∈ c, p ∈ R) →
      Integrable (fun x => ((SegmentCount.hits (T x) WindowWalk.simplex Dn).card : ℝ))
          (Measure.pi fun _ : Fin n => μ) ∧
        (∫ x, ((SegmentCount.hits (T x) WindowWalk.simplex Dn).card : ℝ)
          ∂(Measure.pi fun _ : Fin n => μ)) ≤ C := by
  classical
  obtain ⟨C, hC⟩ := Occupancy.window_count_sites_moment d J ha hA hv₀ (p := 1) zero_le_one
  refine ⟨C, fun μ _ n hn T Dn hT hmeas hpatch => ?_⟩
  have hcells : ∀ x, ∀ c ∈ SegmentCount.hits (T x) WindowWalk.simplex Dn,
      c.card = d + 1 ∧ ∀ p ∈ c, p ∈ range x := by
    intro x c hc
    have hc' : c ∈ T x := by
      unfold SegmentCount.hits at hc
      exact (Finset.mem_filter.mp hc).1
    exact ⟨(hT x c hc').1, fun p hp => Set.mem_range.mpr ((hT x c hc').2 p hp)⟩
  have hsite : Occupancy.SitePatches μ (fun x => SegmentCount.hits (T x) WindowWalk.simplex Dn)
      a A v₀ J := by
    intro v h₁ h₂
    obtain ⟨j, hj, P, R, hP, hR, hμR, hloc⟩ := hpatch v h₁ h₂
    exact ⟨j, hj, P, R, hP, hR, hμR, fun x hx => hloc x fun i => REG.not_mem_missed.mp (hx i)⟩
  have key := hC μ n (by omega) (fun x => SegmentCount.hits (T x) WindowWalk.simplex Dn)
    hcells hmeas hsite
  simpa only [Real.rpow_one] using key

theorem theorem_B_2 {d δ : ℕ} {ι : Type*} {V : Set (EuclideanSpace ℝ (Fin d))}
    (atlas : RegularManifold.EmbeddedAtlas (EuclideanSpace ℝ (Fin δ)) V ι) (hV : IsCompact V)
    (hne : V.Nonempty) (hd : 2 ≤ d) (hδ : 1 ≤ δ) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    (∀ Q ⊆ RegularManifold.regular atlas, IsCompact Q →
      ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection V d)
        (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
        SamplingLaw.OnSupport V δ μ m M → ∀ n ≥ N, ∀ a b, segment ℝ a b ⊆ Q →
          Integrable (fun ω => ((SegmentCount.hits (rule.cells n ω)
              (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ))
              (Measure.pi fun _ : Fin n => μ) ∧
          (∫ ω, ((SegmentCount.hits (rule.cells n ω)
              (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ)
              ∂(Measure.pi fun _ : Fin n => μ)) ≤
            C * (1 + dist a b * (n : ℝ) ^ (1 / (δ : ℝ)))) ∧
    (μH[((d : ℝ) - 1)] (interior (convexHull ℝ V) \ RegularManifold.regular atlas) = 0 →
      ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(volume.prod volume),
        p.1 ∈ interior (convexHull ℝ V) → p.2 ∈ interior (convexHull ℝ V) →
        ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection V d)
          (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
          SamplingLaw.OnSupport V δ μ m M → ∀ n ≥ N,
            Integrable (fun ω => ((SegmentCount.hits (rule.cells n ω)
                (fun s => interior (WindowWalk.simplex s)) (segment ℝ p.1 p.2)).card : ℝ))
                (Measure.pi fun _ : Fin n => μ) ∧
            (∫ ω, ((SegmentCount.hits (rule.cells n ω)
                (fun s => interior (WindowWalk.simplex s)) (segment ℝ p.1 p.2)).card : ℝ)
                ∂(Measure.pi fun _ : Fin n => μ)) ≤
              C * (1 + dist p.1 p.2 * (n : ℝ) ^ (1 / (δ : ℝ)))) := by
  have : Nonempty V := hne.to_subtype
  have hfinδ : Module.finrank ℝ (EuclideanSpace ℝ (Fin δ)) = δ := finrank_euclideanSpace_fin
  have hfind : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have compact : ∀ Q ⊆ RegularManifold.regular atlas, IsCompact Q →
      ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection V d)
        (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
        SamplingLaw.OnSupport V δ μ m M → ∀ n ≥ N, ∀ a b, segment ℝ a b ⊆ Q →
          Integrable (fun ω => ((SegmentCount.hits (rule.cells n ω)
              (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ))
              (Measure.pi fun _ : Fin n => μ) ∧
          (∫ ω, ((SegmentCount.hits (rule.cells n ω)
              (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ)
              ∂(Measure.pi fun _ : Fin n => μ)) ≤
            C * (1 + dist a b * (n : ℝ) ^ (1 / (δ : ℝ))) := by
    intro Q hQ hQc
    have h := RegularTheorem.compact_estimate atlas hV (by rw [hfinδ]; omega) hQc hQ hm hM
    rw [hfinδ, hfind] at h
    obtain ⟨C, hC, N, hN⟩ := h
    exact ⟨C, hC, N, fun rule μ _ hμ n hn a b hs =>
      ⟨REG.integrable_segment_count hV.isClosed.measurableSet rule μ hμ.1 n a b,
        hN rule μ hμ n hn a b hs⟩⟩
  refine ⟨compact, ?_⟩
  intro hnull
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
  rw [hk] at hnull
  filter_upwards [ae_segment_subset_of_hausdorff_null (k := k) isOpen_interior
    (convex_convexHull ℝ V).interior (RegularManifold.isOpen_regular atlas hV) hnull] with p hp
  intro ha hb
  have hc : IsCompact (segment ℝ p.1 p.2) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨C, hC, N, h⟩ := compact _ (hp ha hb) hc
  exact ⟨C, hC, N, fun rule μ _ hμ n hn => h rule μ hμ n hn p.1 p.2 Subset.rfl⟩

theorem lemma_B_3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {H : E → ℝ} {φ : SupportSlopes.Plane E} (hφ : SupportSlopes.IsSupport S H φ)
    {x₀ : E} (hx₀ : x₀ ∈ SupportSlopes.cell S H φ) {M : ℝ} (hM : 0 ≤ M) :
    (∀ ℓ : SupportSlopes.Plane E, SupportSlopes.IsSupport S H ℓ →
      ∀ p ∈ (SupportSlopes.cell S H φ).extremePoints ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        SupportSlopes.lowerHeight S H (x₀ + t • (p - x₀)) ≤ ℓ.eval (x₀ + t • (p - x₀)) + M →
        SupportSlopes.gap H ℓ p ≤ M / t) ∧
    (∀ r : ℝ, 0 < r → closedBall x₀ r ⊆ convexHull ℝ S →
      ∀ ℓ : SupportSlopes.Plane E, SupportSlopes.IsSupport S H ℓ →
        (∀ x ∈ closedBall x₀ r, SupportSlopes.lowerHeight S H x ≤ ℓ.eval x + M) →
        (∀ z : E, ‖fderiv ℝ (fun x => φ.eval x - ℓ.eval x) z‖ ≤ M / r) ∧
        ∀ p ∈ (SupportSlopes.cell S H φ).extremePoints ℝ, ∀ x ∈ S,
          SupportSlopes.gap H ℓ p ≤ SupportSlopes.gap H ℓ x + M / r * ‖p - x‖) ∧
    (∀ r : ℝ, 0 < r → closedBall x₀ r ⊆ convexHull ℝ S →
      ∀ ℓm ℓp : SupportSlopes.Plane E, SupportSlopes.IsSupport S H ℓm →
        SupportSlopes.IsSupport S H ℓp →
        (∀ x ∈ closedBall x₀ r, SupportSlopes.lowerHeight S H x ≤ max (ℓm.eval x) (ℓp.eval x) + M) →
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
          SupportSlopes.IsSupport S H (SupportSlopes.combination a b ℓm ℓp) ∧
          (∀ z : E, ‖fderiv ℝ (fun x => φ.eval x -
            (SupportSlopes.combination a b ℓm ℓp).eval x) z‖ ≤ M / r) ∧
          ∀ p ∈ (SupportSlopes.cell S H φ).extremePoints ℝ, ∀ x ∈ S,
            SupportSlopes.gap H (SupportSlopes.combination a b ℓm ℓp) p ≤
              SupportSlopes.gap H (SupportSlopes.combination a b ℓm ℓp) x + M / r * ‖p - x‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hℓ p hp t ht ht1 hup
    have e : x₀ + t • (p - x₀) = (1 - t) • x₀ + t • p := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [e] at hup
    exact SupportSlopes.gap_at_fraction hφ hℓ hx₀ (SupportSlopes.vertex_is_contact hp) ht ht1 hup
  · intro r hr hball ℓ hℓ hup
    obtain ⟨hs, hg⟩ := SupportSlopes.one_support hφ hℓ hx₀ hr hM hball hup
    exact ⟨fun z => by rw [REG.norm_fderiv_plane_sub]; exact hs,
      fun p hp x hx => hg p (SupportSlopes.vertex_is_contact hp) x hx⟩
  · intro r hr hball ℓm ℓp hm hp hup
    obtain ⟨a, b, ha, hb, hab, hsup, hs, hg⟩ :=
      SupportSlopes.two_supports hφ hm hp hx₀ hr hM hball hup
    exact ⟨a, b, ha, hb, hab, hsup, fun z => by rw [REG.norm_fderiv_plane_sub]; exact hs,
      fun p' hp' x hx => hg p' (SupportSlopes.vertex_is_contact hp') x hx⟩

theorem proposition_C_1 {δ j d : ℕ} {ι : Type*} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hδ : 1 ≤ δ) (hj : 1 ≤ j) (hd : d = j * (δ + 1))
    (atlas : RegularManifold.EmbeddedAtlas (EuclideanSpace ℝ (Fin δ)) V ι) (hV : IsCompact V)
    {q₀ : EuclideanSpace ℝ (Fin d)} (F : Finset (EuclideanSpace ℝ (Fin d)))
    {c₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hB₀ : (q₀, c₀, r₀) ∈ SupportFamily.family V univ) (hF₀ : (F : Set _) ⊆ V ∩ sphere c₀ r₀)
    (hrep : RegularContacts.MinimalRep q₀ F) (hcard : F.card = j)
    (hord : ∀ c r, (q₀, c, r) ∈ SupportFamily.family V univ →
      ∀ p : V, (p : EuclideanSpace ℝ (Fin d)) ∈ sphere c r →
        OrdinaryLocus.Ordinary atlas.chart (c, r) p)
    (hW : Module.finrank ℝ
      (RegularContacts.contactSpan (RegularManifold.tangent V) (F : Set _)) = d - 1)
    {cL cR : EuclideanSpace ℝ (Fin d)} (hne : cL ≠ cR)
    (hcentres : {c | ∃ r, (q₀, c, r) ∈ SupportFamily.family V univ} = segment ℝ cL cR)
    (pL pR : V) (hpL : (pL : EuclideanSpace ℝ (Fin d)) ∉ F)
    (hpR : (pR : EuclideanSpace ℝ (Fin d)) ∉ F)
    (hextraL : ∀ r, (q₀, cL, r) ∈ SupportFamily.family V univ →
      (pL : EuclideanSpace ℝ (Fin d)) ∈ sphere cL r ∧
        ∀ p ∈ V ∩ sphere cL r, p ∉ F → p = (pL : EuclideanSpace ℝ (Fin d)))
    (hextraR : ∀ r, (q₀, cR, r) ∈ SupportFamily.family V univ →
      (pR : EuclideanSpace ℝ (Fin d)) ∈ sphere cR r ∧
        ∀ p ∈ V ∩ sphere cR r, p ∉ F → p = (pR : EuclideanSpace ℝ (Fin d)))
    (hsides : ∃ f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
      RegularContacts.contactSpan (RegularManifold.tangent V) (F : Set _) ≤ LinearMap.ker f ∧
      f ((pL : EuclideanSpace ℝ (Fin d)) - q₀) < 0 ∧ 0 < f ((pR : EuclideanSpace ℝ (Fin d)) - q₀)) :
    ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
      ∀ m M : ℝ, 0 < m → 0 < M → ∃ b > (0 : ℝ), ∃ C > (0 : ℝ), ∃ n₀ : ℕ,
        ∀ (rule : RegularTheorem.Selection V d) (μ : Measure (EuclideanSpace ℝ (Fin d)))
          [IsProbabilityMeasure μ], SamplingLaw.OnSupport V δ μ m M → ∀ n ≥ n₀, ∀ y ∈ U,
          Integrable (fun ω => ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
              (closedBall y (b / (n : ℝ) ^ (1 / (δ : ℝ))))).card : ℝ))
              (Measure.pi fun _ : Fin n => μ) ∧
          (∫ ω, ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
              (closedBall y (b / (n : ℝ) ^ (1 / (δ : ℝ))))).card : ℝ)
              ∂(Measure.pi fun _ : Fin n => μ)) ≤ C := by
  classical

  have hcL : cL ∈ {c | ∃ r, (q₀, c, r) ∈ SupportFamily.family V univ} := by
    rw [hcentres]; exact left_mem_segment ℝ cL cR
  have hcR : cR ∈ {c | ∃ r, (q₀, c, r) ∈ SupportFamily.family V univ} := by
    rw [hcentres]; exact right_mem_segment ℝ cL cR
  obtain ⟨rL, hL⟩ := hcL
  obtain ⟨rR, hR⟩ := hcR

  have setOf_extra : ∀ {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (p₁ : V),
      (q₀, c, r) ∈ SupportFamily.family V univ →
      ((p₁ : EuclideanSpace ℝ (Fin d)) ∈ sphere c r ∧
        ∀ p ∈ V ∩ sphere c r, p ∉ F → p = (p₁ : EuclideanSpace ℝ (Fin d))) →
      V ∩ sphere c r = insert (p₁ : EuclideanSpace ℝ (Fin d)) (F : Set _) := by
    intro c r p₁ hB hx
    have hFc := REG.base_subset_sphere hB₀ hF₀ hrep hB
    ext x
    constructor
    · intro hxs
      by_cases hxF : x ∈ F
      · exact Or.inr (Finset.mem_coe.mpr hxF)
      · exact Or.inl (hx.2 x hxs hxF)
    · rintro (rfl | hxF)
      · exact ⟨p₁.2, hx.1⟩
      · exact hFc hxF
  have setL := setOf_extra pL hL (hextraL rL hL)
  have setR := setOf_extra pR hR (hextraR rR hR)
  have sep : pL ≠ pR := by
    obtain ⟨f, -, hfL, hfR⟩ := hsides
    intro h
    rw [h] at hfL
    linarith
  have hrL : 0 ≤ rL := by obtain ⟨-, h, -, -⟩ := hL; exact h
  have hrR : 0 ≤ rR := by obtain ⟨-, h, -, -⟩ := hR; exact h
  have hemL : Disjoint V (ball cL rL) := by obtain ⟨-, -, h, -⟩ := hL; exact h
  have hemR : Disjoint V (ball cR rR) := by obtain ⟨-, -, h, -⟩ := hR; exact h
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  have H := InterfaceProposition.proposition_A_1_uniform atlas hV (by omega) hd q₀ F hrep hcard
    hW cL cR rL rR hrL hrR hne hemL hemR pL pR hpL hpR sep setL setR
    (hord cL rL hL) (hord cR rR hR)
  obtain ⟨U, hUo, hqU, hUi, HU⟩ := H
  refine ⟨U, hUo, hqU, hUi, fun m M hm hM => ?_⟩
  obtain ⟨b, hb, C, hC, hWin⟩ := HU m M hm hM
  refine ⟨b / 2, half_pos hb, C, hC, 1, ?_⟩
  intro rule μ _ hμ n hn y hy
  have hn0 : 0 < n := by omega
  have hs : 0 < (n : ℝ) ^ (1 / (δ : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _
  have hlt : b / 2 / (n : ℝ) ^ (1 / (δ : ℝ)) < b / (n : ℝ) ^ (1 / (δ : ℝ)) :=
    div_lt_div_of_pos_right (half_lt_self hb) hs
  obtain ⟨hint, hle⟩ := hWin rule μ hμ n hn0 y hy
  obtain ⟨hint', hmono⟩ :=
    REG.integrable_closedBall_count hV.isClosed.measurableSet rule μ hμ.1 n y hlt hint
  exact ⟨hint', hmono.trans hle⟩

end Crossings.SoCG
