-- Crossings for a generic embedding and the geometry of supporting contacts.
import Crossings.SoCG.ContactMultiplicity
import Crossings.SoCG.REG
import Crossings.SoCG.GEN
import Mathlib.Topology.Baire.Lemmas

noncomputable section
namespace Crossings.SoCG.GenericCombined

open Set Filter Function MeasureTheory MeasureTheory.Measure Metric
open Crossings.Secant (Site)
open Crossings.GenericManifoldTheorem (SmoothEmbedding chart centers covers coordinates)
open scoped ENNReal NNReal Topology ContDiff Manifold

theorem dimH_empty_nonneg {d : ℕ} : dimH (∅ : Set (Site d)) = 0 := dimH_empty

theorem deficient_empty_of_large {δ k : ℕ} {V : Set (Site (k+1))} {I : Type*}
    (A : RegularManifold.EmbeddedAtlas (Site (δ+1)) V I) (table : ContactDimensions.Table A)
    (r : ℕ) (big : 2 * (k+1) ≤ (r+1)*((δ+1)+1)) :
    SubcriticalSecantsPhysical.bad r V = ∅ := by
  rcases (SubcriticalSecantsPhysical.bad r V).eq_empty_or_nonempty with h | h
  · exact h
  · have hr := table.2.2.1 r h
    have hc : (r+1)*((δ+1)+1) ≤ 2*(k+1)-1 := (table.2.1 r hr).2 h
    exfalso
    generalize (r+1)*((δ+1)+1) = c at big hc
    omega

theorem ae_avoid_sigma_closed {k : ℕ} (C : ℕ → Set (Site (k+1))) (hC : ∀ n, IsClosed (C n))
    (hzero : μH[(k:ℝ)] (⋃ n, C n) = 0) :
    (volume.prod volume) (badEndpoints (⋃ n, C n)) = 0 := by
  have sub : badEndpoints (⋃ n, C n) ⊆ ⋃ n, badEndpoints (C n) := by
    rintro p ⟨t, ht⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨n, t, hn⟩
  exact measure_mono_null sub (measure_iUnion_null fun n =>
    badEndpoints_null_of_hausdorff_null (hC n) (measure_mono_null (subset_iUnion C n) hzero))

theorem degenerate_avoided {δ k : ℕ} {V : Set (Site (k+1))} {I : Type*}
    (A : RegularManifold.EmbeddedAtlas (Site (δ+1)) V I) (compact : IsCompact V)
    (table : ContactDimensions.Table A) (hk : 1 ≤ k) :
    (volume.prod volume) (badEndpoints (interior (convexHull ℝ V) ∩
      OrdinaryLocus.exceptional A.chart univ)) = 0 := by
  obtain ⟨C, hC, hCU, hcov, -⟩ :=
    (isOpen_interior (s := convexHull ℝ V)).exists_iUnion_isClosed
  have hCc : ∀ n, IsCompact (C n) := fun n =>
    Metric.isCompact_of_isClosed_isBounded (hC n)
      ((isBounded_convexHull.mpr compact.isBounded).subset ((hCU n).trans interior_subset))
  have hEc : ∀ n, IsCompact (OrdinaryLocus.exceptional A.chart (C n)) := fun n =>
    OrdinaryLocus.isCompact_exceptional A.chart A.smooth compact (hCc n) (hCU n)
  have hE0 : ∀ n, μH[(k:ℝ)] (OrdinaryLocus.exceptional A.chart (C n)) = 0 := by
    intro n
    have hlt : dimH (OrdinaryLocus.exceptional A.chart (C n)) < ((k:ℝ≥0) : ℝ≥0∞) := by
      refine (table.1 (C n)).trans_lt ?_
      rw [ENNReal.coe_natCast]
      exact_mod_cast (by omega : k - 1 < k)
    have := hausdorffMeasure_of_dimH_lt hlt
    rwa [NNReal.coe_natCast] at this
  have sub : badEndpoints (interior (convexHull ℝ V) ∩ OrdinaryLocus.exceptional A.chart univ) ⊆
      ⋃ n, badEndpoints (OrdinaryLocus.exceptional A.chart (C n)) := by
    rintro p ⟨t, hin, ⟨c, r, hf, rest⟩⟩
    rw [← hcov] at hin
    obtain ⟨n, hn⟩ := mem_iUnion.mp hin
    exact mem_iUnion.mpr ⟨n, t, c, r, ⟨hn, hf.2⟩, rest⟩
  exact measure_mono_null sub (measure_iUnion_null fun n =>
    badEndpoints_null_of_hausdorff_null (hEc n).isClosed (hE0 n))

theorem degenerate_avoided_ae {δ k : ℕ} {V : Set (Site (k+1))} {I : Type*}
    (A : RegularManifold.EmbeddedAtlas (Site (δ+1)) V I) (compact : IsCompact V)
    (table : ContactDimensions.Table A) (hk : 1 ≤ k) :
    ∀ᵐ ab : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      ab.1 ∈ interior (convexHull ℝ V) → ab.2 ∈ interior (convexHull ℝ V) →
      Disjoint (segment ℝ ab.1 ab.2) (OrdinaryLocus.exceptional A.chart univ) := by
  have h0 := degenerate_avoided A compact table hk
  have havoid : ∀ᵐ p ∂(volume.prod volume), p ∉ badEndpoints (interior (convexHull ℝ V) ∩
      OrdinaryLocus.exceptional A.chart univ) := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_mem_eq] using h0
  filter_upwards [havoid] with p hp ha hb
  rw [Set.disjoint_left]
  intro q hq hqE
  have hqK := (convex_convexHull ℝ V).interior.segment_subset ha hb hq
  rw [segment_eq_image'] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  exact hp ⟨⟨t, ht⟩, hqK, hqE⟩

theorem deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ} (hmin : IsLocalMin f x₀)
    (hc : ContinuousAt f x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra hneg'
  have hneg : deriv (deriv f) x₀ < 0 := not_le.mp hneg'
  have hd : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀ :=
    (differentiableAt_of_deriv_ne_zero hneg.ne).hasDerivAt
  have hs : Tendsto (slope (deriv f) x₀) (𝓝[>] x₀) (𝓝 (deriv (deriv f) x₀)) :=
    hdd.tendsto_slope.mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  have hmin' : ∀ᶠ y in 𝓝 x₀, f x₀ ≤ f y := hmin
  have hright : ∀ᶠ y in 𝓝[>] x₀, deriv f y < 0 ∧ f x₀ ≤ f y := by
    filter_upwards [hs.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin,
      hmin'.filter_mono nhdsWithin_le_nhds] with y hy hy' hfy
    refine ⟨?_, hfy⟩
    have hpos : 0 < y - x₀ := sub_pos.mpr hy'
    rw [slope_def_field, hd, sub_zero] at hy
    by_contra h
    have := div_nonneg (not_lt.mp h) hpos.le
    linarith
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  have hu' : x₀ < u := hu
  obtain ⟨y, hxy, hyu⟩ : ∃ y, x₀ < y ∧ y < u := ⟨(x₀ + u) / 2, by linarith, by linarith⟩
  have hdiff : ∀ z ∈ Ioo x₀ u, DifferentiableAt ℝ f z := fun z hz =>
    differentiableAt_of_deriv_ne_zero (hsub hz).1.ne
  have hcont : ContinuousOn f (Icc x₀ y) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h | h
    · rw [← h]; exact hc.continuousWithinAt
    · exact (hdiff z ⟨h, lt_of_le_of_lt hz.2 hyu⟩).continuousAt.continuousWithinAt
  have hdon : DifferentiableOn ℝ f (Ioo x₀ y) := fun z hz =>
    (hdiff z ⟨hz.1, hz.2.trans hyu⟩).differentiableWithinAt
  obtain ⟨c, hc', hceq⟩ := exists_deriv_eq_slope f hxy hcont hdon
  have hcneg : deriv f c < 0 := (hsub ⟨hc'.1, hc'.2.trans hyu⟩).1
  have hfy : f x₀ ≤ f y := (hsub ⟨hxy, hyu⟩).2
  rw [hceq] at hcneg
  have hp : 0 < y - x₀ := sub_pos.mpr hxy
  have hlt : f y - f x₀ < 0 := by
    by_contra h
    have := div_nonneg (not_lt.mp h) hp.le
    linarith
  linarith

theorem curvature_nonneg_of_lineMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {u₀ v : E} (hmin : IsLocalMin (fun t : ℝ => g (u₀ + t • v)) 0)
    (hg : ContDiffAt ℝ 2 g u₀) : 0 ≤ fderiv ℝ (fderiv ℝ g) u₀ v v := by
  let L : ℝ → E := fun t => u₀ + t • v
  have hL : ∀ t, HasDerivAt L v t := fun t => by
    have h := ((hasDerivAt_id t).smul_const v).const_add u₀
    rw [one_smul] at h
    exact h
  have hL0 : L 0 = u₀ := by simp [L]
  have hLc : Continuous L := by fun_prop
  have hT : Tendsto L (𝓝 0) (𝓝 u₀) := by
    have := hLc.tendsto 0
    rwa [hL0] at this
  have hdiff : ∀ᶠ y in 𝓝 u₀, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) u₀ :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hφmin : IsLocalMin (g ∘ L) 0 := hmin
  have hφc : ContinuousAt (g ∘ L) 0 := by
    have : ContinuousAt g (L 0) := by rw [hL0]; exact hg.continuousAt
    exact this.comp hLc.continuousAt
  have key := deriv2_nonneg_of_isLocalMin hφmin hφc
  have hderiv : deriv (g ∘ L) =ᶠ[𝓝 0] fun t => fderiv ℝ g (L t) v := by
    filter_upwards [hT.eventually hdiff] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hL t)).deriv
  have hc : HasDerivAt (fun t => fderiv ℝ g (L t)) (fderiv ℝ (fderiv ℝ g) u₀ v) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) u₀) (L 0) := by
      rw [hL0]; exact hfd.hasFDerivAt
    exact h1.comp_hasDerivAt 0 (hL 0)
  have hcv : HasDerivAt (fun t => fderiv ℝ g (L t) v) (fderiv ℝ (fderiv ℝ g) u₀ v v) 0 := by
    simpa using hc.clm_apply (hasDerivAt_const (0:ℝ) v)
  rw [hderiv.deriv_eq, hcv.deriv] at key
  exact key

theorem contact_curvature_nonneg {d δ : ℕ} {V : Set (Site d)}
    (e : OpenPartialHomeomorph (Site δ) V) (hs : ContDiffOn ℝ 2 (fun x => (e x : Site d)) e.source)
    {c : Site d} {R : ℝ} (empty : Disjoint V (ball c R)) {x : Site δ} (hx : x ∈ e.source)
    (contact : ((e x : V) : Site d) ∈ sphere c R) (u : Site δ) :
    0 ≤ OrdinaryPower.curvature (OrdinaryPower.chartPower (fun y => (e y : Site d)))
      ((c, R), x) ((0 : Site d × ℝ), u) := by
  have hR : 0 ≤ R := by
    have h := mem_sphere.mp contact
    rw [← h]; exact dist_nonneg
  have hg := OrdinaryPower.chartPower_contDiffAt (φ := fun y => (e y : Site d)) (c, R) x
    (hs.contDiffAt (e.open_source.mem_nhds hx))
  apply curvature_nonneg_of_lineMin _ hg
  have hline : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • u) := by fun_prop
    simpa using this.tendsto 0
  have h0 : OrdinaryPower.chartPower (fun y => (e y : Site d))
      (((c, R), x) + (0:ℝ) • (((0 : Site d × ℝ), u))) = 0 := by
    have h := mem_sphere.mp contact
    rw [dist_eq_norm] at h
    simp [OrdinaryPower.chartPower, h]
  filter_upwards [hline.eventually (e.open_source.mem_nhds hx)] with t ht
  rw [h0]
  have hout : ((e (x + t • u) : V) : Site d) ∉ ball c R :=
    Set.disjoint_left.mp empty (e (x + t • u)).property
  have hge : R ≤ ‖((e (x + t • u) : V) : Site d) - c‖ := by
    rw [← dist_eq_norm]; simpa [mem_ball, not_lt] using hout
  have hsq : R ^ 2 ≤ ‖((e (x + t • u) : V) : Site d) - c‖ ^ 2 := pow_le_pow_left₀ hR hge 2
  simp only [OrdinaryPower.chartPower, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero]
  linarith

theorem G_before_bounds {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X]
    (hδ : 1 ≤ δ) (hδd : δ < d) (base : SmoothEmbedding δ d X) :
    ∀ᶠ p in residual (SmoothEmbedding δ d X), ∃ G : Set (Site d),
      ∀ m M : ℝ, 0 < m → 0 < M → ∀ Q ⊆ G, IsCompact Q →
        ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) d)
          (μ : Measure (Site d)) [IsProbabilityMeasure μ],
          SamplingLaw.OnSupport (range p.f) δ μ m M →
          ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ Q →
            RegularTheorem.expected rule μ n a b ≤
              C * (1 + dist a b * (n:ℝ) ^ (1 / (δ:ℝ))) := by
  filter_upwards [Crossings.SoCG.theorem_1_1 hδ hδd base] with p hp
  obtain ⟨G, -, -, -, est, -⟩ := hp
  exact ⟨G, fun m M hm hM Q hQ hc => est Q hQ hc m M hm hM⟩

theorem generic_combined_full {δ k : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Site (δ+1)) X] [IsManifold 𝓘(ℝ, Site (δ+1)) ∞ X]
    (dim : δ+1 < k+1) (base : SmoothEmbedding (δ+1) (k+1) X) :
    ∀ᶠ p in residual (SmoothEmbedding (δ+1) (k+1) X),
      (∃ G : Set (Site (k+1)), IsOpen G ∧ G ⊆ interior (convexHull ℝ (range p.f)) ∧
        μH[(((k+1) - 1 : ℕ) : ℝ)] (interior (convexHull ℝ (range p.f)) \ G) = 0 ∧
        (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0 < m → 0 < M →
          ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) (k+1))
            (μ : Measure (Site (k+1))) [IsProbabilityMeasure μ],
            SamplingLaw.OnSupport (range p.f) (δ+1) μ m M →
            ∀ n ≥ N, ∀ a b : Site (k+1), segment ℝ a b ⊆ Q →
              RegularTheorem.expected rule μ n a b ≤
                C * (1 + dist a b * (n:ℝ) ^ (1 / ((δ+1 : ℕ) : ℝ)))) ∧
        ∀ᵐ q : Site (k+1) × Site (k+1) ∂(volume.prod volume),
          q.1 ∈ interior (convexHull ℝ (range p.f)) →
          q.2 ∈ interior (convexHull ℝ (range p.f)) → segment ℝ q.1 q.2 ⊆ G) ∧
      ContactMultiplicity.ContactBound (range p.f) ∧
      ContactDimensions.Table (ContactDomains.imageAtlas (chart (δ:=δ+1) (S:=centers (δ+1) X))
        (covers (δ:=δ+1)) (coordinates p)) := by
  filter_upwards [Crossings.SoCG.theorem_1_1 (by omega) dim base,
    ContactMultiplicity.generic_contact_bound (δ:=δ) (k:=k) (M:=X),
    ContactDimensions.generic_table (X := X) dim] with p h0 h1 h2
  obtain ⟨G, op, sub, null, est, pairs⟩ := h0
  refine ⟨⟨G, op, sub, null, est, ?_⟩, h1, h2⟩
  filter_upwards [pairs] with q hq ha hb
  exact (hq ha hb).1

end Crossings.SoCG.GenericCombined
