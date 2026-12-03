-- Affine hyperplane nullity for lifted sites in the axial construction.
import Crossings.SoCG.Supplement.Base

noncomputable section

open Set Filter MeasureTheory Topology Crossings.Secant Crossings.SliceWindowTheorem
  Crossings.SliceWalkUpper Crossings.SliceWalkLower Crossings.SupportSlopes Crossings.SegmentCount
  Crossings.ChartMass Crossings.RegularManifold Crossings.Occupancy
open scoped InnerProductSpace

namespace Crossings.SoCG.ProductLifted

theorem proposition_D_1_lifted {d k : ℕ} {ι : Type*} {V Q : Set (Site (d+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site (k+1)) V ι) (Vcompact : IsCompact V)
    {l r : ℝ} (rangeV : ∀ p ∈ V, axis p ∈ Icc l r)
    (submersion : ∀ p : V, axis (p : Site (d+1)) ∈ Ioo l r →
      ∃ u ∈ tangent V (p : Site (d+1)), axis u ≠ 0)
    (fills : ∀ v ∈ Ioo l r,
      convexHull ℝ {p ∈ V | axis p = v} = convexHull ℝ V ∩ {p | axis p = v})
    (Qcompact : IsCompact Q) (inside : Q ⊆ interior (convexHull ℝ V))
    {I : Set ℝ} (openI : IsOpen I) (levels : I ⊆ Ioo l r) (QI : (axis (d := d)) '' Q ⊆ I)
    {m M lamLo lamHi : ℝ} (hm : 0 < m) (lo : 0 < lamLo) (hi : 0 < lamHi) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ n₀ : ℕ,
      ∀ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Icc l r) →
      (∀ z ∈ Icc l r, m ≤ iteratedDerivWithin 2 h (Icc l r) z ∧
        iteratedDerivWithin 2 h (Icc l r) z ≤ M) →
      ∀ (ν : Measure V) [IsProbabilityMeasure ν],
      (∀ A : Set V, MeasurableSet A → (∀ p ∈ A, axis (p : Site (d+1)) ∈ I) →
        lamLo * ((μH[((k+1 : ℕ) : ℝ)] : Measure V).real A /
          (μH[((k+1 : ℕ) : ℝ)] : Measure V).real univ) ≤ ν.real A ∧
        ν.real A ≤ lamHi * ((μH[((k+1 : ℕ) : ℝ)] : Measure V).real A /
          (μH[((k+1 : ℕ) : ℝ)] : Measure V).real univ)) →
      ∀ (rule : Selection V (fun p => h (axis p)) (d+1)) (n : ℕ), n₀ ≤ n →
      ∀ a b : Site (d+1), segment ℝ a b ⊆ Q →
        (∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ a b)).card : ℝ)
            ∂sampleLaw ν n) ≤ C * (1 + n * |axis b - axis a|) ∧
        (PROD.LiftedHyperplaneNull ν (fun p => h (axis p)) → CoversHull rule n →
          c * (1 + n * |axis b - axis a|) ≤
            ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ a b)).card : ℝ)
              ∂sampleLaw ν n) := by
  obtain ⟨c, hc, C, hC, n₀, H⟩ := proposition_D_1 atlas Vcompact rangeV submersion fills Qcompact
    inside openI levels QI (M := M) hm lo hi
  refine ⟨c, hc, C, hC, n₀, ?_⟩
  intro h hs hcurv ν _ law rule n hn a b seg
  obtain ⟨up, low⟩ := H h hs hcurv ν law rule n hn a b seg
  exact ⟨up, fun lift cov => low (PROD.hyperplaneNull_of_lifted lift) cov⟩

theorem analyticCharts_of_witness {d δ : ℕ} {V : Set (Site (d+1))} (w : PROD.D2Witness d δ V) :
    Crossings.AnalyticHyperplaneManifold.AnalyticCharts (Site δ) V := by
  obtain ⟨ι, atlas, an⟩ := w.analytic_embedded
  intro x
  obtain ⟨i, hi⟩ := atlas.cover x
  exact ⟨atlas.chart i, hi, an i _ ((atlas.chart i).map_target hi)⟩

theorem norm_sq_analytic {n : ℕ} (p : Site n) : AnalyticAt ℝ (fun y : Site n => ‖y‖ ^ 2) p := by
  have eq : (fun y : Site n => ‖y‖ ^ 2) =
      fun y => ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i y) ^ 2 := by
    funext y
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  rw [eq]
  exact Finset.analyticAt_fun_sum _ (fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i : Site n →L[ℝ] ℝ).analyticAt p).fun_pow 2)

theorem lifted_null {d δ : ℕ} {V : Set (Site (d+1))} (w : PROD.D2Witness d δ V) :
    PROD.LiftedHyperplaneNull (normalizedIntrinsic V δ) (fun p => ‖p‖ ^ 2) := by
  intro v t hvt c
  by_cases ht : t = 0
  · subst ht
    have hv : v ≠ 0 := fun hv => hvt (by simp [hv])
    have h0 := w.hyperplanes v hv c
    have hs : MeasurableSet {p : Site (d+1) | ⟪v, p⟫_ℝ = c} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [Measure.map_apply measurable_subtype_coe hs] at h0
    simpa using h0
  · apply w.law_null
    have : ConnectedSpace V := isConnected_iff_connectedSpace.mp w.connected
    let g : Site (d+1) → ℝ := fun y => ⟪v, y⟫_ℝ + t * ‖y‖ ^ 2 - c
    have jet : ∀ p : Site (d+1), AnalyticAt ℝ g p := fun p =>
      (((innerSL ℝ v).analyticAt p).add (analyticAt_const.mul (norm_sq_analytic p))).sub
        analyticAt_const
    have chart := Crossings.AnalyticHyperplaneManifold.from_ambient
      (analyticCharts_of_witness w) g jet
    have witness : ∃ p : V, g p ≠ 0 := by
      by_contra! all
      obtain ⟨h, hs, hcurv, heq⟩ := w.delaunay_height
      have rangeV : ∀ p ∈ V, axis p ∈ Icc (-2:ℝ) 2 := fun p hp =>
        ⟨w.axis_min.2 ⟨p, hp, rfl⟩, w.axis_max.2 ⟨p, hp, rfl⟩⟩
      have slice : ∀ τ : ℝ, ∀ p ∈ V, axis p = τ → ⟪v, p⟫_ℝ = c - t * h τ := by
        intro τ p hp hτ
        have h1 : g p = 0 := all ⟨p, hp⟩
        have h2 := heq p hp
        rw [hτ] at h2
        simp only [g] at h1
        rw [h2] at h1
        linarith
      obtain ⟨q, hq⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr w.full_span
      have ht0 : axis q ∈ Ioo (-2:ℝ) 2 :=
        Crossings.ProductWalkLaw.interior_axis rangeV ⟨q, hq, rfl⟩
      let e0 : Site (d+1) := EuclideanSpace.single 0 1
      have ae0 : axis e0 = 1 := by simp [e0, axis]
      let y : ℝ → Site (d+1) := fun τ => q + (τ - axis q) • e0
      have yaxis : ∀ τ, axis (y τ) = τ := by
        intro τ
        simp only [y, map_add, map_smul, ae0, smul_eq_mul, mul_one]
        ring
      have ycont : Continuous y :=
        continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
      have near : ∀ᶠ τ in 𝓝 (axis q), y τ ∈ interior (convexHull ℝ V) := by
        apply ycont.continuousAt.preimage_mem_nhds
        have : y (axis q) = q := by simp [y]
        rw [this]
        exact isOpen_interior.mem_nhds hq
      let A : ℝ → ℝ := fun τ => (c - ⟪v, q⟫_ℝ - (τ - axis q) * ⟪v, e0⟫_ℝ) / t
      have eqf : h =ᶠ[𝓝 (axis q)] A := by
        filter_upwards [near] with τ hτ
        have lev : τ ∈ Ioo (-2:ℝ) 2 := by
          have := Crossings.ProductWalkLaw.interior_axis rangeV ⟨y τ, hτ, rfl⟩
          rwa [yaxis] at this
        have mem : y τ ∈ convexHull ℝ {p ∈ V | axis p = τ} := by
          rw [w.fills τ lev]
          exact ⟨interior_subset hτ, yaxis τ⟩
        have conv : Convex ℝ {z : Site (d+1) | ⟪v, z⟫_ℝ = c - t * h τ} := by
          have := convex_hyperplane (𝕜 := ℝ) ((innerSL ℝ v).toLinearMap.isLinear) (c - t * h τ)
          simpa using this
        have key : ⟪v, y τ⟫_ℝ = c - t * h τ :=
          convexHull_min (fun p hp => slice τ p hp.1 hp.2) conv mem
        simp only [y, inner_add_right, inner_smul_right] at key
        simp only [A]
        rw [eq_div_iff ht]
        linarith [mul_comm t (h τ)]
      have dA : ∀ τ, HasDerivAt A (-(1 * ⟪v, e0⟫_ℝ) / t) τ := by
        intro τ
        exact ((((hasDerivAt_id τ).sub_const (axis q)).mul_const ⟪v, e0⟫_ℝ).const_sub
          (c - ⟪v, q⟫_ℝ)).div_const t
      have dA' : deriv A = fun _ => -(1 * ⟪v, e0⟫_ℝ) / t := funext fun τ => (dA τ).deriv
      have A2 : iteratedDeriv 2 A (axis q) = 0 := by
        rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, dA', deriv_const]
      have curv := (PROD.curvature_interior (m := 3/2) (M := 3/2) hs
        (fun z hz => by rw [hcurv z hz]; exact ⟨le_rfl, le_rfl⟩) (axis q) ht0).1
      rw [eqf.iteratedDeriv_eq 2, A2] at curv
      norm_num at curv
    have null := Crossings.AnalyticHyperplaneManifold.intrinsic_zeros chart witness
    have eqset : {p : V | ⟪v, (p : Site (d+1))⟫_ℝ + t * ‖(p : Site (d+1))‖ ^ 2 = c} =
        {p : V | g p = 0} := by
      ext p
      simp [g, sub_eq_zero]
    show (μH[(δ : ℝ)] : Measure V)
      {p : V | ⟪v, (p : Site (d+1))⟫_ℝ + t * ‖(p : Site (d+1))‖ ^ 2 = c} = 0
    rw [eqset]
    simpa only [Site, finrank_euclideanSpace_fin] using null

theorem corollary_D_2_lifted (d δ : ℕ) (hd : 3 ≤ d + 1) (hδ : 2 ≤ δ) (hδd : δ ≤ d) :
    ∃ V : Set (Site (d+1)), PROD.D2Witness d δ V ∧
      PROD.LiftedHyperplaneNull (normalizedIntrinsic V δ) (fun p => ‖p‖ ^ 2) := by
  obtain ⟨V, w⟩ := corollary_D_2 d δ hd hδ hδd
  exact ⟨V, w, lifted_null w⟩

theorem coherent_D1 {d k : ℕ} {ι : Type*} {V Q : Set (Site (d+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site (k+1)) V ι) (Vcompact : IsCompact V)
    {l r : ℝ} (rangeV : ∀ p ∈ V, axis p ∈ Icc l r)
    (submersion : ∀ p : V, axis (p : Site (d+1)) ∈ Ioo l r →
      ∃ u ∈ tangent V (p : Site (d+1)), axis u ≠ 0)
    (fills : ∀ v ∈ Ioo l r,
      convexHull ℝ {p ∈ V | axis p = v} = convexHull ℝ V ∩ {p | axis p = v})
    (Qcompact : IsCompact Q) (inside : Q ⊆ interior (convexHull ℝ V))
    {I : Set ℝ} (openI : IsOpen I) (levels : I ⊆ Ioo l r) (QI : (axis (d := d)) '' Q ⊆ I)
    {m M lamLo lamHi : ℝ} (hm : 0 < m) (lo : 0 < lamLo) (hi : 0 < lamHi) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ n₀ : ℕ,
      ∀ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Icc l r) →
      (∀ z ∈ Icc l r, m ≤ iteratedDerivWithin 2 h (Icc l r) z ∧
        iteratedDerivWithin 2 h (Icc l r) z ≤ M) →
      ∃ rule : Selection V (fun p => h (axis p)) (d+1),
        (∀ n, CoversHull rule n) ∧
        (∀ n (ω : Fin n → V) i, i ∈ rule.cells n ω →
          AffineIndependent ℝ (fun j : i => points ω j)) ∧
        (∀ n (ω : Fin n → V), ∀ i ∈ rule.cells n ω, ∀ j ∈ rule.cells n ω, i ≠ j →
          region ω i ∩ region ω j = region ω (i ∩ j) ∧
          Disjoint (interior (region ω i)) (interior (region ω j))) ∧
        ∀ (ν : Measure V) [IsProbabilityMeasure ν],
        (∀ A : Set V, MeasurableSet A → (∀ p ∈ A, axis (p : Site (d+1)) ∈ I) →
          lamLo * ((μH[((k+1 : ℕ) : ℝ)] : Measure V).real A /
            (μH[((k+1 : ℕ) : ℝ)] : Measure V).real univ) ≤ ν.real A ∧
          ν.real A ≤ lamHi * ((μH[((k+1 : ℕ) : ℝ)] : Measure V).real A /
            (μH[((k+1 : ℕ) : ℝ)] : Measure V).real univ)) →
        Crossings.SliceGeneralPosition.HyperplaneNull (ν.map ((↑) : V → Site (d+1))) →
        ∀ n : ℕ, n₀ ≤ n → ∀ a b : Site (d+1), segment ℝ a b ⊆ Q →
          c * (1 + n * |axis b - axis a|) ≤
            (∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i))
              (segment ℝ a b)).card : ℝ) ∂sampleLaw ν n) ∧
          (∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i))
              (segment ℝ a b)).card : ℝ) ∂sampleLaw ν n) ≤ C * (1 + n * |axis b - axis a|) := by
  obtain ⟨c, hc, C, hC, n₀, H⟩ := proposition_D_1 atlas Vcompact rangeV submersion fills Qcompact
    inside openI levels QI (M := M) hm lo hi
  refine ⟨c, hc, C, hC, n₀, ?_⟩
  intro h hs hcurv
  obtain ⟨p0⟩ := ‹Nonempty V›
  have lr : l ≤ r := (rangeV p0 p0.2).1.trans (rangeV p0 p0.2).2
  obtain ⟨R, cov, -, ind, comp⟩ := Crossings.SoCG.CoherentWeighted.interval_selection V
    (axis (d := d)) axis.continuous lr rangeV hs.continuousOn (finrank_euclideanSpace_fin)
  refine ⟨R, cov, ind, fun n ω i hi j hj ne => ⟨(comp n ω i hi j hj ne).1,
    (comp n ω i hi j hj ne).2.2.2⟩, ?_⟩
  intro ν _ law hyp n hn a b seg
  obtain ⟨up, low⟩ := H h hs hcurv ν law R n hn a b seg
  exact ⟨low hyp (cov n), up⟩

theorem triaxial_pos : ∀ i, 0 < ExperimentalEllipsoids.triaxialAxes i := by
  intro i; fin_cases i <;> norm_num [ExperimentalEllipsoids.triaxialAxes]

theorem triaxial_short : ∀ i : Fin 2,
    ExperimentalEllipsoids.triaxialAxes 0 < ExperimentalEllipsoids.triaxialAxes i.succ := by
  intro i; fin_cases i <;> norm_num [ExperimentalEllipsoids.triaxialAxes]

theorem triaxial_regular_queries :
    ∀ t ∈ ExperimentalEllipsoids.longT,
      ExperimentalEllipsoids.line t ∈ RegularManifold.regular
        (Crossings.RigidRegular.movedAtlas (AffineIsometryEquiv.refl ℝ ExperimentalEllipsoids.Space)
          (Crossings.EllipsoidAtlas.atlas ExperimentalEllipsoids.triaxialAxes triaxial_pos)) := by
  intro t ht
  have h := proposition_D_4 (k := 2) (by norm_num) ExperimentalEllipsoids.triaxialAxes triaxial_pos
    triaxial_short (AffineIsometryEquiv.refl ℝ ExperimentalEllipsoids.Space)
  apply h.2.2.1
  simp only [AffineIsometryEquiv.coe_refl, Set.image_id_eq, id_eq]
  rw [Crossings.EllipsoidBody.interior_solid ExperimentalEllipsoids.triaxialAxes triaxial_pos]
  change (∑ i : Fin 3, (ExperimentalEllipsoids.line t i / ExperimentalEllipsoids.triaxialAxes i) ^ 2) < 1
  rcases ht with ⟨lo, hi⟩
  simp [Fin.sum_univ_three, ExperimentalEllipsoids.line, ExperimentalEllipsoids.triaxialAxes]
  nlinarith [mul_nonneg (show 0 ≤ t + 247/500 by linarith) (show 0 ≤ 353/500 - t by linarith)]

end Crossings.SoCG.ProductLifted
