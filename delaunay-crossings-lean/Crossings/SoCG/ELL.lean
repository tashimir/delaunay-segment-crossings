-- Crossing counts along ellipsoid axes.
import Crossings.AxialSpheroidTheorem
import Crossings.EllipsoidTheorem
import Crossings.SliceWalkLower
import Crossings.SupportFamily
import Crossings.SphereSupport
import Crossings.MeasurableSimplices
import Crossings.WindowWalk
import Crossings.SamplingLaw

noncomputable section

namespace Crossings.SoCG.ELL

open Set Metric MeasureTheory
open Crossings.SupportSlopes Crossings.SphereSupport Crossings.SupportFamily
open Crossings.SliceWalkUpper Crossings.SliceWalkLower Crossings.WindowWalk
open Crossings.MeasurableSimplices Crossings.SegmentCount Crossings.Occupancy
open scoped InnerProductSpace

section Rule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def LowerFace {V : Set E} {n : ℕ} (ω : Fin n → V) (i : Finset (Fin n)) : Prop :=
  ∃ φ : Plane E, IsSupport (range (points ω)) (fun p => ‖p‖ ^ 2) φ ∧
    ∀ j ∈ i, points ω j ∈ contacts (range (points ω)) (fun p => ‖p‖ ^ 2) φ

def PlaneCond {n : ℕ} (i : Finset (Fin n)) (x : Fin n → E) (g : E × ℝ) : Prop :=
  (∀ j, ⟪g.1, x j⟫_ℝ + g.2 ≤ ‖x j‖ ^ 2) ∧ ∀ j ∈ i, ⟪g.1, x j⟫_ℝ + g.2 = ‖x j‖ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lowerFace_iff {V : Set E} {n : ℕ} (ω : Fin n → V) (i : Finset (Fin n)) :
    LowerFace ω i ↔ ∃ g : E × ℝ, PlaneCond i (points ω) g := by
  constructor
  · rintro ⟨φ, hs, hc⟩
    exact ⟨(φ.grad, φ.intercept), fun j => hs _ (mem_range_self j), fun j hj => (hc j hj).2⟩
  · rintro ⟨g, hs, hc⟩
    refine ⟨⟨g.1, g.2⟩, ?_, fun j hj => ⟨mem_range_self j, hc j hj⟩⟩
    rintro _ ⟨j, rfl⟩
    exact hs j

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isClosed_planeCond {n : ℕ} (i : Finset (Fin n)) :
    IsClosed {p : (Fin n → E) × (E × ℝ) | PlaneCond i p.1 p.2} := by
  have h1 : IsClosed {p : (Fin n → E) × (E × ℝ) |
      ∀ j, ⟪p.2.1, p.1 j⟫_ℝ + p.2.2 ≤ ‖p.1 j‖ ^ 2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : (Fin n → E) × (E × ℝ) |
      ∀ j ∈ i, ⟪p.2.1, p.1 j⟫_ℝ + p.2.2 = ‖p.1 j‖ ^ 2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  exact h1.inter h2

omit [MeasurableSpace E] [BorelSpace E] in

theorem isClosed_bounded_planeCond {n : ℕ} (i : Finset (Fin n)) (m : ℝ) :
    IsClosed {x : Fin n → E | ∃ g ∈ closedBall (0 : E × ℝ) m, PlaneCond i x g} := by
  have : CompactSpace (closedBall (0 : E × ℝ) m) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : IsClosed {p : (Fin n → E) × closedBall (0 : E × ℝ) m | PlaneCond i p.1 (p.2 : E × ℝ)} :=
    (isClosed_planeCond i).preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext x
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨(x, ⟨g, hg⟩), h, rfl⟩
  · rintro ⟨⟨y, g⟩, h, rfl⟩
    exact ⟨g, g.2, h⟩

theorem measurableSet_planeCond {n : ℕ} (i : Finset (Fin n)) :
    MeasurableSet {x : Fin n → E | ∃ g : E × ℝ, PlaneCond i x g} := by
  have hU : {x : Fin n → E | ∃ g : E × ℝ, PlaneCond i x g} =
      ⋃ m : ℕ, {x | ∃ g ∈ closedBall (0 : E × ℝ) m, PlaneCond i x g} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨g, h⟩
      obtain ⟨m, hm⟩ := exists_nat_ge ‖g‖
      exact ⟨m, g, mem_closedBall_zero_iff.mpr hm, h⟩
    · rintro ⟨_, g, _, h⟩
      exact ⟨g, h⟩
  rw [hU]
  exact MeasurableSet.iUnion fun m => (isClosed_bounded_planeCond i m).measurableSet

theorem measurableSet_lowerCells (V : Set E) (d n : ℕ) (i : Finset (Fin n)) :
    MeasurableSet {ω : Fin n → V | i.card = d + 1 ∧ LowerFace ω i} := by
  have hmeas : Measurable (points (V := V) (n := n)) :=
    Measurable.of_eval (fun j => measurable_subtype_coe.comp (measurable_pi_apply j))
  have h : {ω : Fin n → V | i.card = d + 1 ∧ LowerFace ω i} =
      {_ω : Fin n → V | i.card = d + 1} ∩ points ⁻¹' {x | ∃ g : E × ℝ, PlaneCond i x g} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, lowerFace_iff]
  rw [h]
  exact (MeasurableSet.const _).inter (hmeas (measurableSet_planeCond i))

open Classical in

def delaunayRule (V : Set E) (d : ℕ) : Selection V (fun p : E => ‖p‖ ^ 2) d where
  cells n ω := Finset.univ.filter (fun i => i.card = d + 1 ∧ LowerFace ω i)
  decision n i := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using measurableSet_lowerCells V d n i
  size n ω i hi := (Finset.mem_filter.mp hi).2.1
  lower n ω i hi := (Finset.mem_filter.mp hi).2.2

open Classical in
theorem mem_cells_iff (V : Set E) (d n : ℕ) (ω : Fin n → V) (i : Finset (Fin n)) :
    i ∈ (delaunayRule V d).cells n ω ↔ i.card = d + 1 ∧ LowerFace ω i :=
  Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [MeasurableSpace E] [BorelSpace E] in

theorem interior_affineSpan_small {n : ℕ} {d : ℕ} (hd : Module.finrank ℝ E = d)
    (x : Fin n → E) (I : Finset (Fin n)) (hI : I.card ≤ d) :
    interior ((affineSpan ℝ (x '' (I : Set (Fin n))) : AffineSubspace ℝ E) : Set E) = ∅ := by
  classical
  by_contra hne
  have hne' := Set.nonempty_iff_ne_empty.mpr hne
  have htop : affineSpan ℝ (x '' (I : Set (Fin n))) = ⊤ := by
    have h := ((affineSpan ℝ (x '' (I : Set (Fin n)))).convex.interior_nonempty_iff_affineSpan_eq_top).mp hne'
    rwa [AffineSubspace.affineSpan_coe] at h
  rcases Nat.eq_zero_or_eq_succ_pred I.card with h0 | hpos
  · have hI0 : I = ∅ := Finset.card_eq_zero.mp h0
    subst hI0
    simp only [Finset.coe_empty, image_empty, AffineSubspace.span_empty] at htop
    exact bot_ne_top htop
  · have hle := finrank_vectorSpan_image_finset_le (k := ℝ) x I hpos
    have hv : vectorSpan ℝ (x '' (I : Set (Fin n))) = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    rw [Finset.coe_image, hv, finrank_top, hd] at hle
    omega

theorem delaunayRule_covers (V : Set E) {d : ℕ} (hd : Module.finrank ℝ E = d) (n : ℕ) :
    CoversHull (delaunayRule V d) n := by
  classical
  intro ω q hq
  set S : Set E := range (points ω) with hS
  have hSfin : S.Finite := Set.finite_range _
  let G : Set (Finset (Fin n)) :=
    {i | i ∈ (delaunayRule V d).cells n ω ∧ (interior (region ω i)).Nonempty}
  let U : Set E := ⋃ i ∈ G, region ω i
  have hU : IsClosed U := by
    refine Set.Finite.isClosed_biUnion (Set.toFinite G) fun i _ => ?_
    have hc : IsCompact (convexHull ℝ ((sampledVertices i (points ω) : Finset E) : Set E)) :=
      (Finset.finite_toSet _).isCompact_convexHull ℝ
    exact hc.isClosed

  have key : ∀ q' ∈ interior (convexHull ℝ S),
      (∀ I : Finset (Fin n), I.card ≤ d → q' ∉ (affineSpan ℝ (points ω '' (I : Set (Fin n))) : Set E)) →
      q' ∈ U := by
    intro q' hq' hgen
    obtain ⟨c, r, hfam⟩ := exists_ball_at hSfin.isCompact hq'
    obtain ⟨-, hr, hdisj, hmem⟩ : q' ∈ ({q'} : Set E) ∧ 0 ≤ r ∧ Disjoint S (ball c r) ∧
        q' ∈ convexHull ℝ (S ∩ sphere c r) := hfam
    obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hmem
    have hzS : ∀ t, ∃ j, points ω j = z t := fun t => (hz ⟨t, rfl⟩).1
    choose J hJ using hzS
    have hJinj : Function.Injective J := by
      intro s t hst
      apply hai.injective
      rw [← hJ s, ← hJ t, hst]
    let I : Finset (Fin n) := Finset.univ.image J
    have hIcard : I.card = Fintype.card ι := by
      simp only [I, Finset.card_image_of_injective _ hJinj, Finset.card_univ]
    have hIpts : points ω '' (I : Set (Fin n)) = range z := by
      rw [show (I : Set (Fin n)) = range J by simp [I], ← range_comp]
      congr 1
      funext t
      exact hJ t
    have hreg : region ω I = convexHull ℝ (range z) := by
      change convexHull ℝ ((sampledVertices I (points ω) : Finset E) : Set E) = _
      rw [sampledVertices, Finset.coe_image, hIpts]
    have hq'z : q' ∈ convexHull ℝ (range z) := by
      rw [← hwz]
      exact (convex_convexHull ℝ _).sum_mem (fun t _ => (hw t).le) hw1
        (fun t _ => subset_convexHull ℝ _ (mem_range_self t))
    have hcard : Fintype.card ι = d + 1 := by
      have hle : Fintype.card ι ≤ d + 1 := by
        have h1 := hai.card_le_finrank_succ
        have h2 := Submodule.finrank_le (vectorSpan ℝ (range z))
        omega
      by_contra hne
      have hlt : I.card ≤ d := by omega
      exact hgen I hlt (by rw [hIpts]; exact convexHull_subset_affineSpan _ hq'z)
    have hlf : LowerFace ω I := by
      refine ⟨powerPlane c (r ^ 2), ?_, ?_⟩
      · exact (support_iff_empty_ball S c hr).mpr hdisj
      · intro j hj
        have hce := contacts_eq_sphere S c hr
        change points ω j ∈ contacts S height (powerPlane c (r ^ 2))
        rw [hce]
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hj
        rw [hJ t]
        exact hz ⟨t, rfl⟩
    have hsel : I ∈ (delaunayRule V d).cells n ω :=
      (mem_cells_iff V d n ω I).mpr ⟨hIcard.trans hcard, hlf⟩
    have hint : (interior (region ω I)).Nonempty := by
      rw [hreg, interior_convexHull_nonempty_iff_affineSpan_eq_top]
      exact hai.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [hcard, hd])
    have hIG : I ∈ (delaunayRule V d).cells n ω ∧ (interior (region ω I)).Nonempty := ⟨hsel, hint⟩
    have hqI : q' ∈ region ω I := by
      rw [hreg]
      exact hq'z
    exact mem_biUnion (x := I) hIG hqI

  let B : {I : Finset (Fin n) // I.card ≤ d} → Set E :=
    fun I => (affineSpan ℝ (points ω '' (I.1 : Set (Fin n))) : Set E)
  have hBc : ∀ I, IsClosed (B I) := fun I => AffineSubspace.closed_of_finiteDimensional _
  have hdense : Dense (⋂ I, (B I)ᶜ) :=
    dense_iInter_of_isOpen (fun I => (hBc I).isOpen_compl)
      (fun I => interior_eq_empty_iff_dense_compl.mp (interior_affineSpan_small hd _ I.1 I.2))
  have hqU : q ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q', ⟨hq'b, hq'i⟩, hq'g⟩ :=
      hdense.inter_open_nonempty (ball q ε ∩ interior (convexHull ℝ S))
        (isOpen_ball.inter isOpen_interior) ⟨q, mem_ball_self hε, hq⟩
    refine ⟨q', key q' hq'i fun I hI hmem => (mem_iInter.mp hq'g ⟨I, hI⟩) hmem, ?_⟩
    rw [dist_comm]
    exact hq'b
  rw [hU.closure_eq] at hqU
  obtain ⟨i, ⟨hi, hint⟩, hqi⟩ := mem_iUnion₂.mp hqU
  exact ⟨i, hi, hint, hqi⟩

end Rule

section Integrable

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem integrable_count {V : Set F} (hV : MeasurableSet V) {d : ℕ}
    (rule : RegularTheorem.Selection V d) (μ : Measure F) [IsProbabilityMeasure μ]
    (hμ : μ Vᶜ = 0) (n : ℕ) (a b : F) :
    Integrable (fun ω => ((hits (rule.cells n ω) (fun s => interior (simplex s))
      (segment ℝ a b)).card : ℝ)) (sampleLaw μ n) := by
  classical
  obtain ⟨-, ms⟩ := measurable_ball_and_segment_counts (fun I : Finset (Fin n) => I)
    (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)
  have meas := (aemeasurable_restrict_of_measurable_subtype
    (f := fun ω => ((hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ))
    (μ := sampleLaw μ n) (measurableSet_samplesIn hV n) (ms a b)).aestronglyMeasurable
  rw [Measure.restrict_eq_self_of_ae_mem (ae_samplesIn μ hμ n)] at meas
  refine Integrable.of_bound meas ((2 : ℝ) ^ n) ?_
  filter_upwards [ae_samplesIn μ hμ n] with ω hω
  have h1 : (hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card ≤
      (rule.cells n ω).card := Finset.card_filter_le _ _
  have h2 : rule.cells n ω ⊆ (rule.index n ω).image (fun I => sampledVertices I ω) := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := (rule.encodes n ω hω s).mp hs
    exact Finset.mem_image_of_mem _ hI
  have h3 : (rule.index n ω).card ≤ 2 ^ n := by
    simpa [Fintype.card_finset] using Finset.card_le_univ (rule.index n ω)
  have hb : (hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card ≤ 2 ^ n :=
    h1.trans ((Finset.card_le_card h2).trans (Finset.card_image_le.trans h3))
  rw [Real.norm_natCast]
  exact_mod_cast hb

end Integrable

theorem spheroid_bounds_of_eq (k : ℕ) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ n₀ : ℕ, ∀ (a R : ℝ) (ha : 0 < a) (hR : a < R)
      (X : Set (EuclideanSpace ℝ (Fin (k+2)))),
      Crossings.AxialSpheroid.stretch (k+1) R a (ha.trans hR) ha ''
        Crossings.AxialSpheroid.unit (k+1) = X →
      IsProbabilityMeasure (ChartMass.normalizedIntrinsic X (k+1)) ∧
      ∀ (rule : Selection X (fun p => ‖p‖ ^ 2) (k+2)) (n : ℕ), n₀ ≤ n → CoversHull rule n →
      ∀ u v : EuclideanSpace ℝ (Fin (k+2)),
        (∀ p ∈ segment ℝ u v, Crossings.AxialSpheroidTheorem.quadratic R a p ≤ κ ^ 2) →
        c * (1 + n * (|v 0 - u 0| / R)) ≤
          ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ u v)).card : ℝ)
            ∂sampleLaw (ChartMass.normalizedIntrinsic X (k+1)) n ∧
        ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ u v)).card : ℝ)
            ∂sampleLaw (ChartMass.normalizedIntrinsic X (k+1)) n ≤
          C * (1 + n * (|v 0 - u 0| / R)) := by
  obtain ⟨c, hc, C, hC, N, h⟩ := Crossings.AxialSpheroidTheorem.corollary_4_3 k hκ hκ1
  refine ⟨c, hc, C, hC, N, fun a R ha hR X hX => ?_⟩
  subst hX
  exact h a R ha hR

theorem axis_eq_single (k : ℕ) :
    Crossings.EllipsoidTheorem.axis k = EuclideanSpace.single (0 : Fin (k+1)) (1 : ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Crossings.EllipsoidTheorem.axis]
  · simp [Crossings.EllipsoidTheorem.axis, Fin.succ_ne_zero]

end Crossings.SoCG.ELL

namespace Crossings.SoCG

open Set Metric MeasureTheory
open Crossings.SliceWalkUpper Crossings.SliceWalkLower Crossings.SegmentCount Crossings.Occupancy
open Crossings.WindowWalk
open scoped Pointwise

theorem corollary_D_3 (k : ℕ) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ n₀ : ℕ, ∀ (a R : ℝ), 0 < a → a < R →
      let E : Set (EuclideanSpace ℝ (Fin (k+2))) :=
        {p | (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 ≤ 1}
      let S : Set (EuclideanSpace ℝ (Fin (k+2))) :=
        {p | (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 = 1}
      let μ := ChartMass.normalizedIntrinsic S (k+1)
      frontier E = S ∧ IsProbabilityMeasure μ ∧
      (∃ rule : Selection S (fun p => ‖p‖ ^ 2) (k+2), ∀ n, CoversHull rule n) ∧
      ∀ (rule : Selection S (fun p => ‖p‖ ^ 2) (k+2)) (n : ℕ), n₀ ≤ n → CoversHull rule n →
      ∀ u v : EuclideanSpace ℝ (Fin (k+2)), segment ℝ u v ⊆ κ • E →
        let N := ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i))
          (segment ℝ u v)).card : ℝ) ∂sampleLaw μ n
        c * (1 + n * (|v 0 - u 0| / R)) ≤ N ∧ N ≤ C * (1 + n * (|v 0 - u 0| / R)) := by
  obtain ⟨c, hc, C, hC, N, h⟩ := ELL.spheroid_bounds_of_eq k hκ hκ1
  refine ⟨c, hc, C, hC, N, fun a R ha hR => ?_⟩
  intro E S μ
  have hS : Crossings.AxialSpheroid.stretch (k+1) R a (ha.trans hR) ha ''
      Crossings.AxialSpheroid.unit (k+1) = S :=
    Crossings.AxialSpheroidTheorem.physical_shell (k := k+1) (ha.trans hR) ha
  have hE : Crossings.AxialSpheroid.stretch (k+1) R a (ha.trans hR) ha '' closedBall 0 1 = E := by
    have h1 := Crossings.AxialSpheroidTheorem.physical_solid (k := k+1) (ha.trans hR) ha zero_le_one
    rw [one_pow] at h1
    exact h1
  have hdil : κ • E = {p | Crossings.AxialSpheroidTheorem.quadratic R a p ≤ κ ^ 2} :=
    Crossings.AxialSpheroidTheorem.center_dilation (k := k+1) (ha.trans hR) ha hκ.le
  obtain ⟨prob, bounds⟩ := h a R ha hR S hS
  refine ⟨?_, prob, ⟨ELL.delaunayRule S (k+2), fun n => ELL.delaunayRule_covers S (by simp) n⟩, ?_⟩
  · rw [← hE, ← hS]
    change frontier ((Crossings.AxialSpheroid.stretch (k+1) R a (ha.trans hR) ha).toHomeomorph ''
        closedBall 0 1) =
      (Crossings.AxialSpheroid.stretch (k+1) R a (ha.trans hR) ha).toHomeomorph ''
        sphere 0 1
    rw [← Homeomorph.image_frontier, frontier_closedBall _ one_ne_zero]
  · intro rule n hn cov u v hseg
    have hseg' : ∀ p ∈ segment ℝ u v, Crossings.AxialSpheroidTheorem.quadratic R a p ≤ κ ^ 2 := by
      intro p hp
      have hp' := hseg hp
      rw [hdil] at hp'
      exact hp'
    exact bounds rule n hn cov u v hseg'

theorem proposition_D_4 {k : ℕ} (hk : 0 < k) (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i)
    (hs : ∀ i : Fin k, a 0 < a i.succ)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (T : EuclideanSpace ℝ (Fin (k+1)) ≃ᵃⁱ[ℝ] F) :
    let K : Set F := T '' {p | ∑ i, (p i / a i) ^ 2 ≤ 1}
    let S : Set F := T '' {p | ∑ i, (p i / a i) ^ 2 = 1}
    let μ : Measure F := (ChartMass.normalizedIntrinsic S k).map Subtype.val
    frontier K = S ∧ IsProbabilityMeasure μ ∧
    interior K ⊆ RegularManifold.regular
      (RigidRegular.movedAtlas T (EllipsoidAtlas.atlas a ha)) ∧
    ∀ Q ⊆ interior K, IsCompact Q →
      ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection S (k+1)) (n : ℕ), N ≤ n →
        ∀ u v : F, segment ℝ u v ⊆ Q →
          Integrable (fun ω => ((hits (rule.cells n ω) (fun s => interior (simplex s))
            (segment ℝ u v)).card : ℝ)) (sampleLaw μ n) ∧
          RegularTheorem.expected rule μ n u v ≤ C * (1 + dist u v * (n:ℝ) ^ (1 / (k:ℝ))) ∧
          ((∃ t : ℝ, v - u = t • T.linearIsometryEquiv (EuclideanSpace.single 0 1)) →
            RegularTheorem.expected rule μ n u v ≤ C) := by
  intro K S μ
  obtain ⟨hfront, hreg, hbound⟩ := Crossings.EllipsoidTheorem.proposition_4_4 hk a ha hs T
  let A : RegularManifold.EmbeddedAtlas (EuclideanSpace ℝ (Fin k))
      (Crossings.EllipsoidSupport.boundary a) (Fin (k+1) × Bool) := EllipsoidAtlas.atlas a ha
  have hScomp : IsCompact (T '' Crossings.EllipsoidSupport.boundary a) :=
    (Crossings.EllipsoidBody.compact_boundary a ha).image T.continuous
  have hSm : MeasurableSet S := hScomp.isClosed.measurableSet
  have : Nonempty ↥(T '' Crossings.EllipsoidSupport.boundary a) :=
    ((Crossings.EllipsoidBody.nonempty_boundary a ha).image T).coe_sort
  have hprob0 : IsProbabilityMeasure (ChartMass.normalizedIntrinsic S k) := by
    have h := Crossings.SurfaceCounts.probability (RigidRegular.movedAtlas T A) hScomp
    rw [finrank_euclideanSpace_fin] at h
    exact h
  have hprob : IsProbabilityMeasure μ := by
    show IsProbabilityMeasure ((ChartMass.normalizedIntrinsic S k).map Subtype.val)
    infer_instance
  have hμ : μ Sᶜ = 0 := by
    change (ChartMass.normalizedIntrinsic S k).map Subtype.val Sᶜ = 0
    rw [Measure.map_apply measurable_subtype_coe hSm.compl]
    simp
  refine ⟨hfront, hprob, hreg, fun Q hQ hc => ?_⟩
  obtain ⟨C, hC, N, hb⟩ := hbound Q hQ hc
  refine ⟨C, hC, N, fun rule n hn u v hseg => ⟨ELL.integrable_count hSm rule μ hμ n u v,
    (hb rule n hn u v hseg).1, fun hpar => (hb rule n hn u v hseg).2 ?_⟩⟩
  rwa [ELL.axis_eq_single]

end Crossings.SoCG
