-- A measurable face-compatible choice of Delaunay cells.
import Crossings.SoCG.Supplement.Base

noncomputable section
namespace Crossings.SoCG.CoherentInstances
open Set Function Metric Filter MeasureTheory
open Crossings Crossings.SoCG

section General
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {d : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem simplex_sampled {n : ℕ} (x : Fin n → E) (I : Finset (Fin n)) :
    WindowWalk.simplex (MeasurableSimplices.sampledVertices I x) =
      CoherentFaces.region x (I : Set (Fin n)) := by
  simp only [WindowWalk.simplex, MeasurableSimplices.sampledVertices, Finset.coe_image,
    CoherentFaces.region]

theorem coherent_disjointInteriors (K : Set E) (hd : Module.finrank ℝ E = d) :
    VolumeTheorem.disjointInteriors (CoherentSelection.rule K hd) := by
  classical
  intro n ω _ s hs t ht ne
  rw [Finset.mem_coe] at hs ht
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp ht
  have IJ : I ≠ J := by rintro rfl; exact ne rfl
  have contains {A : Finset (Fin n)} (hA : A ∈ ({I, J} : Finset (Finset (Fin n)))) :
      A ∈ CoherentSelection.indices hd ω := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl <;> assumption
  have key := CoherentFaces.compatible_pair_of_no_lower IJ
    (fun A hA => (CoherentSelection.stable (contains hA)).2)
    (fun A hA => ((CoherentMeasurable.members_iff _ _ ω A).mp (contains hA)).2.2)
  show Disjoint (interior (WindowWalk.simplex (MeasurableSimplices.sampledVertices I ω)))
    (interior (WindowWalk.simplex (MeasurableSimplices.sampledVertices J ω)))
  rw [simplex_sampled, simplex_sampled]
  exact key.2.2.2

theorem coherent_covers (V : Set E) (hd : Module.finrank ℝ E = d) {n : ℕ} (y : Fin n → E)
    (full : (interior (convexHull ℝ (range y))).Nonempty) :
    ∀ q ∈ convexHull ℝ (range y), ∃ T ∈ (CoherentSelection.rule V hd).cells n y,
      q ∈ WindowWalk.simplex T := by
  classical
  intro q hq
  obtain ⟨I, hI, hit⟩ := (CoherentApplication.selected_triangulates hd full).covers q hq
  refine ⟨MeasurableSimplices.sampledVertices I y, Finset.mem_image.mpr ⟨I, hI, rfl⟩, ?_⟩
  rw [simplex_sampled]
  exact hit

theorem coherent_no_span (V : Set E) (hd : Module.finrank ℝ E = d) {n : ℕ} (y : Fin n → E)
    (thin : ¬ (interior (convexHull ℝ (range y))).Nonempty) :
    (CoherentSelection.rule V hd).cells n y = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨I, hI, -⟩ := Finset.mem_image.mp hs
  rw [CoherentApplication.selected_empty_of_no_interior hd thin] at hI
  simp at hI

def canonicalSlice (V : Set E) (hd : Module.finrank ℝ E = d) :
    SliceWalkUpper.Selection V (fun p : E => ‖p‖ ^ 2) d :=
  CoherentWeighted.rule V (fun p : E => ‖p‖ ^ 2) (fun p : E => ‖p‖ ^ 2)
    (continuous_norm.pow 2) (fun _ _ => rfl) hd

theorem canonicalSlice_cells (V : Set E) (hd : Module.finrank ℝ E = d) {n : ℕ} (ω : Fin n → V) :
    (canonicalSlice V hd).cells n ω = CoherentSelection.indices hd (SliceWalkUpper.points ω) :=
  rfl

theorem canonicalSlice_covers (V : Set E) (hd : Module.finrank ℝ E = d) (n : ℕ) :
    SliceWalkLower.CoversHull (canonicalSlice V hd) n :=
  CoherentWeighted.covers V _ _ _ _ hd n

theorem same_count (V : Set E) (hd : Module.finrank ℝ E = d) {n : ℕ} (ω : Fin n → V)
    (T : Set E) :
    (SegmentCount.hits ((CoherentSelection.rule V hd).cells n (SliceWalkUpper.points ω))
        (fun s => interior (WindowWalk.simplex s)) T).card =
      (SegmentCount.hits ((canonicalSlice V hd).cells n ω)
        (fun I => interior (SliceWalkUpper.region ω I)) T).card := by
  classical
  have himg : SegmentCount.hits ((CoherentSelection.rule V hd).cells n (SliceWalkUpper.points ω))
        (fun s => interior (WindowWalk.simplex s)) T =
      (SegmentCount.hits ((canonicalSlice V hd).cells n ω)
        (fun I => interior (SliceWalkUpper.region ω I)) T).image
        (fun I => MeasurableSimplices.sampledVertices I (SliceWalkUpper.points ω)) := by
    ext s
    constructor
    · intro hs
      have h1 := Finset.mem_filter.mp hs
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h1.1
      exact Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨hI, h1.2⟩, rfl⟩
    · intro hs
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hs
      have h1 := Finset.mem_filter.mp hI
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨I, h1.1, rfl⟩, h1.2⟩
  rw [himg, Finset.card_image_of_injOn]
  intro I hI J hJ e
  exact (CoherentSelection.indices_unique (hd := hd) (x := SliceWalkUpper.points ω))
    (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hJ).1 e

omit [MeasurableSpace E] [BorelSpace E] in

theorem keeps_simplicial_cell (hd : Module.finrank ℝ E = d) {n : ℕ} {x : Fin n → E}
    {I : Finset (Fin n)} (card : I.card = d + 1) (ind : AffineIndependent ℝ (fun i : I => x i))
    (f : E →ᵃ[ℝ] ℝ) (below : ∀ j, f (x j) ≤ ‖x j‖ ^ 2)
    (tight : ∀ j, f (x j) = ‖x j‖ ^ 2 ↔ j ∈ I) :
    I ∈ CoherentSelection.indices hd x := by
  classical
  have span := CoherentApplication.solid_of_independent hd card ind
  let B : AffineBasis I ℝ E :=
    ⟨fun i : I => x i, ind, by rw [CoherentApplication.indexed_span]; exact span⟩
  have rangeB : range B = x '' (I : Set (Fin n)) := CoherentApplication.indexed_span
  have pin0 := B.centroid_mem_interior_convexHull
  have coords : ∀ k, 0 < B.coord k (Finset.univ.centroid ℝ B) := by
    have h := pin0
    rw [B.interior_convexHull] at h
    exact h
  have pin : Finset.univ.centroid ℝ B ∈ interior (convexHull ℝ (x '' (I : Set (Fin n)))) := by
    rw [← rangeB]
    exact pin0
  have full : (interior (convexHull ℝ (range x))).Nonempty :=
    ⟨_, interior_mono (convexHull_mono (image_subset_range _ _)) pin⟩
  obtain ⟨J, hJ, hit⟩ := (CoherentApplication.selected_triangulates hd full).covers _
    (convexHull_mono (image_subset_range _ _) (interior_subset pin))
  obtain ⟨g, gbelow, gon⟩ := (CoherentSelection.stable hJ).1
  let Tg : Set (Fin n) := {j | g (x j) = ‖x j‖ ^ 2}
  have lf : CoherentFaces.Lower x (fun j => ‖x j‖ ^ 2) (I : Set (Fin n)) f :=
    ⟨below, fun j => (tight j).symm⟩
  have lg : CoherentFaces.Lower x (fun j => ‖x j‖ ^ 2) Tg g := ⟨gbelow, fun _ => Iff.rfl⟩
  have JT : (J : Set (Fin n)) ⊆ Tg := fun j hj => gon j hj
  have inter := CoherentFaces.intersection lf lg
  have pmem : Finset.univ.centroid ℝ B ∈ CoherentFaces.region x ((I : Set (Fin n)) ∩ Tg) := by
    rw [← inter]
    exact ⟨interior_subset pin, convexHull_mono (image_mono JT) hit⟩
  have IT : (I : Set (Fin n)) ⊆ Tg := by
    intro i hi
    by_contra hout
    have pos := coords ⟨i, hi⟩
    have zero_on : CoherentFaces.region x ((I : Set (Fin n)) ∩ Tg) ⊆
        (B.coord ⟨i, hi⟩) ⁻¹' {0} := by
      apply convexHull_min
      · rintro _ ⟨j, ⟨hjI, hjT⟩, rfl⟩
        have ne : (⟨i, hi⟩ : I) ≠ ⟨j, hjI⟩ := by
          intro e
          have eij : i = j := congrArg Subtype.val e
          subst eij
          exact hout hjT
        have hB : B ⟨j, hjI⟩ = x j := rfl
        rw [Set.mem_preimage, Set.mem_singleton_iff, ← hB]
        exact B.coord_apply_ne ne
      · exact (convex_singleton (0 : ℝ)).affine_preimage (B.coord ⟨i, hi⟩)
    have hz := zero_on pmem
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
    exact pos.ne' hz
  have fg : f = g := by
    apply AffineMap.ext_on span
    rintro _ ⟨i, hi, rfl⟩
    exact ((tight i).mpr hi).trans (IT hi).symm
  have JI : J ⊆ I := by
    intro j hj
    have hg := gon j hj
    rw [← fg] at hg
    exact (tight j).mp hg
  have cardJ := ((CoherentMeasurable.members_iff _ _ x J).mp hJ).1
  have eqJI : J = I := Finset.eq_of_subset_of_card_le JI (le_of_eq (by rw [card, cardJ]))
  rw [← eqJI]
  exact hJ

end General

section LiftingDictionary
open SupportSlopes SphereSupport
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Ln_ge_LV {S V : Set E} (hSV : S ⊆ V) {q : E} (hq : q ∈ convexHull ℝ S) :
    lowerHeight V height q ≤ lowerHeight S height q := by
  have zero : IsSupport V height (⟨0, 0⟩ : Plane E) := by
    intro p _
    simp [Plane.eval, height]
  apply csInf_le_csInf ⟨(⟨0, 0⟩ : Plane E).eval q, fun _ hz => support_le_lift zero hz⟩
    (fiber_nonempty hq)
  intro z hz
  exact convexHull_mono (image_mono hSV) hz

theorem lower_shift {n : ℕ} (x : Fin n → E) (h : Fin n → ℝ) (ℓ : E →ᵃ[ℝ] ℝ)
    (I : Finset (Fin n)) :
    CoherentTie.Lower x (fun i => h i - ℓ (x i)) I ↔ CoherentTie.Lower x h I := by
  constructor
  · rintro ⟨f, below, onI⟩
    refine ⟨f + ℓ, fun j => ?_, fun j hj => ?_⟩
    · have hb : f (x j) ≤ h j - ℓ (x j) := below j
      show f (x j) + ℓ (x j) ≤ h j
      linarith
    · have hb : f (x j) = h j - ℓ (x j) := onI j hj
      show f (x j) + ℓ (x j) = h j
      linarith
  · rintro ⟨f, below, onI⟩
    refine ⟨f - ℓ, fun j => ?_, fun j hj => ?_⟩
    · have hb : f (x j) ≤ h j := below j
      show f (x j) - ℓ (x j) ≤ h j - ℓ (x j)
      linarith
    · have hb : f (x j) = h j := onI j hj
      show f (x j) - ℓ (x j) = h j - ℓ (x j)
      linarith

theorem radius_zero_supports {V : Set E} {q : E} (hq : q ∈ V) :
    Disjoint V (Metric.ball q 0) ∧ q ∈ convexHull ℝ (V ∩ Metric.sphere q 0) :=
  ⟨by simp, subset_convexHull ℝ _ ⟨hq, by simp⟩⟩

theorem two_contacts {V Z : Set E} {q : E} (hZ : Z ⊆ V) (hq : q ∈ convexHull ℝ Z)
    (hqV : q ∉ V) : ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, z₁ ≠ z₂ := by
  by_contra h
  push_neg at h
  have hsub : Z.Subsingleton := fun a ha b hb => h a ha b hb
  rcases hsub.eq_empty_or_singleton with hz | ⟨z, hz⟩
  · rw [hz, convexHull_empty] at hq
    exact hq
  · rw [hz, convexHull_singleton, Set.mem_singleton_iff] at hq
    apply hqV
    rw [hq]
    exact hZ (hz ▸ Set.mem_singleton z)

end LiftingDictionary

theorem volume_canonical {d : ℕ} (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0:ℝ), ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν],
      VolumeTheorem.Density K ν m₀ M₀ → ∀ n : ℕ, 1 ≤ n → ∀ a b : EuclideanSpace ℝ (Fin d),
      segment ℝ a b ⊆ K →
      (∀ y ∈ segment ℝ a b, ∀ w ∈ frontier K, A * (n:ℝ) ^ (-(1/(d:ℝ))) ≤ dist y w) →
      RegularTheorem.expected (CoherentSelection.rule K (d := d) finrank_euclideanSpace_fin)
        ν n a b ≤ 1 + C * dist a b * (n:ℝ) ^ (1/(d:ℝ)) := by
  obtain ⟨C, hC, h⟩ := (proposition_A_1 hd hK hconv hint hm₀ hM₀).1 A hA
  refine ⟨C, hC, ?_⟩
  intro ν _ hν n hn a b hs hm
  exact (h ν hν _ (coherent_disjointInteriors K _) n hn a b hs hm).2

theorem exa_canonical {Γ : Set CircleGeometry.Space} {μ : Measure CircleGeometry.Space}
    [IsProbabilityMeasure μ] {Um Up : Set CircleGeometry.Space}
    (h : EXA.CountConclusion Γ μ Um Up) :
    ∃ c > (0:ℝ), ∀ a ∈ Um, ∀ b ∈ Up, (c : EReal) ≤ liminf (fun n : ℕ =>
      ((RegularTheorem.expected
          (CoherentSelection.rule Γ (d := 3) (by simp [CircleGeometry.Space])) μ n a b
        / (n:ℝ)^(4/3:ℝ) : ℝ) : EReal)) atTop := by
  obtain ⟨c, hc, -, -, -, -, -, hrule, -⟩ := h
  exact ⟨c, hc, hrule _ (Eventually.of_forall fun n => Eventually.of_forall fun y full =>
    coherent_covers Γ _ y full)⟩

open scoped Pointwise in

theorem spheroid_canonical (k : ℕ) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ n₀ : ℕ, ∀ (a R : ℝ), 0 < a → a < R → ∀ n : ℕ, n₀ ≤ n →
      ∀ u v : EuclideanSpace ℝ (Fin (k+2)),
      segment ℝ u v ⊆ κ • {p : EuclideanSpace ℝ (Fin (k+2)) |
        (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 ≤ 1} →
      c * (1 + n * (|v 0 - u 0| / R)) ≤
        ∫ ω, ((SegmentCount.hits ((canonicalSlice {p : EuclideanSpace ℝ (Fin (k+2)) |
            (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 = 1}
            finrank_euclideanSpace_fin).cells n ω)
          (fun i => interior (SliceWalkUpper.region ω i)) (segment ℝ u v)).card : ℝ)
          ∂Occupancy.sampleLaw (ChartMass.normalizedIntrinsic {p : EuclideanSpace ℝ (Fin (k+2)) |
            (p 0 / R) ^ 2 + ∑ i : Fin (k+1), (p i.succ / a) ^ 2 = 1} (k+1)) n := by
  obtain ⟨c, hc, C, hC, n₀, h⟩ := corollary_D_3 k hκ hκ1
  refine ⟨c, hc, C, hC, n₀, fun a R ha hR n hn u v hs => ?_⟩
  exact ((h a R ha hR).2.2.2 _ n hn (canonicalSlice_covers _ _ n) u v hs).1

end Crossings.SoCG.CoherentInstances
