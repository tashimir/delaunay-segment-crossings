-- The relation between the number of crossed cells and the number of crossed facets.
import Crossings.SoCG.Supplement.Base
import Crossings.SoCG.CountIdentity

noncomputable section
open scoped Classical

namespace Crossings.SoCG.CountIdentityPrinted

open Set Filter MeasureTheory MeasureTheory.Measure Crossings Crossings.SoCG
open Crossings.SegmentCount Crossings.WindowWalk Crossings.MeasurableSimplices
open Crossings.Secant (Site)
open Crossings.GenericManifoldTheorem (SmoothEmbedding)
open scoped Manifold Topology ContDiff

theorem route_same_G {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X]
    (hδ : 1 ≤ δ) (hδd : δ < d) (base : SmoothEmbedding δ d X) :
    ∀ᶠ p in residual (SmoothEmbedding δ d X),
      ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ (range p.f)) ∧
        μH[((d - 1 : ℕ) : ℝ)] (interior (convexHull ℝ (range p.f)) \ G) = 0 ∧
        (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0 < m → 0 < M →
          ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) d)
            (μ : Measure (Site d)) [IsProbabilityMeasure μ],
            SamplingLaw.OnSupport (range p.f) δ μ m M → ∀ n ≥ N,
            (∀ a b : Site d, segment ℝ a b ⊆ Q →
              RegularTheorem.expected rule μ n a b ≤ C * (1 + dist a b * (n:ℝ) ^ (1 / (δ:ℝ)))) ∧
            (∀ (k : ℕ) (a b : Fin k → Site d), (∀ i, segment ℝ (a i) (b i) ⊆ Q) →
              ∑ i, RegularTheorem.expected rule μ n (a i) (b i) ≤
                C * ((k:ℝ) + (∑ i, dist (a i) (b i)) * (n:ℝ) ^ (1 / (δ:ℝ))))) := by
  filter_upwards [theorem_1_1 hδ hδd base] with p hp
  obtain ⟨G, op, sub, null, est, -⟩ := hp
  refine ⟨G, op, sub, null, fun Q hQ hc m M hm hM => ?_⟩
  obtain ⟨C, hC, N, h⟩ := est Q hQ hc m M hm hM
  refine ⟨C, hC, N, fun rule μ _ hμ n hn => ⟨fun a b hs => h rule μ hμ n hn a b hs, fun k a b hs => ?_⟩⟩
  have := GEN.route_sum Finset.univ (fun i => RegularTheorem.expected rule μ n (a i) (b i))
    (fun i => dist (a i) (b i)) C ((n:ℝ) ^ (1 / (δ:ℝ)))
    (fun i _ => h rule μ hμ n hn (a i) (b i) (hs i))
  simpa using this

theorem d1_new_interval_site {K : Set ℝ} (hK : MeasurableSet K) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {m M : ℝ} (law : VolumeTheorem.Density K μ m M) (a b : ℝ) (n : ℕ)
    (rule : RegularTheorem.Selection K 1) :
    ∀ᵐ w ∂Occupancy.sampleLaw μ n, ∀ v ∈ rule.cells n w,
      (interior (simplex v) ∩ segment ℝ a b).Nonempty → a ∉ interior (simplex v) →
      ∃ t ∈ Ioo (0:ℝ) 1, a + t • (b - a) ∈ (v : Set ℝ) := by
  filter_upwards [FixedSegment.new_selected_simplex hK law a b n 0 (Module.finrank_self ℝ) rule]
    with w h
  intro v hv hit out
  obtain ⟨B, hB, t, ht, i, z, pos, -⟩ := h v hv hit out
  refine ⟨t, ht, ?_⟩
  rw [← hB]
  have sum := B.sum_coord_apply_eq_one (a + t • (b - a))
  have comb := B.linear_combination_coord_eq_self (a + t • (b - a))
  rw [Fin.sum_univ_two] at sum comb
  fin_cases i
  · have p1 := pos 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue] at z
    rw [z] at sum comb
    have one : B.coord 1 (a + t • (b - a)) = 1 := by linarith
    rw [one, zero_smul, one_smul, zero_add] at comb
    exact ⟨1, comb⟩
  · have p0 := pos 0 (by decide)
    simp only [Fin.mk_one, Fin.isValue] at z
    rw [z] at sum comb
    have one : B.coord 0 (a + t • (b - a)) = 1 := by linarith
    rw [one, zero_smul, one_smul, add_zero] at comb
    exact ⟨0, comb⟩

theorem count_ae_A1 {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] {m₀ M₀ : ℝ}
    (law : VolumeTheorem.Density K ν m₀ M₀) (n : ℕ) (a b : EuclideanSpace ℝ (Fin d)) (ab : a ≠ b) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n => ν),
      VOL.count (CoherentSelection.rule K (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))) n a b w =
        (if (interior (convexHull ℝ (range w)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
        (hits (CountIdentity.facets
          ((CoherentSelection.rule K (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).cells n w)
          (convexHull ℝ (range w))) simplex (segment ℝ a b)).card :=
  CountIdentity.volume_count_ae hK.isClosed.measurableSet law _ a b ab n

theorem internal_iff {E : Type*} [TopologicalSpace E] {P C : Set E} (_hP : IsClosed P)
    (hC : C ⊆ P) : (C ∩ interior P).Nonempty ↔ ¬ C ⊆ frontier P := by
  constructor
  · rintro ⟨y, hyC, hyi⟩ hsub
    exact (hsub hyC).2 hyi
  · intro h
    rw [Set.not_subset] at h
    obtain ⟨y, hyC, hyf⟩ := h
    refine ⟨y, hyC, ?_⟩
    by_contra hni
    exact hyf ⟨subset_closure (hC hyC), hni⟩

section Printed

open CoherentApplication CountIdentity
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n d : ℕ}

theorem intrinsic_of_pos (hd : Module.finrank ℝ E = d) {x : Fin n → E}
    {cells : Finset (Finset (Fin n))} (tri : Triangulates x d cells) {I : Finset (Fin n)}
    (hI : I ∈ cells) {i₀ : Fin n} (hi₀ : i₀ ∈ I) {y : E}
    (hy : y ∈ simplex (sampledVertices (I.erase i₀) x))
    (pos : ∀ i : I, (i : Fin n) ≠ i₀ →
      0 < (cellBasis hd x I (tri.size I hI) (tri.independent I hI)).coord i y) :
    y ∈ intrinsicInterior ℝ (simplex (sampledVertices (I.erase i₀) x)) := by
  let B := cellBasis hd x I (tri.size I hI) (tri.independent I hI)
  have hB : ∀ i, B i = x i := fun i => rfl
  let C := simplex (sampledVertices (I.erase i₀) x)
  let A : AffineSubspace ℝ E := (affineSpan ℝ ({(0:ℝ)} : Set ℝ)).comap (B.coord ⟨i₀, hi₀⟩)
  have memA : ∀ z, z ∈ A ↔ B.coord ⟨i₀, hi₀⟩ z = 0 := fun z =>
    AffineSubspace.mem_affineSpan_singleton ℝ ℝ
  have le : affineSpan ℝ C ≤ A := by
    apply affineSpan_le.mpr
    intro z hz
    have hz' : z ∈ convexHull ℝ (x '' ((I.erase i₀ : Finset (Fin n)) : Set (Fin n))) := by
      have := hz
      simp only [C] at this
      rwa [simplex_sv] at this
    exact (memA z).mpr ((mem_facet_iff B hB hi₀ z).mp hz').2
  have hyA : y ∈ affineSpan ℝ C := mem_affineSpan ℝ hy
  rw [mem_intrinsicInterior]
  refine ⟨⟨y, hyA⟩, ?_, rfl⟩
  let U : Set (affineSpan ℝ C) :=
    ⋂ i : I, {z : affineSpan ℝ C | (i : Fin n) ≠ i₀ → 0 < B.coord i (z : E)}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    by_cases h : (i : Fin n) = i₀
    · have : {z : affineSpan ℝ C | (i : Fin n) ≠ i₀ → 0 < B.coord i (z : E)} = univ := by
        ext z
        simp [h]
      rw [this]
      exact isOpen_univ
    · have : {z : affineSpan ℝ C | (i : Fin n) ≠ i₀ → 0 < B.coord i (z : E)} =
          {z : affineSpan ℝ C | 0 < B.coord i (z : E)} := by
        ext z
        simp [h]
      rw [this]
      exact isOpen_lt continuous_const
        ((B.coord i).continuous_of_finiteDimensional.comp continuous_subtype_val)
  have sub : U ⊆ ((↑) : affineSpan ℝ C → E) ⁻¹' C := by
    intro z hz
    have z0 : B.coord ⟨i₀, hi₀⟩ (z : E) = 0 := (memA z).mp (le z.property)
    simp only [Set.mem_iInter, U, Set.mem_ofPred_eq] at hz
    change (z : E) ∈ simplex (sampledVertices (I.erase i₀) x)
    rw [simplex_sv, mem_facet_iff B hB hi₀]
    refine ⟨fun i => ?_, z0⟩
    by_cases h : (i : Fin n) = i₀
    · have : i = ⟨i₀, hi₀⟩ := Subtype.ext h
      rw [this, z0]
    · exact (hz i h).le
  have mem : (⟨y, hyA⟩ : affineSpan ℝ C) ∈ U := by
    simp only [Set.mem_iInter, U, Set.mem_ofPred_eq]
    exact fun i h => pos i h
  exact interior_maximal sub hU mem

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in

theorem printed_hyps_of_genpos (hd : Module.finrank ℝ E = d) (x : Fin n → E) (a b : E)
    (gp : GenPos x a b) :
    ∀ I ∈ CoherentSelection.indices hd x, ∀ i₀ ∈ I,
      a ∉ simplex (sampledVertices (I.erase i₀) x) ∧ b ∉ simplex (sampledVertices (I.erase i₀) x) ∧
      (∀ y ∈ simplex (sampledVertices (I.erase i₀) x), y ∈ segment ℝ a b →
        y ∈ intrinsicInterior ℝ (simplex (sampledVertices (I.erase i₀) x))) ∧
      ((simplex (sampledVertices (I.erase i₀) x) ∩ segment ℝ a b).Nonempty →
        b - a ∉ (affineSpan ℝ (simplex (sampledVertices (I.erase i₀) x))).direction) := by
  intro I hI i₀ hi₀
  by_cases full : (interior (convexHull ℝ (range x))).Nonempty
  swap
  · rw [selected_empty_of_no_interior hd full] at hI
    exact absurd hI (Finset.notMem_empty I)
  have tri := selected_triangulates hd full
  have card : (I.erase i₀).card ≤ Module.finrank ℝ E := by
    rw [Finset.card_erase_of_mem hi₀, tri.size I hI, hd]
    omega
  obtain ⟨ha, hb, tr⟩ := genpos_face gp (I.erase i₀) card
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [simplex_sv]
    exact fun h => ha (convexHull_subset_affineSpan (𝕜 := ℝ) _ h)
  · rw [simplex_sv]
    exact fun h => hb (convexHull_subset_affineSpan (𝕜 := ℝ) _ h)
  · intro y hy hs
    apply intrinsic_of_pos hd tri hI hi₀ hy
    apply pos_coords hd tri hI hi₀ hy
    intro w hw hyw
    obtain ⟨i, hi, rfl⟩ := mem_sv.mp hw
    have inj := injOn_of_ind (tri.independent I hI)
    rw [erase_sv (Set.InjOn.mono (Finset.coe_subset.mpr (Finset.erase_subset i₀ I)) inj) hi,
      simplex_sv] at hyw
    have c1 : (I.erase i₀).card = d := by
      rw [Finset.card_erase_of_mem hi₀, tri.size I hI]
      omega
    have c2 : ((I.erase i₀).erase i).card = (I.erase i₀).card - 1 := Finset.card_erase_of_mem hi
    have c3 : 0 < (I.erase i₀).card := Finset.card_pos.mpr ⟨i, hi⟩
    have card' : ((I.erase i₀).erase i).card < Module.finrank ℝ E := by
      rw [hd]
      omega
    rw [segment_eq_image'] at hs
    obtain ⟨t, -, rfl⟩ := hs
    exact genpos_line gp _ card' t (convexHull_subset_affineSpan (𝕜 := ℝ) _ hyw)
  · rintro ⟨y, hyf, hys⟩
    rw [simplex_sv, affineSpan_convexHull]
    rw [simplex_sv] at hyf
    rw [segment_eq_image'] at hys
    obtain ⟨t, -, rfl⟩ := hys
    exact tr t (convexHull_subset_affineSpan (𝕜 := ℝ) _ hyf)

theorem printed_hyps_ae {K : Set E} (hK : MeasurableSet K) {μ : Measure E} [IsProbabilityMeasure μ]
    {m M : ℝ} (law : VolumeTheorem.Density K μ m M) (hd : Module.finrank ℝ E = d) (a b : E)
    (n : ℕ) :
    ∀ᵐ x ∂Occupancy.sampleLaw μ n, ∀ I ∈ CoherentSelection.indices hd x, ∀ i₀ ∈ I,
      a ∉ simplex (sampledVertices (I.erase i₀) x) ∧ b ∉ simplex (sampledVertices (I.erase i₀) x) ∧
      (∀ y ∈ simplex (sampledVertices (I.erase i₀) x), y ∈ segment ℝ a b →
        y ∈ intrinsicInterior ℝ (simplex (sampledVertices (I.erase i₀) x))) ∧
      ((simplex (sampledVertices (I.erase i₀) x) ∩ segment ℝ a b).Nonempty →
        b - a ∉ (affineSpan ℝ (simplex (sampledVertices (I.erase i₀) x))).direction) :=
  (FixedSegment.volume_segment hK law a b n).mono fun x hx => printed_hyps_of_genpos hd x a b hx

theorem canonical_count_eq_ae {K : Set E} (hK : MeasurableSet K) {μ : Measure E}
    [IsProbabilityMeasure μ] {m M : ℝ} (law : VolumeTheorem.Density K μ m M)
    (hd : Module.finrank ℝ E = d) (a b : E) (ab : a ≠ b) (n : ℕ) :
    ∀ᵐ x ∂Occupancy.sampleLaw μ n,
      (hits ((CoherentSelection.rule K hd).cells n x) (fun s => interior (simplex s))
          (segment ℝ a b)).card =
        (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
        (hits (facets ((CoherentSelection.rule K hd).cells n x) (convexHull ℝ (range x))) simplex
          (segment ℝ a b)).card := by
  filter_upwards [printed_hyps_ae hK law hd a b n] with x hx
  have get : ∀ f ∈ facets ((CoherentSelection.rule K hd).cells n x) (convexHull ℝ (range x)),
      ∃ I ∈ CoherentSelection.indices hd x, ∃ i₀ ∈ I, sampledVertices (I.erase i₀) x = f := by
    intro f hf
    obtain ⟨⟨s, hs, v, hv, rfl⟩, -⟩ := mem_facets.mp hf
    obtain ⟨I, hI, rfl⟩ := (canonical_mem K hd x s).mp hs
    obtain ⟨i₀, hi₀, rfl⟩ := mem_sv.mp hv
    have full : (interior (convexHull ℝ (range x))).Nonempty := by
      by_contra full
      rw [selected_empty_of_no_interior hd full] at hI
      exact Finset.notMem_empty I hI
    exact ⟨I, hI, i₀, hi₀,
      (erase_sv (injOn_of_ind ((selected_triangulates hd full).independent I hI)) hi₀).symm⟩
  apply canonical_count_eq K hd x a b ab
  · intro f hf
    obtain ⟨I, hI, i₀, hi₀, rfl⟩ := get f hf
    exact ⟨(hx I hI i₀ hi₀).1, (hx I hI i₀ hi₀).2.1⟩
  · intro f hf
    obtain ⟨I, hI, i₀, hi₀, rfl⟩ := get f hf
    exact (hx I hI i₀ hi₀).2.2.1
  · intro f hf
    obtain ⟨I, hI, i₀, hi₀, rfl⟩ := get f hf
    exact (hx I hI i₀ hi₀).2.2.2

end Printed

theorem d1_count (n : ℕ) (x : Fin n → ℝ) (a b : ℝ) (ab : a ≠ b)
    (ha : a ∉ range x) (hb : b ∉ range x) :
    (hits ((CoherentSelection.rule (univ : Set ℝ) (Module.finrank_self ℝ)).cells n x)
        (fun s => interior (simplex s)) (segment ℝ a b)).card =
      (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
      (hits (CountIdentity.facets
        ((CoherentSelection.rule (univ : Set ℝ) (Module.finrank_self ℝ)).cells n x)
        (convexHull ℝ (range x))) simplex (segment ℝ a b)).card := by
  classical
  have single : ∀ f ∈ CountIdentity.facets
      ((CoherentSelection.rule (univ : Set ℝ) (Module.finrank_self ℝ)).cells n x)
      (convexHull ℝ (range x)), ∃ p ∈ range x, f = {p} := by
    intro f hf
    obtain ⟨⟨s, hs, v, hv, rfl⟩, -⟩ := CountIdentity.mem_facets.mp hf
    have card := (CoherentSelection.rule (univ : Set ℝ) (Module.finrank_self ℝ)).size n x
      (fun _ => trivial) s hs
    have c1 : (s.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, card]
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp c1
    refine ⟨p, ?_, hp⟩
    have pin : p ∈ s := Finset.mem_of_mem_erase (hp ▸ Finset.mem_singleton_self p)
    obtain ⟨I, -, rfl⟩ := (CountIdentity.canonical_mem univ (Module.finrank_self ℝ) x s).mp hs
    obtain ⟨i, -, rfl⟩ := CountIdentity.mem_sv.mp pin
    exact mem_range_self i
  apply CountIdentity.canonical_count_eq _ _ x a b ab
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := single f hf
    simp only [simplex, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]
    exact ⟨fun e => ha (e ▸ hp), fun e => hb (e ▸ hp)⟩
  · intro f hf y hy _
    obtain ⟨p, -, rfl⟩ := single f hf
    simp only [simplex, Finset.coe_singleton, convexHull_singleton] at hy ⊢
    rw [intrinsicInterior_singleton]
    exact hy
  · intro f hf _
    obtain ⟨p, -, rfl⟩ := single f hf
    simp only [simplex, Finset.coe_singleton, convexHull_singleton, direction_affineSpan,
      vectorSpan_singleton, Submodule.mem_bot, sub_eq_zero]
    exact fun e => ab e.symm

end Crossings.SoCG.CountIdentityPrinted
