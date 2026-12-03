-- Counting interior facets met by a segment in a coherent triangulation.
import Crossings.SoCG.TransverseCellCount
import Crossings.SoCG.CoherentApplication
import Crossings.SoCG.FixedVolumeTransversality
import Crossings.AnalyticHyperplaneManifold

noncomputable section

namespace Crossings.SoCG.CountIdentity

open Set Crossings.SegmentCount Crossings.WindowWalk Crossings.MeasurableSimplices
open Crossings.SoCG.CoherentFaces (region)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n d : ℕ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mem_sv {I : Finset (Fin n)} {x : Fin n → E} {y : E} :
    y ∈ sampledVertices I x ↔ ∃ i ∈ I, x i = y := by
  classical
  unfold sampledVertices
  convert Finset.mem_image

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem coe_sv (I : Finset (Fin n)) (x : Fin n → E) :
    ((sampledVertices I x : Finset E) : Set E) = x '' (I : Set (Fin n)) := by
  ext y
  simp only [Finset.mem_coe, mem_sv, Set.mem_image]

def cellBasis (hd : Module.finrank ℝ E = d) (x : Fin n → E) (I : Finset (Fin n))
    (card : I.card = d+1) (ind : AffineIndependent ℝ (fun i : I => x i)) : AffineBasis I ℝ E :=
  ⟨fun i => x i, ind, by
    rw [CoherentApplication.indexed_span]
    exact CoherentApplication.solid_of_independent hd card ind⟩

omit [FiniteDimensional ℝ E] in
theorem range_basis {x : Fin n → E} {I : Finset (Fin n)} (B : AffineBasis I ℝ E)
    (hB : ∀ i, B i = x i) : range B = x '' (I : Set (Fin n)) := by
  rw [← CoherentApplication.indexed_span]
  exact congrArg range (funext hB)

omit [FiniteDimensional ℝ E] in

theorem mem_face_iff {x : Fin n → E} {I : Finset (Fin n)} (B : AffineBasis I ℝ E)
    (hB : ∀ i, B i = x i) {T : Finset (Fin n)} (hT : T ⊆ I) (y : E) :
    y ∈ convexHull ℝ (x '' (T : Set (Fin n))) ↔
      (∀ i, 0 ≤ B.coord i y) ∧ ∀ i : I, (i : Fin n) ∉ T → B.coord i y = 0 := by
  constructor
  · intro hy
    refine ⟨?_, ?_⟩
    · have big : y ∈ convexHull ℝ (range B) := by
        rw [range_basis B hB]
        exact convexHull_mono (Set.image_mono (by exact_mod_cast hT)) hy
      rw [B.convexHull_eq_nonneg_coord] at big
      exact big
    · intro i hi
      have cvx : Convex ℝ ((B.coord i) ⁻¹' {0}) := (convex_singleton (0:ℝ)).affine_preimage (B.coord i)
      have sub : x '' (T : Set (Fin n)) ⊆ (B.coord i) ⁻¹' {0} := by
        rintro _ ⟨j, hj, rfl⟩
        have hjI : j ∈ I := hT hj
        have ne : i ≠ ⟨j, hjI⟩ := by
          intro e
          apply hi
          rw [e]
          exact hj
        change B.coord i (x j) = 0
        rw [← hB ⟨j, hjI⟩]
        exact B.coord_apply_ne ne
      exact convexHull_min sub cvx hy
  · rintro ⟨nonneg, zero⟩
    have sum1 : ∑ᶠ i, B.coord i y = 1 := by
      rw [finsum_eq_sum_of_fintype]
      exact B.sum_coord_apply_eq_one y
    have mem := (convex_convexHull ℝ (x '' (T : Set (Fin n)))).finsum_mem (z := fun i => B i)
      nonneg sum1 (by
        intro i hw
        have hiT : (i : Fin n) ∈ T := by
          by_contra h
          exact hw (zero i h)
        rw [hB i]
        exact subset_convexHull ℝ _ ⟨i, hiT, rfl⟩)
    rw [finsum_eq_sum_of_fintype, B.linear_combination_coord_eq_self] at mem
    exact mem

open Classical in

def facets (S : Finset (Finset E)) (P : Set E) : Finset (Finset E) :=
  (S.biUnion fun s => s.image fun v => s.erase v).filter fun f => (simplex f ∩ interior P).Nonempty

open Classical in
omit [FiniteDimensional ℝ E] in
theorem mem_facets {S : Finset (Finset E)} {P : Set E} {f : Finset E} :
    f ∈ facets S P ↔ (∃ s ∈ S, ∃ v ∈ s, s.erase v = f) ∧ (simplex f ∩ interior P).Nonempty := by
  classical
  unfold facets
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]

open Classical in
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem erase_sv {x : Fin n → E} {I : Finset (Fin n)} (inj : Set.InjOn x (I : Set (Fin n)))
    {i : Fin n} (hi : i ∈ I) :
    (sampledVertices I x).erase (x i) = sampledVertices (I.erase i) x := by
  classical
  ext w
  rw [Finset.mem_erase, mem_sv, mem_sv]
  constructor
  · rintro ⟨ne, j, hj, rfl⟩
    exact ⟨j, Finset.mem_erase.mpr ⟨fun e => ne (e ▸ rfl), hj⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    exact ⟨fun e => hji (inj hj hi e), j, hj, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem injOn_of_ind {x : Fin n → E} {I : Finset (Fin n)}
    (ind : AffineIndependent ℝ (fun i : I => x i)) : Set.InjOn x (I : Set (Fin n)) := by
  intro i hi j hj e
  exact congrArg Subtype.val (ind.injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)

omit [FiniteDimensional ℝ E] in
theorem simplex_sv (I : Finset (Fin n)) (x : Fin n → E) :
    simplex (sampledVertices I x) = convexHull ℝ (x '' (I : Set (Fin n))) := by
  unfold simplex
  rw [coe_sv]

omit [FiniteDimensional ℝ E] in

theorem mem_interior_iff {x : Fin n → E} {I : Finset (Fin n)} (B : AffineBasis I ℝ E)
    (hB : ∀ i, B i = x i) (y : E) :
    y ∈ interior (convexHull ℝ (x '' (I : Set (Fin n)))) ↔ ∀ i, 0 < B.coord i y := by
  rw [← range_basis B hB, B.interior_convexHull]
  rfl

section Cells

open CoherentApplication
open Classical

variable {x : Fin n → E} {cells : Finset (Finset (Fin n))} {S : Finset (Finset E)}

omit [FiniteDimensional ℝ E] in
theorem contained_cells (hS : ∀ s, s ∈ S ↔ ∃ I ∈ cells, sampledVertices I x = s) :
    ∀ s ∈ S, simplex s ⊆ convexHull ℝ (range x) := by
  intro s hs
  obtain ⟨I, -, rfl⟩ := (hS s).mp hs
  rw [simplex_sv]
  exact convexHull_mono (Set.image_subset_range _ _)

omit [FiniteDimensional ℝ E] in
theorem separate_cells (tri : Triangulates x d cells)
    (hS : ∀ s, s ∈ S ↔ ∃ I ∈ cells, sampledVertices I x = s) :
    ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (interior (simplex s)) (interior (simplex t)) := by
  intro s hs t ht ne
  obtain ⟨I, hI, rfl⟩ := (hS s).mp hs
  obtain ⟨J, hJ, rfl⟩ := (hS t).mp ht
  have hIJ : I ≠ J := fun e => ne (e ▸ rfl)
  rw [simplex_sv, simplex_sv]
  exact (tri.compatible I hI J hJ hIJ).2.2.2

omit [FiniteDimensional ℝ E] in
theorem covers_cells (tri : Triangulates x d cells)
    (hS : ∀ s, s ∈ S ↔ ∃ I ∈ cells, sampledVertices I x = s) :
    ∀ y ∈ interior (convexHull ℝ (range x)), ∃ s ∈ S, y ∈ simplex s := by
  intro y hy
  obtain ⟨I, hI, hyI⟩ := tri.covers y (interior_subset hy)
  exact ⟨sampledVertices I x, (hS _).mpr ⟨I, hI, rfl⟩, by rw [simplex_sv]; exact hyI⟩

omit [FiniteDimensional ℝ E] in
theorem facet_data (tri : Triangulates x d cells)
    (hS : ∀ s, s ∈ S ↔ ∃ I ∈ cells, sampledVertices I x = s) {P : Set E} {f : Finset E}
    (hf : f ∈ facets S P) :
    ∃ I ∈ cells, ∃ i₀ ∈ I, sampledVertices (I.erase i₀) x = f ∧ (simplex f ∩ interior P).Nonempty := by
  obtain ⟨⟨s, hs, v, hv, rfl⟩, ne⟩ := mem_facets.mp hf
  obtain ⟨I, hI, rfl⟩ := (hS s).mp hs
  obtain ⟨i₀, hi₀, rfl⟩ := mem_sv.mp hv
  exact ⟨I, hI, i₀, hi₀, (erase_sv (injOn_of_ind (tri.independent I hI)) hi₀).symm, ne⟩

omit [FiniteDimensional ℝ E] in

theorem mem_facet_iff {I : Finset (Fin n)} (B : AffineBasis I ℝ E) (hB : ∀ i, B i = x i)
    {i₀ : Fin n} (hi₀ : i₀ ∈ I) (y : E) :
    y ∈ convexHull ℝ (x '' ((I.erase i₀ : Finset (Fin n)) : Set (Fin n))) ↔
      (∀ i, 0 ≤ B.coord i y) ∧ B.coord ⟨i₀, hi₀⟩ y = 0 := by
  rw [mem_face_iff B hB (Finset.erase_subset i₀ I) y]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 ⟨i₀, hi₀⟩ (by simp)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have e : (i : Fin n) = i₀ := by
      by_contra ne
      exact hi (Finset.mem_erase.mpr ⟨ne, i.property⟩)
    have : i = ⟨i₀, hi₀⟩ := Subtype.ext e
    rw [this]
    exact h2

theorem boundary_cells (hd : Module.finrank ℝ E = d) (tri : Triangulates x d cells)
    (hS : ∀ s, s ∈ S ↔ ∃ I ∈ cells, sampledVertices I x = s) :
    ∀ s ∈ S, ∀ y ∈ interior (convexHull ℝ (range x)), y ∈ simplex s → y ∉ interior (simplex s) →
      ∃ f ∈ facets S (convexHull ℝ (range x)), y ∈ simplex f := by
  intro s hs y hyP hy hyn
  obtain ⟨I, hI, rfl⟩ := (hS s).mp hs
  let B := cellBasis hd x I (tri.size I hI) (tri.independent I hI)
  have hB : ∀ i, B i = x i := fun i => rfl
  rw [simplex_sv] at hy hyn
  have nonneg := ((mem_face_iff B hB (Finset.Subset.refl I) y).mp hy).1
  rw [mem_interior_iff B hB] at hyn
  push Not at hyn
  obtain ⟨i, hi⟩ := hyn
  have zero : B.coord i y = 0 := le_antisymm hi (nonneg i)
  have hyf : y ∈ simplex (sampledVertices (I.erase i) x) := by
    rw [simplex_sv, mem_facet_iff B hB i.property]
    exact ⟨nonneg, zero⟩
  refine ⟨sampledVertices (I.erase i) x, ?_, hyf⟩
  rw [mem_facets]
  exact ⟨⟨sampledVertices I x, hs, x i, mem_sv.mpr ⟨i, i.property, rfl⟩,
    erase_sv (injOn_of_ind (tri.independent I hI)) i.property⟩, y, hyf, hyP⟩

theorem face_cells (hd : Module.finrank ℝ E = d) (tri : Triangulates x d cells)
    (hS : ∀ s, s ∈ S ↔ ∃ I ∈ cells, sampledVertices I x = s) :
    ∀ f ∈ facets S (convexHull ℝ (range x)), ∀ t ∈ S, Disjoint (simplex f) (interior (simplex t)) := by
  intro f hf t ht
  obtain ⟨I, hI, i₀, hi₀, rfl, -⟩ := facet_data tri hS hf
  obtain ⟨J, hJ, rfl⟩ := (hS t).mp ht
  rw [simplex_sv, simplex_sv]
  by_cases e : I = J
  · subst e
    let B := cellBasis hd x I (tri.size I hI) (tri.independent I hI)
    have hB : ∀ i, B i = x i := fun i => rfl
    rw [Set.disjoint_left]
    intro y hy hyint
    have p := (mem_interior_iff B hB y).mp hyint ⟨i₀, hi₀⟩
    have z := ((mem_facet_iff B hB hi₀ y).mp hy).2
    linarith
  · have dis : Disjoint (interior (convexHull ℝ (x '' (I : Set (Fin n)))))
        (interior (convexHull ℝ (x '' (J : Set (Fin n))))) := (tri.compatible I hI J hJ e).2.2.2
    have full : (interior (convexHull ℝ (x '' (I : Set (Fin n))))).Nonempty :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
        (solid_of_independent hd (tri.size I hI) (tri.independent I hI))
    have closed : IsClosed (convexHull ℝ (x '' (I : Set (Fin n)))) :=
      ((I.finite_toSet.image x).isCompact_convexHull ℝ).isClosed
    have cl := dis.closure_left isOpen_interior
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior full,
      closed.closure_eq] at cl
    exact cl.mono_left (convexHull_mono (Set.image_mono (by
      intro i hi
      exact Finset.mem_of_mem_erase (Finset.mem_coe.mp hi))))

theorem pos_coords (hd : Module.finrank ℝ E = d) (tri : Triangulates x d cells)
    {I : Finset (Fin n)} (hI : I ∈ cells) {i₀ : Fin n} (hi₀ : i₀ ∈ I) {y : E}
    (hy : y ∈ simplex (sampledVertices (I.erase i₀) x))
    (pos : ∀ w ∈ sampledVertices (I.erase i₀) x,
      y ∉ simplex ((sampledVertices (I.erase i₀) x).erase w)) :
    ∀ i : I, (i : Fin n) ≠ i₀ →
      0 < (cellBasis hd x I (tri.size I hI) (tri.independent I hI)).coord i y := by
  intro i hi
  let B := cellBasis hd x I (tri.size I hI) (tri.independent I hI)
  have hB : ∀ i, B i = x i := fun i => rfl
  have inj := injOn_of_ind (tri.independent I hI)
  have hiT : (i : Fin n) ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hi, i.property⟩
  have notin := pos (x i) (mem_sv.mpr ⟨i, hiT, rfl⟩)
  rw [erase_sv (Set.InjOn.mono (Finset.coe_subset.mpr (Finset.erase_subset i₀ I)) inj) hiT,
    simplex_sv] at notin
  rw [simplex_sv] at hy
  have face := (mem_facet_iff B hB hi₀ y).mp hy
  rcases (face.1 i).lt_or_eq with h | h
  · exact h
  · exfalso
    apply notin
    apply (mem_face_iff B hB ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) y).mpr
    refine ⟨face.1, fun j hj => ?_⟩
    by_cases e : (j : Fin n) = i₀
    · have : j = ⟨i₀, hi₀⟩ := Subtype.ext e
      rw [this]
      exact face.2
    · have : j = i := by
        apply Subtype.ext
        by_contra ne
        exact hj (Finset.mem_erase.mpr ⟨ne, Finset.mem_erase.mpr ⟨e, j.property⟩⟩)
      rw [this]
      exact h.symm

theorem interior_point_of_pos (hd : Module.finrank ℝ E = d) (tri : Triangulates x d cells)
    (hS : ∀ s, s ∈ S ↔ ∃ I ∈ cells, sampledVertices I x = s) {f : Finset E}
    (hf : f ∈ facets S (convexHull ℝ (range x))) {y : E} (hy : y ∈ simplex f)
    (pos : ∀ w ∈ f, y ∉ simplex (f.erase w)) : y ∈ interior (convexHull ℝ (range x)) := by
  obtain ⟨I, hI, i₀, hi₀, rfl, z, hzf, hzP⟩ := facet_data tri hS hf
  let B := cellBasis hd x I (tri.size I hI) (tri.independent I hI)
  have hB : ∀ i, B i = x i := fun i => rfl
  have pc := pos_coords hd tri hI hi₀ hy pos
  rw [simplex_sv] at hy hzf
  have fy := (mem_facet_iff B hB hi₀ y).mp hy
  have fz := (mem_facet_iff B hB hi₀ z).mp hzf
  have ev : ∀ᶠ θ in nhds (0:ℝ), ∀ i : I, (i : Fin n) ≠ i₀ →
      0 < B.coord i (AffineMap.lineMap z y (1 + θ)) := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : (i : Fin n) = i₀
    · exact Filter.Eventually.of_forall (fun θ h => (h hi).elim)
    · have cont : Continuous (fun θ : ℝ => B.coord i (AffineMap.lineMap z y (1 + θ))) :=
        (B.coord i).continuous_of_finiteDimensional.comp
          (AffineMap.lineMap_continuous.comp (continuous_const.add continuous_id))
      have at0 : (0:ℝ) < B.coord i (AffineMap.lineMap z y (1 + (0:ℝ))) := by
        simpa using pc i hi
      filter_upwards [continuousAt_const.eventually_lt cont.continuousAt at0] with θ h _ using h
  obtain ⟨θ, h1, h2⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  have hθ : (0:ℝ) < θ := h2
  let w := AffineMap.lineMap z y (1 + θ)
  have hw : w ∈ convexHull ℝ (range x) := by
    apply convexHull_mono (Set.image_subset_range x (I : Set (Fin n)))
    rw [← range_basis B hB, B.convexHull_eq_nonneg_coord]
    intro i
    by_cases hi : (i : Fin n) = i₀
    · have e : i = ⟨i₀, hi₀⟩ := Subtype.ext hi
      rw [e]
      change 0 ≤ B.coord ⟨i₀, hi₀⟩ (AffineMap.lineMap z y (1 + θ))
      rw [AffineMap.apply_lineMap, fy.2, fz.2, AffineMap.lineMap_same_apply]
    · exact (h1 i hi).le
  have hy' : AffineMap.lineMap z w (1 + θ)⁻¹ = y := by
    simp only [w, AffineMap.lineMap_lineMap_right]
    rw [inv_mul_cancel₀ (by linarith), AffineMap.lineMap_apply_one]
  have seg : y ∈ openSegment ℝ z w := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨(1 + θ)⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩, hy'⟩
  exact (convex_convexHull ℝ (range x)).openSegment_interior_closure_subset_interior hzP
    (subset_closure hw) seg

theorem unique_of_pos (hd : Module.finrank ℝ E = d) (tri : Triangulates x d cells)
    (hS : ∀ s, s ∈ S ↔ ∃ I ∈ cells, sampledVertices I x = s) {P : Set E} {f g : Finset E}
    (hf : f ∈ facets S P) (hg : g ∈ facets S P) {y : E} (hyf : y ∈ simplex f)
    (hyg : y ∈ simplex g) (posf : ∀ w ∈ f, y ∉ simplex (f.erase w))
    (posg : ∀ w ∈ g, y ∉ simplex (g.erase w)) : f = g := by
  obtain ⟨I, hI, i₀, hi₀, rfl, -⟩ := facet_data tri hS hf
  obtain ⟨J, hJ, j₀, hj₀, rfl, -⟩ := facet_data tri hS hg
  have pf := pos_coords hd tri hI hi₀ hyf posf
  have pg := pos_coords hd tri hJ hj₀ hyg posg
  let BI := cellBasis hd x I (tri.size I hI) (tri.independent I hI)
  have hBI : ∀ i, BI i = x i := fun i => rfl
  let BJ := cellBasis hd x J (tri.size J hJ) (tri.independent J hJ)
  have hBJ : ∀ i, BJ i = x i := fun i => rfl
  rw [simplex_sv] at hyf hyg
  by_cases e : I = J
  · subst e
    by_cases e0 : i₀ = j₀
    · rw [e0]
    · exfalso
      have h1 := pf ⟨j₀, hj₀⟩ (Ne.symm e0)
      have h2 := ((mem_facet_iff BI hBI hj₀ y).mp hyg).2
      change 0 < BI.coord ⟨j₀, hj₀⟩ y at h1
      linarith
  · have common : y ∈ convexHull ℝ (x '' (((I ∩ J : Finset (Fin n))) : Set (Fin n))) := by
      have h := (tri.compatible I hI J hJ e).1
      have mem : y ∈ region x (I : Set (Fin n)) ∩ region x (J : Set (Fin n)) :=
        ⟨convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset i₀ I))) hyf,
          convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset j₀ J))) hyg⟩
      rw [h] at mem
      exact mem
    have subI : I.erase i₀ ⊆ I ∩ J := by
      intro i hi
      obtain ⟨hne, hiI⟩ := Finset.mem_erase.mp hi
      by_contra hn
      have z := ((mem_face_iff BI hBI Finset.inter_subset_left y).mp common).2 ⟨i, hiI⟩ hn
      have p := pf ⟨i, hiI⟩ hne
      change 0 < BI.coord ⟨i, hiI⟩ y at p
      linarith
    have subJ : J.erase j₀ ⊆ I ∩ J := by
      intro j hj
      obtain ⟨hne, hjJ⟩ := Finset.mem_erase.mp hj
      by_contra hn
      have z := ((mem_face_iff BJ hBJ Finset.inter_subset_right y).mp common).2 ⟨j, hjJ⟩ hn
      have p := pg ⟨j, hjJ⟩ hne
      change 0 < BJ.coord ⟨j, hjJ⟩ y at p
      linarith
    have sI := tri.size I hI
    have sJ := tri.size J hJ
    have card_le : (I ∩ J).card ≤ d := by
      by_contra h
      push Not at h
      have eqI : I ∩ J = I := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have eqJ : I ∩ J = J := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact e (eqI.symm.trans eqJ)
    have eI : I.erase i₀ = I ∩ J :=
      Finset.eq_of_subset_of_card_le subI (by rw [Finset.card_erase_of_mem hi₀]; omega)
    have eJ : J.erase j₀ = I ∩ J :=
      Finset.eq_of_subset_of_card_le subJ (by rw [Finset.card_erase_of_mem hj₀]; omega)
    rw [eI, eJ]

end Cells

omit [FiniteDimensional ℝ E] in

theorem single_of_cross {f : Finset E} {a b : E}
    (cross : (simplex f ∩ segment ℝ a b).Nonempty → b - a ∉ (affineSpan ℝ (simplex f)).direction) :
    (simplex f ∩ segment ℝ a b).Subsingleton := by
  intro p hp q hq
  have dir := cross ⟨p, hp⟩
  obtain ⟨hpf, hps⟩ := hp
  obtain ⟨hqf, hqs⟩ := hq
  rw [segment_eq_image'] at hps hqs
  obtain ⟨s, -, rfl⟩ := hps
  obtain ⟨t, -, rfl⟩ := hqs
  have hp' : a + s • (b - a) ∈ affineSpan ℝ (simplex f) := mem_affineSpan ℝ hpf
  have hq' : a + t • (b - a) ∈ affineSpan ℝ (simplex f) := mem_affineSpan ℝ hqf
  have diff := AffineSubspace.vsub_mem_direction hp' hq'
  rw [vsub_eq_sub, show a + s • (b - a) - (a + t • (b - a)) = (s - t) • (b - a) by
    rw [sub_smul]; abel] at diff
  by_contra hne
  have hst : s - t ≠ 0 := by
    intro h
    apply hne
    rw [sub_eq_zero.mp h]
  apply dir
  have := (affineSpan ℝ (simplex f)).direction.smul_mem (s - t)⁻¹ diff
  rwa [smul_smul, inv_mul_cancel₀ hst, one_smul] at this

section Core

open CoherentApplication
open Classical

variable {x : Fin n → E} {cells : Finset (Finset (Fin n))} {S : Finset (Finset E)}

theorem count_eq_of_pos (hd : Module.finrank ℝ E = d) (tri : Triangulates x d cells)
    (hS : ∀ s, s ∈ S ↔ ∃ I ∈ cells, sampledVertices I x = s) (a b : E) (ab : a ≠ b)
    (ends : ∀ f ∈ facets S (convexHull ℝ (range x)), a ∉ simplex f ∧ b ∉ simplex f)
    (pos : ∀ f ∈ facets S (convexHull ℝ (range x)), ∀ y ∈ simplex f, y ∈ segment ℝ a b →
      ∀ w ∈ f, y ∉ simplex (f.erase w))
    (cross : ∀ f ∈ facets S (convexHull ℝ (range x)), (simplex f ∩ segment ℝ a b).Nonempty →
      b - a ∉ (affineSpan ℝ (simplex f)).direction) :
    (hits S (fun s => interior (simplex s)) (segment ℝ a b)).card =
      (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
      (hits (facets S (convexHull ℝ (range x))) simplex (segment ℝ a b)).card := by
  apply TransverseCellCount.count_eq S simplex _ simplex _ a b
  · exact ⟨convex_convexHull ℝ _, fun s _ => convex_convexHull ℝ _, contained_cells hS,
      separate_cells tri hS, covers_cells tri hS, boundary_cells hd tri hS, face_cells hd tri hS⟩
  · exact ⟨ab, ends, fun f hf => single_of_cross (cross f hf),
      fun f hf y hy hs => interior_point_of_pos hd tri hS hf hy (pos f hf y hy hs),
      fun f hf g hg y hs hyf hyg => unique_of_pos hd tri hS hf hg hyf hyg (pos f hf y hyf hs)
        (pos g hg y hyg hs)⟩

end Core

omit [FiniteDimensional ℝ E] in

theorem extend_of_intrinsicInterior {C : Set E} {y w : E} (hy : y ∈ intrinsicInterior ℝ C)
    (hw : w ∈ C) : ∃ θ : ℝ, 0 < θ ∧ AffineMap.lineMap w y (1 + θ) ∈ C := by
  rw [mem_intrinsicInterior] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  have hwA : w ∈ affineSpan ℝ C := mem_affineSpan ℝ hw
  let g : ℝ → affineSpan ℝ C := fun θ =>
    ⟨AffineMap.lineMap w (y' : E) (1 + θ), AffineMap.lineMap_mem (1 + θ) hwA y'.property⟩
  have gc : Continuous g :=
    (AffineMap.lineMap_continuous.comp (continuous_const.add continuous_id)).subtype_mk _
  have g0 : g 0 = y' := Subtype.ext (by simp [g])
  have ev : ∀ᶠ θ in nhds (0:ℝ), g θ ∈ interior (((↑) : affineSpan ℝ C → E) ⁻¹' C) :=
    gc.continuousAt.preimage_mem_nhds (by rw [g0]; exact isOpen_interior.mem_nhds hy')
  obtain ⟨θ, h1, h2⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  have h3 : g θ ∈ ((↑) : affineSpan ℝ C → E) ⁻¹' C := interior_subset h1
  exact ⟨θ, h2, h3⟩

section Canonical

open CoherentApplication
open Classical

variable {x : Fin n → E} {cells : Finset (Finset (Fin n))}

theorem pos_of_intrinsicInterior (hd : Module.finrank ℝ E = d) (tri : Triangulates x d cells)
    {I : Finset (Fin n)} (hI : I ∈ cells) {i₀ : Fin n} (hi₀ : i₀ ∈ I) {y : E}
    (hy : y ∈ intrinsicInterior ℝ (simplex (sampledVertices (I.erase i₀) x))) :
    ∀ w ∈ sampledVertices (I.erase i₀) x,
      y ∉ simplex ((sampledVertices (I.erase i₀) x).erase w) := by
  intro w hw hyw
  obtain ⟨i, hi, rfl⟩ := mem_sv.mp hw
  have hiI : i ∈ I := Finset.mem_of_mem_erase hi
  let B := cellBasis hd x I (tri.size I hI) (tri.independent I hI)
  have hB : ∀ i, B i = x i := fun i => rfl
  have inj := injOn_of_ind (tri.independent I hI)
  have hwC : x i ∈ simplex (sampledVertices (I.erase i₀) x) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)
  obtain ⟨θ, hθ, hmem⟩ := extend_of_intrinsicInterior hy hwC
  rw [erase_sv (Set.InjOn.mono (Finset.coe_subset.mpr (Finset.erase_subset i₀ I)) inj) hi,
    simplex_sv] at hyw
  rw [simplex_sv] at hmem
  have z : B.coord ⟨i, hiI⟩ y = 0 :=
    ((mem_face_iff B hB ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) y).mp hyw).2
      ⟨i, hiI⟩ (by simp)
  have nn := ((mem_facet_iff B hB hi₀ _).mp hmem).1 ⟨i, hiI⟩
  have one : B.coord ⟨i, hiI⟩ (x i) = 1 := B.coord_apply_eq ⟨i, hiI⟩
  rw [AffineMap.apply_lineMap, z, one, AffineMap.lineMap_apply_ring'] at nn
  nlinarith

variable [MeasurableSpace E] [BorelSpace E]

theorem canonical_mem (V : Set E) (hd : Module.finrank ℝ E = d) (x : Fin n → E) (s : Finset E) :
    s ∈ (CoherentSelection.rule V hd).cells n x ↔
      ∃ I ∈ CoherentSelection.indices hd x, sampledVertices I x = s :=
  Finset.mem_image

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem facets_empty (P : Set E) : facets (∅ : Finset (Finset E)) P = ∅ := by
  unfold facets
  simp

theorem canonical_disjointInteriors (K : Set E) (hd : Module.finrank ℝ E = d) :
    VolumeTheorem.disjointInteriors (CoherentSelection.rule K hd) := by
  intro n x _ s hs t ht ne
  by_cases full : (interior (convexHull ℝ (range x))).Nonempty
  · exact separate_cells (selected_triangulates hd full) (canonical_mem K hd x) s
      (Finset.mem_coe.mp hs) t (Finset.mem_coe.mp ht) ne
  · have empty : (CoherentSelection.rule K hd).cells n x = ∅ := by
      show (CoherentSelection.indices hd x).image _ = ∅
      rw [selected_empty_of_no_interior hd full, Finset.image_empty]
    have hs' := Finset.mem_coe.mp hs
    rw [empty] at hs'
    exact absurd hs' (Finset.notMem_empty s)

theorem canonical_reduce (V : Set E) (hd : Module.finrank ℝ E = d) (x : Fin n → E) (a b : E)
    (h : Triangulates x d (CoherentSelection.indices hd x) →
      (hits ((CoherentSelection.rule V hd).cells n x) (fun s => interior (simplex s))
          (segment ℝ a b)).card =
        (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
        (hits (facets ((CoherentSelection.rule V hd).cells n x) (convexHull ℝ (range x))) simplex
          (segment ℝ a b)).card) :
    (hits ((CoherentSelection.rule V hd).cells n x) (fun s => interior (simplex s))
        (segment ℝ a b)).card =
      (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
      (hits (facets ((CoherentSelection.rule V hd).cells n x) (convexHull ℝ (range x))) simplex
        (segment ℝ a b)).card := by
  by_cases full : (interior (convexHull ℝ (range x))).Nonempty
  · exact h (selected_triangulates hd full)
  · have empty : (CoherentSelection.rule V hd).cells n x = ∅ := by
      show (CoherentSelection.indices hd x).image _ = ∅
      rw [selected_empty_of_no_interior hd full, Finset.image_empty]
    have noint : ¬ (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty :=
      fun hh => full (hh.mono inter_subset_left)
    rw [empty, facets_empty]
    simp [hits, noint]

theorem canonical_count_eq (V : Set E) (hd : Module.finrank ℝ E = d) (x : Fin n → E) (a b : E)
    (ab : a ≠ b)
    (ends : ∀ f ∈ facets ((CoherentSelection.rule V hd).cells n x) (convexHull ℝ (range x)),
      a ∉ simplex f ∧ b ∉ simplex f)
    (proper : ∀ f ∈ facets ((CoherentSelection.rule V hd).cells n x) (convexHull ℝ (range x)),
      ∀ y ∈ simplex f, y ∈ segment ℝ a b → y ∈ intrinsicInterior ℝ (simplex f))
    (cross : ∀ f ∈ facets ((CoherentSelection.rule V hd).cells n x) (convexHull ℝ (range x)),
      (simplex f ∩ segment ℝ a b).Nonempty → b - a ∉ (affineSpan ℝ (simplex f)).direction) :
    (hits ((CoherentSelection.rule V hd).cells n x) (fun s => interior (simplex s))
        (segment ℝ a b)).card =
      (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
      (hits (facets ((CoherentSelection.rule V hd).cells n x) (convexHull ℝ (range x))) simplex
        (segment ℝ a b)).card := by
  apply canonical_reduce V hd x a b
  intro tri
  have hS := canonical_mem V hd x
  apply count_eq_of_pos hd tri hS a b ab ends _ cross
  intro f hf y hy hs
  obtain ⟨I, hI, i₀, hi₀, rfl, -⟩ := facet_data tri hS hf
  exact pos_of_intrinsicInterior hd tri hI hi₀ (proper _ hf y hy hs)

end Canonical

section Generic

open CoherentApplication
open Classical

def GenPos (x : Fin n → E) (a b : E) : Prop :=
  (∀ k < Module.finrank ℝ E, ∀ F : Fin k ↪ Fin n, ∀ t : ℝ,
      a + t • (b - a) ∉ affineSpan ℝ (range (x ∘ F))) ∧
  (∀ k ≤ Module.finrank ℝ E, ∀ F : Fin k ↪ Fin n,
      let H := affineSpan ℝ (range (x ∘ F))
      a ∉ H ∧ b ∉ H ∧ (∀ t : ℝ, a + t • (b - a) ∈ H → b - a ∉ H.direction))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem enum_face (x : Fin n → E) (T : Finset (Fin n)) :
    ∃ F : Fin T.card ↪ Fin n, range (x ∘ F) = x '' (T : Set (Fin n)) := by
  refine ⟨(T.orderEmbOfFin rfl).toEmbedding, ?_⟩
  rw [Set.range_comp]
  exact congrArg (x '' ·) (T.range_orderEmbOfFin rfl)

omit [FiniteDimensional ℝ E] in
theorem genpos_face {x : Fin n → E} {a b : E} (gp : GenPos x a b) (T : Finset (Fin n))
    (hT : T.card ≤ Module.finrank ℝ E) :
    a ∉ affineSpan ℝ (x '' (T : Set (Fin n))) ∧ b ∉ affineSpan ℝ (x '' (T : Set (Fin n))) ∧
      ∀ t : ℝ, a + t • (b - a) ∈ affineSpan ℝ (x '' (T : Set (Fin n))) →
        b - a ∉ (affineSpan ℝ (x '' (T : Set (Fin n)))).direction := by
  obtain ⟨F, hF⟩ := enum_face x T
  have h := gp.2 T.card hT F
  dsimp only at h
  rw [hF] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem genpos_line {x : Fin n → E} {a b : E} (gp : GenPos x a b) (T : Finset (Fin n))
    (hT : T.card < Module.finrank ℝ E) (t : ℝ) :
    a + t • (b - a) ∉ affineSpan ℝ (x '' (T : Set (Fin n))) := by
  obtain ⟨F, hF⟩ := enum_face x T
  have h := gp.1 T.card hT F t
  rwa [hF] at h

variable [MeasurableSpace E] [BorelSpace E]

theorem canonical_count_of_genpos (V : Set E) (hd : Module.finrank ℝ E = d) (x : Fin n → E)
    (a b : E) (ab : a ≠ b) (gp : GenPos x a b) :
    (hits ((CoherentSelection.rule V hd).cells n x) (fun s => interior (simplex s))
        (segment ℝ a b)).card =
      (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
      (hits (facets ((CoherentSelection.rule V hd).cells n x) (convexHull ℝ (range x))) simplex
        (segment ℝ a b)).card := by
  apply canonical_reduce V hd x a b
  intro tri
  have hS := canonical_mem V hd x
  apply count_eq_of_pos hd tri hS a b ab
  · intro f hf
    obtain ⟨I, hI, i₀, hi₀, rfl, -⟩ := facet_data tri hS hf
    have card : (I.erase i₀).card ≤ Module.finrank ℝ E := by
      rw [Finset.card_erase_of_mem hi₀, tri.size I hI, hd]
      omega
    obtain ⟨ha, hb, -⟩ := genpos_face gp (I.erase i₀) card
    rw [simplex_sv]
    exact ⟨fun h => ha (convexHull_subset_affineSpan (𝕜 := ℝ) _ h),
      fun h => hb (convexHull_subset_affineSpan (𝕜 := ℝ) _ h)⟩
  · intro f hf y hy hs w hw hyw
    obtain ⟨I, hI, i₀, hi₀, rfl, -⟩ := facet_data tri hS hf
    obtain ⟨i, hi, rfl⟩ := mem_sv.mp hw
    have inj := injOn_of_ind (tri.independent I hI)
    rw [erase_sv (Set.InjOn.mono (Finset.coe_subset.mpr (Finset.erase_subset i₀ I)) inj) hi,
      simplex_sv] at hyw
    have c1 : (I.erase i₀).card = d := by
      rw [Finset.card_erase_of_mem hi₀, tri.size I hI]
      omega
    have c2 : ((I.erase i₀).erase i).card = (I.erase i₀).card - 1 := Finset.card_erase_of_mem hi
    have c3 : 0 < (I.erase i₀).card := Finset.card_pos.mpr ⟨i, hi⟩
    have card : ((I.erase i₀).erase i).card < Module.finrank ℝ E := by
      rw [hd]
      omega
    rw [segment_eq_image'] at hs
    obtain ⟨t, -, rfl⟩ := hs
    exact genpos_line gp _ card t (convexHull_subset_affineSpan (𝕜 := ℝ) _ hyw)
  · rintro f hf ⟨y, hyf, hys⟩
    obtain ⟨I, hI, i₀, hi₀, rfl, -⟩ := facet_data tri hS hf
    have card : (I.erase i₀).card ≤ Module.finrank ℝ E := by
      rw [Finset.card_erase_of_mem hi₀, tri.size I hI, hd]
      omega
    obtain ⟨-, -, tr⟩ := genpos_face gp (I.erase i₀) card
    rw [simplex_sv, affineSpan_convexHull]
    rw [simplex_sv] at hyf
    rw [segment_eq_image'] at hys
    obtain ⟨t, -, rfl⟩ := hys
    exact tr t (convexHull_subset_affineSpan (𝕜 := ℝ) _ hyf)

theorem canonical_count_ae (V : Set E) (hd : Module.finrank ℝ E = d) {μ : MeasureTheory.Measure E}
    [MeasureTheory.IsProbabilityMeasure μ] (hyp : SliceGeneralPosition.HyperplaneNull μ)
    (a b : E) (ab : a ≠ b) (n : ℕ) :
    ∀ᵐ x ∂Occupancy.sampleLaw μ n,
      (hits ((CoherentSelection.rule V hd).cells n x) (fun s => interior (simplex s))
          (segment ℝ a b)).card =
        (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
        (hits (facets ((CoherentSelection.rule V hd).cells n x) (convexHull ℝ (range x))) simplex
          (segment ℝ a b)).card :=
  (FixedSegment.transverse hyp a b n).mono fun x hx => canonical_count_of_genpos V hd x a b ab hx

theorem volume_count_ae {K : Set E} (hK : MeasurableSet K) {μ : MeasureTheory.Measure E}
    [MeasureTheory.IsProbabilityMeasure μ] {m M : ℝ} (law : VolumeTheorem.Density K μ m M)
    (hd : Module.finrank ℝ E = d) (a b : E) (ab : a ≠ b) (n : ℕ) :
    ∀ᵐ x ∂Occupancy.sampleLaw μ n,
      (hits ((CoherentSelection.rule K hd).cells n x) (fun s => interior (simplex s))
          (segment ℝ a b)).card =
        (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
        (hits (facets ((CoherentSelection.rule K hd).cells n x) (convexHull ℝ (range x))) simplex
          (segment ℝ a b)).card :=
  canonical_count_ae K hd (FixedSegment.hyperplane_null_of_ac (FixedSegment.ac_of_density hK law))
    a b ab n

theorem analytic_count_ae {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] {V : Set E} [PreconnectedSpace V]
    (atlas : AnalyticHyperplaneManifold.AnalyticCharts D V) (full : affineSpan ℝ V = ⊤)
    (μ : MeasureTheory.Measure V) (ac : μ.AbsolutelyContinuous
      (MeasureTheory.Measure.hausdorffMeasure (Module.finrank ℝ D : ℝ)))
    (ν : MeasureTheory.Measure E) [MeasureTheory.IsProbabilityMeasure ν]
    (hν : ν = μ.map ((↑) : V → E)) (hd : Module.finrank ℝ E = d) (a b : E) (ab : a ≠ b)
    (n : ℕ) :
    ∀ᵐ x ∂Occupancy.sampleLaw ν n,
      (hits ((CoherentSelection.rule V hd).cells n x) (fun s => interior (simplex s))
          (segment ℝ a b)).card =
        (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
        (hits (facets ((CoherentSelection.rule V hd).cells n x) (convexHull ℝ (range x))) simplex
          (segment ℝ a b)).card := by
  have hyp : SliceGeneralPosition.HyperplaneNull ν := by
    rw [hν]
    exact AnalyticHyperplaneManifold.hyperplanes atlas full μ ac
  exact canonical_count_ae V hd hyp a b ab n

end Generic

end Crossings.SoCG.CountIdentity
