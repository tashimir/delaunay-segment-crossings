-- Linear growth across families of parallel slices.
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.InnerProductSpace.Dual
import Crossings.SliceWindowTheorem
import Crossings.SliceWalkUpper
import Crossings.SliceWalkLower
import Crossings.ProductWalkLaw
import Crossings.ProductAxialGeometry
import Crossings.ProductApplicability
import Crossings.ProductDimensionsTheorem

noncomputable section

namespace Crossings.SoCG.PROD

open Set Metric MeasureTheory Crossings.SupportSlopes Crossings.SliceWalkUpper
  Crossings.SliceWalkLower Crossings.MeasurableSimplices Crossings.WindowWalk
open scoped InnerProductSpace

section HullCover

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in

theorem eval_sum {ι : Type*} (φ : Plane E) (s : Finset ι) (w : ι → ℝ) (x : ι → E)
    (hw : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * φ.eval (x i) = φ.eval (∑ i ∈ s, w i • x i) := by
  simp only [Plane.eval, inner_sum, real_inner_smul_right, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw, one_mul]

theorem exists_support_cell {P : Set E} (hP : P.Finite) (H : E → ℝ) {q : E}
    (hq : q ∈ interior (convexHull ℝ P)) :
    ∃ φ : Plane E, IsSupport P H φ ∧ q ∈ cell P H φ := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hL : ((fun x => (x, H x)) '' P).Finite := hP.image _
  have Acomp : IsCompact (liftedHull P H) := hL.isCompact_convexHull (𝕜 := ℝ)
  have hqP : q ∈ convexHull ℝ P := interior_subset hq
  obtain ⟨Hmax, hHmax⟩ : BddAbove (H '' P) := (hP.image H).bddAbove
  have Abound : ∀ w ∈ liftedHull P H, w.2 ≤ Hmax := by
    intro w hw
    have hconv : Convex ℝ {w : E × ℝ | w.2 ≤ Hmax} := by
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at ha hb ⊢
      have h1 := mul_le_mul_of_nonneg_left ha hs
      have h2 := mul_le_mul_of_nonneg_left hb ht
      have h3 : s * Hmax + t * Hmax = Hmax := by rw [← add_mul, hst, one_mul]
      linarith
    exact convexHull_min (by rintro _ ⟨x, hx, rfl⟩; exact hHmax ⟨x, hx, rfl⟩) hconv hw

  have Fne : ({z | (q, z) ∈ liftedHull P H} : Set ℝ).Nonempty := fiber_nonempty (H := H) hqP
  have Fclosed : IsClosed ({z | (q, z) ∈ liftedHull P H} : Set ℝ) :=
    Acomp.isClosed.preimage (by fun_prop)
  have Fcomp : IsCompact ({z | (q, z) ∈ liftedHull P H} : Set ℝ) :=
    (Acomp.image continuous_snd).of_isClosed_subset Fclosed (fun z hz => ⟨(q, z), hz, rfl⟩)
  have z0F : (q, lowerHeight P H q) ∈ liftedHull P H := Fcomp.sInf_mem Fne
  have z0le : ∀ z, (q, z) ∈ liftedHull P H → lowerHeight P H q ≤ z :=
    fun z hz => csInf_le Fcomp.bddBelow hz
  set z0 := lowerHeight P H q with hz0
  have z0max : z0 ≤ Hmax := Abound _ z0F

  let C : Set (E × ℝ) := {w | ∃ z, (w.1, z) ∈ liftedHull P H ∧ z ≤ w.2}
  have Cconv : Convex ℝ C := by
    rintro w₁ ⟨z₁, h₁, l₁⟩ w₂ ⟨z₂, h₂, l₂⟩ a b ha hb hab
    refine ⟨a * z₁ + b * z₂, ?_, ?_⟩
    · have e : ((a • w₁ + b • w₂).1, a * z₁ + b * z₂) = a • (w₁.1, z₁) + b • (w₂.1, z₂) := by
        ext <;> simp
      rw [e]
      exact (convex_convexHull ℝ ((fun x => (x, H x)) '' P)) h₁ h₂ ha hb hab
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith
  have AC : liftedHull P H ⊆ C := fun w hw => ⟨w.2, hw, le_rfl⟩
  have box : interior (convexHull ℝ P) ×ˢ Ioi Hmax ⊆ interior C := by
    refine interior_maximal ?_ (isOpen_interior.prod isOpen_Ioi)
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    obtain ⟨z', hz'⟩ := fiber_nonempty (H := H) (interior_subset hx)
    exact ⟨z', hz', (Abound _ hz').trans (le_of_lt hz)⟩
  have qin : (q, Hmax + 1) ∈ interior C := box ⟨hq, show Hmax < Hmax + 1 by linarith⟩
  have notin : (q, z0) ∉ interior C := by
    intro h
    obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have hd : dist (q, z0 - ε / 2) (q, z0) < ε := by
      have e1 : dist (q, z0 - ε / 2) (q, z0) = max (dist q q) (dist (z0 - ε / 2) z0) :=
        Prod.dist_eq
      have e2 : dist (z0 - ε / 2) z0 = ε / 2 := by
        rw [Real.dist_eq, show z0 - ε / 2 - z0 = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos εpos)]
      rw [e1, dist_self, e2, max_eq_right (half_pos εpos).le]
      linarith
    obtain ⟨z, hz, hle⟩ := hε hd
    have h1 := z0le z hz
    change z ≤ z0 - ε / 2 at hle
    linarith

  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point Cconv.interior isOpen_interior notin
  have hfC : ∀ w ∈ C, f w ≤ f (q, z0) := by
    have cl : C ⊆ closure (interior C) := by
      rw [Cconv.closure_interior_eq_closure_of_nonempty_interior ⟨_, qin⟩]
      exact subset_closure
    intro w hw
    exact closure_minimal (t := {a | f a ≤ f (q, z0)}) (fun a ha => (hf a ha).le)
      (isClosed_le f.continuous continuous_const) (cl hw)
  have split : ∀ (x : E) (z : ℝ), f (x, z) = f (x, 0) + z * f ((0 : E), (1 : ℝ)) := by
    intro x z
    have hxz : ((x, z) : E × ℝ) = (x, 0) + z • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hxz, map_add, map_smul, smul_eq_mul]
  set c := f ((0 : E), (1 : ℝ)) with hc
  have cneg : c < 0 := by
    have h1 := hf _ qin
    rw [split q (Hmax + 1), split q z0] at h1
    by_contra hc0
    have hc0' : 0 ≤ c := not_lt.mp hc0
    nlinarith

  obtain ⟨φ, hφ⟩ : ∃ φ : Plane E, ∀ x, φ.eval x = z0 + (f (q, 0) - f (x, 0)) / c := by
    refine ⟨⟨(-(1 / c)) • (InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ)),
      z0 + f (q, 0) / c⟩, fun x => ?_⟩
    simp only [Plane.eval, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    ring
  have support : IsSupport P H φ := by
    intro p hp
    have h1 := hfC _ (AC (subset_convexHull ℝ ((fun x => (x, H x)) '' P) ⟨p, hp, rfl⟩))
    rw [split p (H p), split q z0] at h1
    rw [hφ]
    have : (f (q, 0) - f (p, 0)) / c ≤ H p - z0 := by
      rw [div_le_iff_of_neg cneg, sub_mul]
      linarith
    linarith
  refine ⟨φ, support, ?_⟩

  have mem : (q, z0) ∈ convexHull ℝ ((fun x => (x, H x)) '' P) := z0F
  rw [hL.convexHull_eq] at mem
  obtain ⟨w, w0, w1, hcm⟩ := mem
  set T := hL.toFinset with hT
  have hsum : ∑ y ∈ T, w y • y = (q, z0) := by
    simpa [Finset.centerMass_eq_of_sum_1 _ _ w1] using hcm
  have qsum : ∑ y ∈ T, w y • y.1 = q := by
    have := congrArg Prod.fst hsum
    simpa [Prod.fst_sum] using this
  have zsum : ∑ y ∈ T, w y * y.2 = z0 := by
    have := congrArg Prod.snd hsum
    simpa [Prod.snd_sum] using this
  have lifted : ∀ y ∈ T, y.1 ∈ P ∧ y.2 = H y.1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hL.mem_toFinset.mp hy
    exact ⟨hx, rfl⟩
  have qeval : φ.eval q = z0 := by rw [hφ]; simp
  have affine : ∑ y ∈ T, w y * φ.eval y.1 = z0 := by
    rw [eval_sum φ T w Prod.fst w1, qsum, qeval]
  have gapsum : ∑ y ∈ T, w y * (y.2 - φ.eval y.1) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, zsum, affine, sub_self]
  have nonneg : ∀ y ∈ T, 0 ≤ w y * (y.2 - φ.eval y.1) := by
    intro y hy
    obtain ⟨hyP, hy2⟩ := lifted y hy
    refine mul_nonneg (w0 y (hL.mem_toFinset.mp hy)) ?_
    rw [hy2]
    exact sub_nonneg.mpr (support _ hyP)
  have zero := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp gapsum
  have touch : ∀ y ∈ T, w y ≠ 0 → y.1 ∈ contacts P H φ := by
    intro y hy hw
    obtain ⟨hyP, hy2⟩ := lifted y hy
    rcases mul_eq_zero.mp (zero y hy) with h | h
    · exact absurd h hw
    · refine ⟨hyP, ?_⟩
      rw [hy2] at h
      linarith
  have qcm : q = (T.filter fun y => w y ≠ 0).centerMass w Prod.fst := by
    rw [Finset.centerMass_filter_ne_zero, Finset.centerMass_eq_of_sum_1 _ _ w1, qsum]
  rw [qcm]
  show _ ∈ convexHull ℝ (contacts P H φ)
  apply Finset.centerMass_mem_convexHull
  · intro y hy
    exact w0 y (hL.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
  · rw [Finset.sum_filter_ne_zero, w1]
    exact one_pos
  · intro y hy
    exact touch y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2

theorem interior_biUnion_finset_eq_empty {ι X : Type*} [TopologicalSpace X] [DecidableEq ι]
    (f : ι → Set X) : ∀ s : Finset ι, (∀ i ∈ s, IsClosed (f i)) →
      (∀ i ∈ s, interior (f i) = ∅) → interior (⋃ i ∈ s, f i) = ∅ := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simp
  · intro a s _ ih closed empty
    rw [Finset.set_biUnion_insert, union_comm,
      interior_union_isClosed_of_interior_empty
        (isClosed_biUnion_finset fun i hi => closed i (Finset.mem_insert_of_mem hi))
        (empty a (Finset.mem_insert_self a s))]
    exact ih (fun i hi => closed i (Finset.mem_insert_of_mem hi))
      (fun i hi => empty i (Finset.mem_insert_of_mem hi))

theorem cover_generic {n : ℕ} (x : Fin n → E) (H : E → ℝ) {q : E}
    (hq : q ∈ interior (convexHull ℝ (range x))) :
    ∃ i : Finset (Fin n), i.card = Module.finrank ℝ E + 1 ∧
      (∃ φ : Plane E, IsSupport (range x) H φ ∧ ∀ j ∈ i, x j ∈ contacts (range x) H φ) ∧
      (interior (convexHull ℝ (x '' (i : Set (Fin n))))).Nonempty ∧
      q ∈ convexHull ℝ (x '' (i : Set (Fin n))) := by
  classical
  have hP : (range x).Finite := finite_range x
  set Ps : Finset E := Finset.univ.image x with hPsdef
  have hPs : (Ps : Set E) = range x := by simp [hPsdef]
  set Bad : Finset (Finset E) := Ps.powerset.filter fun t => affineSpan ℝ (t : Set E) ≠ ⊤
    with hBad
  set Z : Set E := ⋃ t ∈ Bad, convexHull ℝ (t : Set E) with hZ
  have Zempty : interior Z = ∅ := by
    rw [hZ]
    apply interior_biUnion_finset_eq_empty
    · intro t _
      exact (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    · intro t ht
      by_contra hne
      exact (Finset.mem_filter.mp ht).2
        (interior_convexHull_nonempty_iff_affineSpan_eq_top.mp (nonempty_iff_ne_empty.mpr hne))
  set Cand : Finset (Finset (Fin n)) := Finset.univ.filter fun i =>
    i.card = Module.finrank ℝ E + 1 ∧
      (∃ φ : Plane E, IsSupport (range x) H φ ∧ ∀ j ∈ i, x j ∈ contacts (range x) H φ) ∧
      (interior (convexHull ℝ (x '' (i : Set (Fin n))))).Nonempty with hCand
  set G : Set E := ⋃ i ∈ Cand, convexHull ℝ (x '' (i : Set (Fin n))) with hG
  have Gclosed : IsClosed G :=
    isClosed_biUnion_finset fun i _ =>
      ((i.finite_toSet.image x).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have generic : interior (convexHull ℝ (range x)) ∩ Zᶜ ⊆ G := by
    rintro y ⟨hy, hyZc⟩
    have hyZ : y ∉ Z := hyZc
    obtain ⟨φ, hsup, hcell⟩ := exists_support_cell hP H hy
    have hc : y ∈ convexHull ℝ (contacts (range x) H φ) := hcell
    rw [convexHull_eq_union] at hc
    simp only [mem_iUnion] at hc
    obtain ⟨t, htsub, hind, hyt⟩ := hc
    have tP : (t : Set E) ⊆ range x := fun z hz => (htsub hz).1
    have span : affineSpan ℝ (t : Set E) = ⊤ := by
      by_contra hne
      apply hyZ
      refine mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hne⟩, hyt⟩
      intro z hz
      have hz' : z ∈ (Ps : Set E) := by rw [hPs]; exact tP hz
      exact hz'
    have card : t.card = Module.finrank ℝ E + 1 := by
      have h := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp (by simpa using span)
      simpa using h
    obtain ⟨i, -, inj, img⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := x)
      (univ : Set (Fin n)) t (fun z hz => by
        obtain ⟨j, hj⟩ := tP hz
        exact ⟨j, mem_univ j, hj⟩)
    have himg : x '' (i : Set (Fin n)) = (t : Set E) := by rw [← Finset.coe_image, img]
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ⟨φ, hsup, ?_⟩, ?_⟩, ?_⟩
    · rw [← card, ← img, Finset.card_image_of_injOn inj]
    · intro j hj
      apply htsub
      rw [← himg]
      exact mem_image_of_mem x (Finset.mem_coe.mpr hj)
    · rw [himg]
      exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr span
    · rw [himg]
      exact hyt
  have dense : Dense Zᶜ := interior_eq_empty_iff_dense_compl.mp Zempty
  have all : interior (convexHull ℝ (range x)) ⊆ G :=
    (dense.open_subset_closure_inter isOpen_interior).trans (closure_minimal generic Gclosed)
  obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp (all hq)
  obtain ⟨-, card, sup, int⟩ := Finset.mem_filter.mp hi
  exact ⟨i, card, sup, int, hqi⟩

end HullCover

section Rule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def lowerCells (V : Set E) (H : E → ℝ) (D n : ℕ) (ω : Fin n → V) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun i => i.card = D + 1 ∧ ∃ φ : Plane E,
    IsSupport (range (points ω)) H φ ∧ ∀ j ∈ i, points ω j ∈ contacts (range (points ω)) H φ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_lowerCells {V : Set E} {H : E → ℝ} {D n : ℕ} {ω : Fin n → V} {i : Finset (Fin n)} :
    i ∈ lowerCells V H D n ω ↔ i.card = D + 1 ∧ ∃ φ : Plane E,
      IsSupport (range (points ω)) H φ ∧ ∀ j ∈ i, points ω j ∈ contacts (range (points ω)) H φ := by
  classical
  simp only [lowerCells, Finset.mem_filter, Finset.mem_univ, true_and]

theorem lowerCells_measurable {V : Set E} {H : E → ℝ} (hH : Continuous fun p : V => H p)
    (D n : ℕ) (i : Finset (Fin n)) :
    MeasurableSet {ω : Fin n → V | i ∈ lowerCells V H D n ω} := by
  classical
  by_cases hc : i.card = D + 1
  swap
  · have : {ω : Fin n → V | i ∈ lowerCells V H D n ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hc (mem_lowerCells.mp h).1
    rw [this]
    exact MeasurableSet.empty
  let T : ℕ → Set (Fin n → V) := fun m => {ω | ∃ y ∈ closedBall (0 : E × ℝ) m,
      (∀ k, ⟪y.1, (ω k : E)⟫_ℝ + y.2 ≤ H (ω k)) ∧ ∀ j ∈ i, ⟪y.1, (ω j : E)⟫_ℝ + y.2 = H (ω j)}
  have eq : {ω : Fin n → V | i ∈ lowerCells V H D n ω} = ⋃ m : ℕ, T m := by
    ext ω
    rw [Set.mem_ofPred_eq, mem_lowerCells, mem_iUnion]
    constructor
    · rintro ⟨-, φ, sup, con⟩
      obtain ⟨m, hm⟩ := exists_nat_ge ‖((φ.grad, φ.intercept) : E × ℝ)‖
      exact ⟨m, (φ.grad, φ.intercept), mem_closedBall_zero_iff.mpr hm,
        fun k => sup _ (mem_range_self k), fun j hj => (con j hj).2⟩
    · rintro ⟨m, y, -, sup, con⟩
      refine ⟨hc, ⟨y.1, y.2⟩, ?_, fun j hj => ⟨mem_range_self j, con j hj⟩⟩
      rintro _ ⟨k, rfl⟩
      exact sup k
  rw [eq]
  refine MeasurableSet.iUnion fun m => IsClosed.measurableSet ?_
  let K : Set (E × ℝ) := closedBall (0 : E × ℝ) m
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have cv (k : Fin n) : Continuous fun p : (Fin n → V) × K => ((p.1 k : V) : E) :=
    continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst)
  have cy : Continuous fun p : (Fin n → V) × K => ((p.2 : K) : E × ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have c1 (k : Fin n) : Continuous fun p : (Fin n → V) × K =>
      ⟪((p.2 : K) : E × ℝ).1, ((p.1 k : V) : E)⟫_ℝ + ((p.2 : K) : E × ℝ).2 :=
    (cy.fst.inner (cv k)).add cy.snd
  have c2 (k : Fin n) : Continuous fun p : (Fin n → V) × K => H ((p.1 k : V) : E) :=
    hH.comp ((continuous_apply k).comp continuous_fst)
  let R : Set ((Fin n → V) × K) :=
    (⋂ k, {p | ⟪((p.2 : K) : E × ℝ).1, ((p.1 k : V) : E)⟫_ℝ + ((p.2 : K) : E × ℝ).2 ≤
        H ((p.1 k : V) : E)}) ∩
      ⋂ j ∈ i, {p | ⟪((p.2 : K) : E × ℝ).1, ((p.1 j : V) : E)⟫_ℝ + ((p.2 : K) : E × ℝ).2 =
        H ((p.1 j : V) : E)}
  have hR : IsClosed R :=
    (isClosed_iInter fun k => isClosed_le (c1 k) (c2 k)).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (c1 j) (c2 j))
  have img : T m = Prod.fst '' R := by
    ext ω
    constructor
    · rintro ⟨y, hy, sup, con⟩
      exact ⟨(ω, ⟨y, hy⟩), ⟨mem_iInter.mpr sup, mem_iInter₂.mpr con⟩, rfl⟩
    · rintro ⟨⟨ω', y⟩, ⟨sup, con⟩, rfl⟩
      exact ⟨y.1, y.2, mem_iInter.mp sup, mem_iInter₂.mp con⟩
  rw [img]
  exact isClosedMap_fst_of_compactSpace R hR

def lowerRule (V : Set E) (H : E → ℝ) (D : ℕ) (hH : Continuous fun p : V => H p) :
    Selection V H D where
  cells := lowerCells V H D
  decision n i := lowerCells_measurable hH D n i
  size _ _ _ hi := (mem_lowerCells.mp hi).1
  lower _ _ _ hi := (mem_lowerCells.mp hi).2

theorem lowerRule_covers {V : Set E} {H : E → ℝ} (hH : Continuous fun p : V => H p) {D : ℕ}
    (hD : Module.finrank ℝ E = D) (n : ℕ) : CoversHull (lowerRule V H D hH) n := by
  intro ω q hq
  obtain ⟨i, card, sup, int, mem⟩ := cover_generic (points ω) H hq
  have reg : region ω i = convexHull ℝ (points ω '' (i : Set (Fin n))) := by
    simp only [region, simplex, sampledVertices, Finset.coe_image]
  refine ⟨i, mem_lowerCells.mpr ⟨hD ▸ card, sup⟩, ?_, ?_⟩
  · rw [reg]
    exact int
  · rw [reg]
    exact mem

theorem exists_covering_rule {V : Set E} {H : E → ℝ} (hH : Continuous fun p : V => H p) {D : ℕ}
    (hD : Module.finrank ℝ E = D) : ∃ rule : Selection V H D, ∀ n, CoversHull rule n :=
  ⟨lowerRule V H D hH, lowerRule_covers hH hD⟩

def changeHeight {V : Set E} {f g : E → ℝ} {D : ℕ} (agree : ∀ p ∈ V, f p = g p)
    (rule : Selection V f D) : Selection V g D where
  cells := rule.cells
  decision := rule.decision
  size := rule.size
  lower n ω F hF := by
    obtain ⟨plane, support, eqn⟩ := rule.lower _ _ _ hF
    refine ⟨plane, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (support _ (mem_range_self i)).trans_eq (agree _ (ω i).property)
    · intro i hi
      exact ⟨mem_range_self i, ((eqn i hi).2).trans (agree _ (ω i).property)⟩

def LiftedHyperplaneNull {V : Set E} (ν : Measure V) (H : E → ℝ) : Prop :=
  ∀ (v : E) (w : ℝ), (v, w) ≠ (0 : E × ℝ) → ∀ c : ℝ, ν {p : V | ⟪v, (p : E)⟫_ℝ + w * H p = c} = 0

omit [FiniteDimensional ℝ E] in

theorem hyperplaneNull_of_lifted {V : Set E} {ν : Measure V} {H : E → ℝ}
    (hyp : LiftedHyperplaneNull ν H) :
    Crossings.SliceGeneralPosition.HyperplaneNull (ν.map ((↑) : V → E)) := by
  intro v hv c
  have hs : MeasurableSet {p : E | ⟪v, p⟫_ℝ = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.map_apply measurable_subtype_coe hs]
  have h0 := hyp v 0 (by simpa using hv) c
  simpa using h0

end Rule

theorem curvature_interior {h : ℝ → ℝ} {l r m M : ℝ} (hs : ContDiffOn ℝ 2 h (Icc l r))
    (hb : ∀ z ∈ Icc l r, m ≤ iteratedDerivWithin 2 h (Icc l r) z ∧
      iteratedDerivWithin 2 h (Icc l r) z ≤ M) :
    ∀ z ∈ Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M := by
  intro z hz
  have hlr : l < r := hz.1.trans hz.2
  have eq : iteratedDerivWithin 2 h (Icc l r) z = iteratedDeriv 2 h z :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlr)
      (hs.contDiffAt (Icc_mem_nhds hz.1 hz.2)) (Ioo_subset_Icc_self hz)
  rw [← eq]
  exact hb z (Ioo_subset_Icc_self hz)

theorem curvature_within_of_eq {h : ℝ → ℝ} {l r c : ℝ} (hlr : l < r)
    (hs : ContDiffOn ℝ 2 h (Icc l r)) (hc : ∀ z ∈ Ioo l r, iteratedDeriv 2 h z = c) :
    ∀ z ∈ Icc l r, iteratedDerivWithin 2 h (Icc l r) z = c := by
  have cont : ContinuousOn (iteratedDerivWithin 2 h (Icc l r)) (Icc l r) :=
    hs.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlr)
  have eqOn : EqOn (iteratedDerivWithin 2 h (Icc l r)) (fun _ => c) (Ioo l r) := by
    intro z hz
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlr)
      (hs.contDiffAt (Icc_mem_nhds hz.1 hz.2)) (Ioo_subset_Icc_self hz)]
    exact hc z hz
  intro z hz
  exact eqOn.of_subset_closure cont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hlr.ne]) hz

open Crossings.Secant Crossings.SliceWindowTheorem Crossings.RegularManifold Crossings.ChartMass
  Crossings.ProductWalkLaw Crossings.SliceGeneralPosition

structure D2Witness (d δ : ℕ) (V : Set (Site (d+1))) : Prop where

  compact : IsCompact V
  connected : IsConnected V
  full_span : affineSpan ℝ V = ⊤

  analytic_embedded : ∃ (ι : Type) (atlas : EmbeddedAtlas (Site δ) V ι), ∀ j z,
    z ∈ (atlas.chart j).source →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun w => (atlas.chart j w : Site (d+1))) z

  axis_min : IsLeast ((axis (d := d)) '' V) (-2)
  axis_max : IsGreatest ((axis (d := d)) '' V) 2

  delaunay_height : ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Icc (-2) 2) ∧
    (∀ z ∈ Icc (-2 : ℝ) 2, iteratedDerivWithin 2 h (Icc (-2) 2) z = 3 / 2) ∧
    ∀ p ∈ V, ‖p‖ ^ 2 = h (axis p)

  submersion : ∀ p : V, axis (p : Site (d+1)) ∈ Ioo (-2 : ℝ) 2 →
    ∃ u ∈ tangent V (p : Site (d+1)), axis u ≠ 0
  fills : ∀ v ∈ Ioo (-2 : ℝ) 2,
    convexHull ℝ {p ∈ V | axis p = v} = convexHull ℝ V ∩ {p | axis p = v}

  law_probability : IsProbabilityMeasure (normalizedIntrinsic V δ)
  law_exact : ∀ A : Set V, (normalizedIntrinsic V δ).real A =
    (μH[(δ : ℝ)] : Measure V).real A / (μH[(δ : ℝ)] : Measure V).real univ
  law_null : normalizedIntrinsic V δ ≪ (μH[(δ : ℝ)] : Measure V)
  hyperplanes : HyperplaneNull ((normalizedIntrinsic V δ).map ((↑) : V → Site (d+1)))

  applies : ∀ (Q : Set (Site (d+1))) (I : Set ℝ), IsCompact Q → Q ⊆ interior (convexHull ℝ V) →
    IsOpen I → I ⊆ Ioo (-2) 2 → (axis (d := d)) '' Q ⊆ I →
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ n₀ : ℕ,
      ∀ (rule : Selection V (fun p => ‖p‖ ^ 2) (d+1)) (n : ℕ), n₀ ≤ n →
        ∀ a b, segment ℝ a b ⊆ Q →
          cost δ rule n a b ≤ C * (1 + n * |axis b - axis a|) ∧
          (CoversHull rule n → c * (1 + n * |axis b - axis a|) ≤ cost δ rule n a b)

  bounded : ∀ a b, segment ℝ a b ⊆ interior (convexHull ℝ V) → axis a = axis b →
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ (rule : Selection V (fun p => ‖p‖ ^ 2) (d+1)) (n : ℕ), N ≤ n →
      cost δ rule n a b ≤ C

  linear : ∀ a b, segment ℝ a b ⊆ interior (convexHull ℝ V) → axis a ≠ axis b →
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N : ℕ,
      ∀ (rule : Selection V (fun p => ‖p‖ ^ 2) (d+1)) (n : ℕ), N ≤ n →
        cost δ rule n a b ≤ C * n ∧ (CoversHull rule n → c * n ≤ cost δ rule n a b)

  ae_pairs : ∀ᵐ z : Site (d+1) × Site (d+1) ∂volume, z.1 ∈ interior (convexHull ℝ V) →
    z.2 ∈ interior (convexHull ℝ V) → axis z.1 ≠ axis z.2

  covering_rule : ∃ rule : Selection V (fun p => ‖p‖ ^ 2) (d+1), ∀ n, CoversHull rule n

end Crossings.SoCG.PROD

namespace Crossings.SoCG

open Set Metric MeasureTheory Crossings.SupportSlopes Crossings.SliceWalkUpper
  Crossings.SliceWalkLower Crossings.SliceWindowTheorem Crossings.Secant Crossings.RegularManifold
  Crossings.SegmentCount Crossings.Occupancy Crossings.SliceGeneralPosition Crossings.ChartMass
  Crossings.ProductWalkLaw
open scoped ENNReal

theorem lemma_E_1 {d k : ℕ} {ι : Type*} {V Q : Set (Site (d+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site (k+1)) V ι) (Vcompact : IsCompact V)
    {l r : ℝ} (rangeV : ∀ p ∈ V, axis p ∈ Icc l r)
    (submersion : ∀ p : V, axis (p : Site (d+1)) ∈ Ioo l r →
      ∃ u ∈ tangent V (p : Site (d+1)), axis u ≠ 0)
    (fills : ∀ v ∈ Ioo l r,
      convexHull ℝ {p ∈ V | axis p = v} = convexHull ℝ V ∩ {p | axis p = v})
    (Qcompact : IsCompact Q) (inside : Q ⊆ interior (convexHull ℝ V))
    {I : Set ℝ} (openI : IsOpen I) (levels : I ⊆ Ioo l r) (QI : (axis (d := d)) '' Q ⊆ I)
    {m M lamLo lamHi : ℝ} (hm : 0 < m) (lo : 0 < lamLo) (hi : 0 < lamHi) :
    ∃ ρ > (0 : ℝ), ∃ D > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ J : ℕ,
      ∀ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Icc l r) →
      (∀ z ∈ Icc l r, m ≤ iteratedDerivWithin 2 h (Icc l r) z ∧
        iteratedDerivWithin 2 h (Icc l r) z ≤ M) →
      ∀ ν : Measure V, (∀ A : Set V, MeasurableSet A → (∀ p ∈ A, axis (p : Site (d+1)) ∈ I) →
        lamLo * ((μH[((k+1 : ℕ) : ℝ)] : Measure V).real A /
          (μH[((k+1 : ℕ) : ℝ)] : Measure V).real univ) ≤ ν.real A ∧
        ν.real A ≤ lamHi * ((μH[((k+1 : ℕ) : ℝ)] : Measure V).real A /
          (μH[((k+1 : ℕ) : ℝ)] : Measure V).real univ)) →
      ∀ q ∈ Q, ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ∃ P : Finset (Set V), P.card ≤ J ∧
          (∀ A ∈ P, MeasurableSet A ∧ c * t ≤ ν.real A ∧ ∀ p ∈ A, axis (p : Site (d+1)) ∈ I) ∧
          (∀ S : Set (Site (d+1)), S.Finite → S ⊆ V → (∀ A ∈ P, ∃ p ∈ A, (p : Site (d+1)) ∈ S) →
            {p | |axis p - axis q| ≤ ρ * t ∧ ‖transverse p - transverse q‖ ≤ ρ} ⊆
              interior (convexHull ℝ S) ∧
            ∀ φ : Plane (Site (d+1)), IsSupport S (fun p => h (axis p)) φ →
              (cell S (fun p => h (axis p)) φ ∩
                {p | |axis p - axis q| ≤ ρ * t ∧ ‖transverse p - transverse q‖ ≤ ρ}).Nonempty →
              ∀ p ∈ contacts S (fun p => h (axis p)) φ, |axis p - axis q| ≤ D * t) ∧
          (∀ p : V, |axis (p : Site (d+1)) - axis q| ≤ D * t → axis (p : Site (d+1)) ∈ I) ∧
          ν.real {p : V | |axis (p : Site (d+1)) - axis q| ≤ D * t} ≤ C * t := by
  have fills' : ∀ v ∈ Ioo l r,
      convexHull ℝ V ∩ {p | axis p = v} = convexHull ℝ {p ∈ V | axis p = v} :=
    fun v hv => (fills v hv).symm
  obtain ⟨ρ, hρ, D, hD, τ, hτ, c, hc, C, hC, J, win⟩ := slice_window_uniform atlas Vcompact
    Qcompact inside rangeV submersion fills' openI QI levels (M := M) hm lo hi
  refine ⟨ρ, hρ, D, hD, τ, hτ, c, hc, C, hC, J, ?_⟩
  intro h hs hcurv ν law q hq t ht ht₀
  obtain ⟨good, rest⟩ := win h hs (PROD.curvature_interior hs hcurv) ν law q hq t ht ht₀
  obtain ⟨P, card, mass, geom⟩ := good
  obtain ⟨strip, belt⟩ := rest
  exact ⟨P, card, mass, geom, fun p hp => strip p hp, belt⟩

theorem proposition_D_1 {d k : ℕ} {ι : Type*} {V Q : Set (Site (d+1))} [Nonempty V]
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
        (HyperplaneNull (ν.map ((↑) : V → Site (d+1))) → CoversHull rule n →
          c * (1 + n * |axis b - axis a|) ≤
            ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ a b)).card : ℝ)
              ∂sampleLaw ν n) := by
  have fills' : ∀ v ∈ Ioo l r,
      convexHull ℝ V ∩ {p | axis p = v} = convexHull ℝ {p ∈ V | axis p = v} :=
    fun v hv => (fills v hv).symm
  obtain ⟨C, hC, up⟩ := axial_upper atlas Vcompact Qcompact inside rangeV submersion fills' openI
    QI levels (M := M) hm lo hi
  obtain ⟨c, hc, _L, _hL, n₀, walk⟩ := axial_walk atlas Vcompact Qcompact inside rangeV submersion
    fills' openI QI levels (M := M) hm lo hi
  refine ⟨c, hc, C, hC, max 1 n₀, ?_⟩
  intro h hs hcurv ν _ law rule n hn a b seg
  have curv := PROD.curvature_interior hs hcurv
  have npos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 n₀).trans hn)
  refine ⟨up h hs curv ν law rule n npos a b seg, fun hyp cov => ?_⟩
  exact (walk h hs curv ν law hyp rule n ((le_max_right 1 n₀).trans hn) cov a b seg).1

theorem corollary_D_2 (d δ : ℕ) (hd : 3 ≤ d + 1) (hδ : 2 ≤ δ) (hδd : δ ≤ d) :
    ∃ V : Set (Site (d+1)), PROD.D2Witness d δ V := by
  obtain ⟨k, rfl⟩ : ∃ k, δ = k + 1 := ⟨δ - 1, by omega⟩
  obtain ⟨V, w⟩ := Crossings.ProductDimensionsTheorem.corollary_4_2 (d+1) (k+1) hd hδ (by omega)
  change Crossings.ProductDimensionsTheorem.Example (k+1) V at w
  refine ⟨V, ?_⟩
  have : Nonempty V := w.connected.nonempty.to_subtype
  have g := w.axial_geometry
  have s := w.axial_sampling
  have : IsProbabilityMeasure (normalizedIntrinsic V (k+1)) := s.probability
  obtain ⟨ι, atlas, -⟩ := w.embedded
  obtain ⟨h, hs, hcurv, heq⟩ := g.height_data
  have rangeV : ∀ p ∈ V, axis p ∈ Icc (-2 : ℝ) 2 := fun p hp => g.axialRange ⟨p, hp, rfl⟩
  have within : ∀ z ∈ Icc (-2 : ℝ) 2, iteratedDerivWithin 2 h (Icc (-2) 2) z = 3 / 2 :=
    PROD.curvature_within_of_eq (by norm_num) hs (fun z hz => hcurv z (Ioo_subset_Icc_self hz))
  have fills : ∀ v ∈ Ioo (-2 : ℝ) 2,
      convexHull ℝ {p ∈ V | axis p = v} = convexHull ℝ V ∩ {p | axis p = v} :=
    fun v hv => (g.fills v hv).symm
  have law (I : Set ℝ) : ∀ A : Set V, MeasurableSet A → (∀ p ∈ A, axis (p : Site (d+1)) ∈ I) →
      1 * ((μH[((k+1 : ℕ) : ℝ)] : Measure V).real A /
          (μH[((k+1 : ℕ) : ℝ)] : Measure V).real univ) ≤ (normalizedIntrinsic V (k+1)).real A ∧
        (normalizedIntrinsic V (k+1)).real A ≤ 1 * ((μH[((k+1 : ℕ) : ℝ)] : Measure V).real A /
          (μH[((k+1 : ℕ) : ℝ)] : Measure V).real univ) := by
    intro A _ _
    simp only [one_mul, s.exact_volume_fraction A, le_refl, and_self]
  have applies : ∀ (Q : Set (Site (d+1))) (I : Set ℝ), IsCompact Q →
      Q ⊆ interior (convexHull ℝ V) → IsOpen I → I ⊆ Ioo (-2) 2 → (axis (d := d)) '' Q ⊆ I →
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ n₀ : ℕ,
        ∀ (rule : Selection V (fun p => ‖p‖ ^ 2) (d+1)) (n : ℕ), n₀ ≤ n →
          ∀ a b, segment ℝ a b ⊆ Q →
            cost (k+1) rule n a b ≤ C * (1 + n * |axis b - axis a|) ∧
            (CoversHull rule n → c * (1 + n * |axis b - axis a|) ≤ cost (k+1) rule n a b) := by
    intro Q I hQ inside openI levels QI
    obtain ⟨c, hc, C, hC, n₀, bound⟩ := proposition_D_1 atlas w.compact rangeV g.submersion fills
      hQ inside openI levels QI (m := 3 / 2) (M := 3 / 2) (by norm_num) one_pos one_pos
    refine ⟨c, hc, C, hC, n₀, fun rule n hn a b seg => ?_⟩
    have hb := bound h hs (fun z hz => by rw [within z hz]; exact ⟨le_rfl, le_rfl⟩)
      (normalizedIntrinsic V (k+1)) (law I) (PROD.changeHeight heq rule) n hn a b seg
    exact ⟨hb.1, fun cov => hb.2 s.hyperplane_null cov⟩
  have segc (a b : Site (d+1)) : IsCompact (segment ℝ a b) := by
    rw [← convexHull_pair]
    exact ((Set.finite_singleton b).insert a).isCompact_convexHull (𝕜 := ℝ)
  have segaxis (a b : Site (d+1)) (seg : segment ℝ a b ⊆ interior (convexHull ℝ V)) :
      (axis (d := d)) '' segment ℝ a b ⊆ Ioo (-2) 2 :=
    (image_mono seg).trans (interior_axis rangeV)
  refine
    { compact := w.compact
      connected := w.connected
      full_span := w.full_span
      analytic_embedded := w.embedded
      axis_min := ⟨g.left_endpoint, fun x hx => (g.axialRange hx).1⟩
      axis_max := ⟨g.right_endpoint, fun x hx => (g.axialRange hx).2⟩
      delaunay_height := ⟨h, hs, within, heq⟩
      submersion := g.submersion
      fills := fills
      law_probability := s.probability
      law_exact := s.exact_volume_fraction
      law_null := s.absolute_continuity
      hyperplanes := s.hyperplane_null
      applies := applies
      bounded := ?_
      linear := ?_
      ae_pairs := ?_
      covering_rule := PROD.exists_covering_rule (by fun_prop) (by simp) }
  · intro a b seg same
    obtain ⟨c, hc, C, hC, n₀, bound⟩ := applies (segment ℝ a b) (Ioo (-2) 2) (segc a b) seg
      isOpen_Ioo subset_rfl (segaxis a b seg)
    refine ⟨C, hC, n₀, fun rule n hn => ?_⟩
    have hb := (bound rule n hn a b subset_rfl).1
    rwa [same, sub_self, abs_zero, mul_zero, add_zero, mul_one] at hb
  · intro a b seg diff
    obtain ⟨c, hc, C, hC, n₀, bound⟩ := applies (segment ℝ a b) (Ioo (-2) 2) (segc a b) seg
      isOpen_Ioo subset_rfl (segaxis a b seg)
    have ht : 0 < |axis b - axis a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm diff))
    refine ⟨c * |axis b - axis a|, mul_pos hc ht, C * (1 + |axis b - axis a|), by positivity,
      max 1 n₀, fun rule n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left 1 n₀).trans hn
    obtain ⟨up, low⟩ := bound rule n ((le_max_right 1 n₀).trans hn) a b subset_rfl
    refine ⟨up.trans ?_, fun cov => le_trans ?_ (low cov)⟩
    · nlinarith
    · nlinarith
  · filter_upwards [Crossings.ProductAxialGeometry.ae_distinct_axes d] with z hz _ _ using hz

end Crossings.SoCG
