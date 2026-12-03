-- A transverse segment cuts a finite convex subdivision into consecutive cell interiors.
import Crossings.SegmentCount
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Affine

noncomputable section

namespace Crossings.SoCG.TransverseCellCount

open Set Crossings.SegmentCount
open scoped Classical

private theorem one_cell {ι : Type*} (C : Finset ι) (A : ι → Set ℝ) {U : Set ℝ}
    (hU : Convex ℝ U) (hne : U.Nonempty) (op : ∀ i ∈ C, IsOpen (A i))
    (sep : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (A i) (A j))
    (cov : ∀ t ∈ U, ∃ i ∈ C, t ∈ A i) : (hits C A U).card = 1 := by
  classical
  obtain ⟨t, ht⟩ := hne
  obtain ⟨i, hi, hti⟩ := cov t ht
  let W : Set ℝ := ⋃ j ∈ C.erase i, A j
  have ow : IsOpen W := isOpen_iUnion fun j => isOpen_iUnion fun hj => op j (Finset.mem_of_mem_erase hj)
  have ds : Disjoint (A i) W := by
    apply Set.disjoint_left.mpr
    intro x hxi hxw
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxw
    obtain ⟨hj, hxj⟩ := mem_iUnion.mp hxj
    obtain ⟨hn, hjc⟩ := Finset.mem_erase.mp hj
    exact Set.disjoint_left.mp (sep i hi j hjc hn.symm) hxi hxj
  have cover : U ⊆ A i ∪ W := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := cov x hx
    by_cases h : j = i
    · exact Or.inl (h ▸ hxj)
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨h,hj⟩,hxj⟩⟩)
  have allU : U ⊆ A i := (hU.isPreconnected.subset_or_subset (op i hi) ow ds cover).resolve_right
    (fun h => Set.disjoint_left.mp ds hti (h ht))
  have : hits C A U = {i} := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj,y,hy,hyU⟩ := Finset.mem_filter.mp hj
      apply Finset.mem_singleton.mpr
      by_contra h
      exact Set.disjoint_left.mp (sep j hj i hi h) hy (allU hyU)
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨hi,t,hti,ht⟩
  rw [this, Finset.card_singleton]

theorem interval_count {ι : Type*} (C : Finset ι) (A : ι → Set ℝ)
    (op : ∀ i ∈ C, IsOpen (A i)) (cv : ∀ i ∈ C, Convex ℝ (A i))
    (sep : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (A i) (A j))
    (cuts : Finset ℝ) {U : Set ℝ} (oU : IsOpen U) (cU : Convex ℝ U) (nonempty : U.Nonempty)
    (inside : ∀ t ∈ cuts, t ∈ U)
    (partition : ∀ t ∈ U, t ∉ cuts ↔ ∃ i ∈ C, t ∈ A i) :
    (hits C A U).card = 1 + cuts.card := by
  classical
  induction cuts using Finset.induction_on_max generalizing U with
  | empty =>
    simpa using one_cell C A cU nonempty op sep (fun t ht => (partition t ht).mp (by simp))
  | insert x old lower ih =>
    have hx : x ∈ U := inside x (Finset.mem_insert_self _ _)
    have excluded (i) (hi : i ∈ C) : x ∉ A i := fun h =>
      ((partition x hx).mpr ⟨i,hi,h⟩) (Finset.mem_insert_self _ _)
    let L := U ∩ Iio x
    let R := U ∩ Ioi x
    obtain ⟨l,r,hx0,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (oU.mem_nhds hx)
    obtain ⟨a,ha,hax⟩ := exists_between hx0.1
    obtain ⟨b,hxb,hb⟩ := exists_between hx0.2
    have neL : L.Nonempty := ⟨a,hsub ⟨ha,hax.trans hx0.2⟩,hax⟩
    have neR : R.Nonempty := ⟨b,hsub ⟨hx0.1.trans hxb,hb⟩,hxb⟩
    have leftc : (hits C A L).card = 1 + old.card := by
      apply ih (oU.inter isOpen_Iio) (cU.inter (convex_Iio x)) neL
      · intro t ht
        exact ⟨inside t (Finset.mem_insert_of_mem ht),lower t ht⟩
      · intro t ht
        have htx : t ≠ x := ne_of_lt ht.2
        simpa [Finset.mem_insert,htx] using partition t ht.1
    have rightc : (hits C A R).card = 1 := by
      apply one_cell C A (cU.inter (convex_Ioi x)) neR op sep
      intro t ht
      apply (partition t ht.1).mp
      intro h
      rcases Finset.mem_insert.mp h with (rfl|h)
      · exact (lt_irrefl t) (show t < t from ht.2)
      · exact lt_asymm ht.2 (lower t h)
    have d : Disjoint (hits C A L) (hits C A R) := by
      apply Finset.disjoint_left.mpr
      intro i hl hr
      obtain ⟨hi,s,hs,hsl⟩ := Finset.mem_filter.mp hl
      obtain ⟨_,t,ht,htr⟩ := Finset.mem_filter.mp hr
      exact excluded i hi ((cv i hi).ordConnected.out hs ht ⟨le_of_lt hsl.2,le_of_lt htr.2⟩)
    have both : hits C A U = hits C A L ∪ hits C A R := by
      ext i
      constructor
      · intro h
        obtain ⟨hi,t,ht,htu⟩ := Finset.mem_filter.mp h
        rcases lt_trichotomy t x with h|rfl|h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,t,ht,htu,h⟩)
        · exact (excluded i hi ht).elim
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,t,ht,htu,h⟩)
      · intro h
        rcases Finset.mem_union.mp h with h|h
        · obtain ⟨hi,t,ht,hu⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hi,t,ht,hu.1⟩
        · obtain ⟨hi,t,ht,hu⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hi,t,ht,hu.1⟩
    have hxo : x ∉ old := fun h => lt_irrefl _ (lower x h)
    rw [both,Finset.card_union_of_disjoint d,leftc,rightc,Finset.card_insert_of_notMem hxo]
    omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem open_hit_iff {S : Set E} (hS : IsOpen S) (a b : E) :
    (S ∩ segment ℝ a b).Nonempty ↔
      ∃ t ∈ Ioo (0:ℝ) 1, AffineMap.lineMap a b t ∈ S := by
  constructor
  · rintro ⟨p,hp,hseg⟩
    have hc : p ∈ closure (openSegment ℝ a b) := segment_subset_closure_openSegment hseg
    obtain ⟨y,hy,hy'⟩ := (mem_closure_iff.mp hc) S hS hp
    rw [openSegment_eq_image_lineMap] at hy'
    obtain ⟨t,ht,rfl⟩ := hy'
    exact ⟨t,ht,hy⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨_,h,lineMap_mem_segment ℝ a b ⟨ht.1.le,ht.2.le⟩⟩

structure Subdivision {ι κ : Type*} (C : Finset ι) (cell : ι → Set E)
    (F : Finset κ) (wall : κ → Set E) (P : Set E) : Prop where
  convex_hull : Convex ℝ P
  convex_cell : ∀ i ∈ C, Convex ℝ (cell i)
  contained : ∀ i ∈ C, cell i ⊆ P
  separate : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (interior (cell i)) (interior (cell j))
  covers : ∀ x ∈ interior P, ∃ i ∈ C, x ∈ cell i
  boundary : ∀ i ∈ C, ∀ x ∈ interior P, x ∈ cell i → x ∉ interior (cell i) →
    ∃ f ∈ F, x ∈ wall f
  face : ∀ f ∈ F, ∀ i ∈ C, Disjoint (wall f) (interior (cell i))

structure Transverse {κ : Type*} (F : Finset κ) (wall : κ → Set E)
    (P : Set E) (a b : E) : Prop where
  positive_length : a ≠ b
  endpoints : ∀ f ∈ F, a ∉ wall f ∧ b ∉ wall f
  single : ∀ f ∈ F, (wall f ∩ segment ℝ a b).Subsingleton
  interior_point : ∀ f ∈ F, ∀ x ∈ wall f, x ∈ segment ℝ a b → x ∈ interior P
  unique_facet : ∀ f ∈ F, ∀ g ∈ F, ∀ x ∈ segment ℝ a b, x ∈ wall f → x ∈ wall g → f = g

theorem transverse_of_relative_interior {κ : Type*} (F : Finset κ) (wall : κ → Set E)
    (P : Set E) (a b : E) (normal : κ → E →ᵃ[ℝ] ℝ)
    (plane : ∀ f ∈ F, ∀ x ∈ wall f, normal f x = 0)
    (inside : ∀ f ∈ F, intrinsicInterior ℝ (wall f) ⊆ interior P)
    (apart : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
      Disjoint (intrinsicInterior ℝ (wall f)) (intrinsicInterior ℝ (wall g)))
    (ne : a ≠ b) (ends : ∀ f ∈ F, a ∉ wall f ∧ b ∉ wall f)
    (proper : ∀ f ∈ F, ∀ x ∈ wall f, x ∈ segment ℝ a b → x ∈ intrinsicInterior ℝ (wall f))
    (cross : ∀ f ∈ F, (wall f ∩ segment ℝ a b).Nonempty → normal f a ≠ normal f b) :
    Transverse F wall P a b := by
  refine ⟨ne,ends,?_,?_,?_⟩
  · intro f hf x hx y hy
    have active : (wall f ∩ segment ℝ a b).Nonempty := ⟨x,hx⟩
    obtain ⟨hfx,hsx⟩ := hx
    obtain ⟨hfy,hsy⟩ := hy
    rw [segment_eq_image_lineMap] at hsx hsy
    obtain ⟨s,_,rfl⟩ := hsx
    obtain ⟨t,_,rfl⟩ := hsy
    have values := (plane f hf _ hfx).trans (plane f hf _ hfy).symm
    simp only [AffineMap.apply_lineMap] at values
    obtain rfl := (AffineMap.lineMap_injective ℝ (cross f hf active)) values
    rfl
  · intro f hf x hx hs
    exact inside f hf (proper f hf x hx hs)
  · intro f hf g hg x hs hx hy
    by_contra h
    exact Set.disjoint_left.mp (apart f hf g hg h)
      (proper f hf x hx hs) (proper g hg x hy hs)

theorem count_eq {ι κ : Type*} (C : Finset ι) (cell : ι → Set E)
    (F : Finset κ) (wall : κ → Set E) (P : Set E) (a b : E)
    (tri : Subdivision C cell F wall P) (gp : Transverse F wall P a b) :
    (hits C (fun i => interior (cell i)) (segment ℝ a b)).card =
      (if (interior P ∩ segment ℝ a b).Nonempty then 1 else 0) +
      (hits F wall (segment ℝ a b)).card := by
  classical
  let l := AffineMap.lineMap (k:=ℝ) a b
  let A (i : ι) := l ⁻¹' interior (cell i)
  let U := Ioo (0:ℝ) 1 ∩ l ⁻¹' interior P
  let J := hits F wall (segment ℝ a b)
  have cont : Continuous l := AffineMap.lineMap_continuous
  have oj : IsOpen U := isOpen_Ioo.inter (isOpen_interior.preimage cont)
  have cj : Convex ℝ U := (convex_Ioo (0:ℝ) 1).inter (tri.convex_hull.interior.affine_preimage l)
  have cc (i : ι) (hi : i ∈ C) : Convex ℝ (A i) := (tri.convex_cell i hi).interior.affine_preimage l
  have oc (i : ι) (_ : i ∈ C) : IsOpen (A i) := isOpen_interior.preimage cont
  have sep (i : ι) (hi : i ∈ C) (j : ι) (hj : j ∈ C) (hd : i ≠ j) :
      Disjoint (A i) (A j) := (tri.separate i hi j hj hd).preimage l
  have hc : hits C (fun i => interior (cell i)) (segment ℝ a b) = hits C A U := by
    ext i
    constructor
    · intro h
      obtain ⟨hi,hm⟩ := Finset.mem_filter.mp h
      obtain ⟨t,ht,hs⟩ := (open_hit_iff isOpen_interior a b).mp hm
      exact Finset.mem_filter.mpr ⟨hi,t,hs,ht,interior_mono (tri.contained i hi) hs⟩
    · intro h
      obtain ⟨hi,t,ht,hu⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hi,(open_hit_iff isOpen_interior a b).mpr ⟨t,hu.1,ht⟩⟩
  have uiff : (interior P ∩ segment ℝ a b).Nonempty ↔ U.Nonempty := by
    simpa only [U,l,Set.Nonempty,Set.mem_inter_iff,Set.mem_preimage] using
      open_hit_iff (S:=interior P) isOpen_interior a b
  have rep (f : J) : ∃ t ∈ U, l t ∈ wall f.val := by
    obtain ⟨hf,x,hxf,hxs⟩ := Finset.mem_filter.mp f.property
    have hp := gp.interior_point f.val hf x hxf hxs
    rw [segment_eq_image_lineMap] at hxs
    obtain ⟨t,ht,rfl⟩ := hxs
    have h0 : t ≠ 0 := by
      rintro rfl
      apply (gp.endpoints f.val hf).1
      simpa using hxf
    have h1 : t ≠ 1 := by
      rintro rfl
      apply (gp.endpoints f.val hf).2
      simpa using hxf
    exact ⟨t,⟨⟨lt_of_le_of_ne ht.1 h0.symm,lt_of_le_of_ne ht.2 h1⟩,hp⟩,hxf⟩
  choose time hU hit using rep
  have onsegment {t : ℝ} (ht : t ∈ U) : l t ∈ segment ℝ a b :=
    lineMap_mem_segment ℝ a b ⟨ht.1.1.le,ht.1.2.le⟩
  have ti : Function.Injective time := by
    intro f g heq
    apply Subtype.ext
    exact gp.unique_facet f.val (Finset.mem_filter.mp f.property).1 g.val
      (Finset.mem_filter.mp g.property).1 _ (onsegment (hU f)) (hit f) (heq ▸ hit g)
  let T := J.attach.image time
  have size : T.card = J.card := by
    rw [show T.card = J.attach.card from Finset.card_image_of_injective _ ti, Finset.card_attach]
  have tU (t : ℝ) (ht : t ∈ T) : t ∈ U := by
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ht
    exact hU f
  have partition (t : ℝ) (ht : t ∈ U) : t ∉ T ↔ ∃ i ∈ C, t ∈ A i := by
    constructor
    · intro hn
      obtain ⟨i,hi,hci⟩ := tri.covers _ ht.2
      by_cases h : l t ∈ interior (cell i)
      · exact ⟨i,hi,h⟩
      · obtain ⟨f,hf,hfx⟩ := tri.boundary i hi _ ht.2 hci h
        let j : J := ⟨f,Finset.mem_filter.mpr ⟨hf,l t,hfx,onsegment ht⟩⟩
        have heq : time j = t := (AffineMap.lineMap_injective (k:=ℝ) gp.positive_length)
          (gp.single f hf ⟨hit j,onsegment (hU j)⟩ ⟨hfx,onsegment ht⟩)
        exact (hn (Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,heq⟩)).elim
    · rintro ⟨i,hi,hxi⟩ hmem
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hmem
      exact Set.disjoint_left.mp (tri.face f.val (Finset.mem_filter.mp f.property).1 i hi) (hit f) hxi
  rw [hc, uiff]
  change _ = (if U.Nonempty then 1 else 0) + J.card
  by_cases h : U.Nonempty
  · simp only [h, ↓reduceIte]
    rw [← size]
    exact interval_count C A oc cc sep T oj cj h tU partition
  · have noT : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t ht => h ⟨t,tU t ht⟩)
    have noH : hits C A U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,t,_,ht⟩ := Finset.mem_filter.mp hi
      exact h ⟨t,ht⟩
    simp only [h, ↓reduceIte]
    rw [←size, noT,noH]
    simp

end Crossings.SoCG.TransverseCellCount
