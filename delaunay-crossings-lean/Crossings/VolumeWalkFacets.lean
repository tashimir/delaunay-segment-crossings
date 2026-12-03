-- Charging a crossed full-dimensional simplex to an ordered tuple of sample indices, with a facet opposite its last vertex.
import Crossings.VolumeCandidate
import Crossings.RegularTheorem
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

noncomputable section

namespace Crossings.VolumeWalkFacets

open Set Metric MeasureTheory Crossings.VolumeCandidate Crossings.VolumeDisplacements
open Crossings.SegmentCount Crossings.WindowWalk Crossings.RegularTheorem Crossings.Occupancy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem boundary_on_walk {C : Set E} (closed : IsClosed C) {a b : E}
    (hit : (interior C ∩ segment ℝ a b).Nonempty) (outside : a ∉ interior C) :
    ∃ p ∈ segment ℝ a b, p ∈ C ∧ p ∉ interior C := by
  by_contra! no
  have cover : segment ℝ a b ⊆ interior C ∪ Cᶜ := by
    intro p hp
    by_cases hc : p ∈ C
    · exact Or.inl (no p hp hc)
    · exact Or.inr hc
  rcases (convex_segment a b).isPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl
    (Set.disjoint_left.mpr (fun _ hi h => h (interior_subset hi))) cover with h | h
  · exact outside (h (left_mem_segment ℝ a b))
  · obtain ⟨p,hp,hs⟩ := hit
    exact h hs (interior_subset hp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem missing_coordinate {k : ℕ} (b : AffineBasis (Fin (k+2)) ℝ E) {p : E}
    (inHull : p ∈ convexHull ℝ (range b)) (outInt : p ∉ interior (convexHull ℝ (range b))) :
    ∃ i, b.coord i p = 0 := by
  rw [b.interior_convexHull] at outInt
  rw [b.convexHull_eq_nonneg_coord] at inHull
  change ¬ ∀ i, 0 < b.coord i p at outInt
  push Not at outInt
  obtain ⟨i,hi⟩ := outInt
  exact ⟨i,le_antisymm hi (inHull i)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem anchor_span {k : ℕ} (b : AffineBasis (Fin (k+2)) ℝ E) :
    Submodule.span ℝ (range fun i : Fin (k+1) => b i.succ - b 0) = ⊤ := by
  rw [eq_top_iff, ← (b.basisOf 0).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := Fin.exists_succ_eq.mpr j.property
  apply Submodule.subset_span
  exact ⟨i,by simp [hi]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem anchor_facet {k : ℕ} (b : AffineBasis (Fin (k+2)) ℝ E) {p : E}
    (nonneg : ∀ i, 0 ≤ b.coord i p) (zero : b.coord (Fin.last (k+1)) p = 0) :
    p - b 0 ∈ facet (fun i : Fin (k+1) => b i.succ - b 0) := by
  classical
  let w (j : Fin (k+1)) := b.coord j.castSucc p
  have total : ∑ j, w j = 1 := by
    simpa only [Fin.sum_univ_castSucc,zero,add_zero,w] using b.sum_coord_apply_eq_one p
  have center : ∑ j : Fin (k+1), w j • b j.castSucc = p := by
    simpa only [Fin.sum_univ_castSucc,zero,zero_smul,add_zero,w] using b.linear_combination_coord_eq_self p
  have val : (∑ j : Fin (k+1), w j • (b j.castSucc-b 0)) = p-b 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,total,one_smul,center]
  rw [← val]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => nonneg i.castSucc) total
  intro i _
  apply subset_convexHull
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · exact Or.inr ⟨j,rfl⟩

def labelEvent {k n : ℕ} (K S : Set E) (F : Fin (k+2) → Fin n) (ω : Fin n → E) : Prop :=
  Function.Injective F ∧ certified K S (ω (F 0))
    (fun i : Fin (k+1) => ω (F i.succ) - ω (F 0)) ω

omit [BorelSpace E] in

theorem charge {k n : ℕ} (hd : Module.finrank ℝ E = k+1) {K : Set E}
    (rule : Selection K (k+1)) (ω : Fin n → E) (support : ω ∈ samplesIn K n)
    {s : Finset E} (selected : s ∈ rule.cells n ω) (a u : E)
    (hit : (interior (simplex s) ∩ segment ℝ a u).Nonempty) (outside : a ∉ interior (simplex s)) :
    ∃ F : Fin (k+2) → Fin n, labelEvent K (segment ℝ a u) F ω ∧
      range (ω ∘ F) = (s : Set E) := by
  classical
  have size := rule.size n ω support s selected
  let e : Fin (k+2) ≃ s := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let f (i : Fin (k+2)) : E := e i
  have reg : range f = (s : Set E) := by
    ext x
    exact ⟨fun ⟨i,hi⟩ => hi ▸ (e i).property, fun h => ⟨e.symm ⟨x,h⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)⟩⟩
  have span : affineSpan ℝ (range f) = ⊤ := by
    rw [reg,← interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact hit.mono inter_subset_left
  have ind : AffineIndependent ℝ f := by
    apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ f (n:=k+1) (by simp)).mpr
    rw [← direction_affineSpan,span,AffineSubspace.direction_top,finrank_top,hd]
  let b : AffineBasis (Fin (k+2)) ℝ E := ⟨f,ind,span⟩
  have re : range b = (s : Set E) := reg
  obtain ⟨p,hq,hp,ho⟩ := boundary_on_walk (s.finite_toSet.isCompact_convexHull ℝ).isClosed hit outside
  change p ∈ convexHull ℝ (s : Set E) at hp
  change p ∉ interior (convexHull ℝ (s : Set E)) at ho
  rw [← re] at hp ho
  obtain ⟨i,zero⟩ := missing_coordinate b hp ho
  let perm := Equiv.swap i (Fin.last (k+1))
  let b' := b.reindex perm
  have re' : range b' = (s : Set E) := by
    change range (b ∘ perm.symm) = _
    rw [Set.range_comp,Equiv.range_eq_univ,image_univ,re]
  have nonneg : ∀ j, 0 ≤ b'.coord j p := by
    change p ∈ {q | ∀ j, 0 ≤ b'.coord j q}
    rwa [← b'.convexHull_eq_nonneg_coord,re',←re]
  have lastZero : b'.coord (Fin.last (k+1)) p = 0 := by
    simpa [b',perm,AffineBasis.coord_reindex] using zero
  obtain ⟨c,r,_,disj,sites⟩ := rule.emptySpheres n ω support s selected
  have member (j) : b' j ∈ (s : Set E) := re' ▸ mem_range_self j
  choose F hF using fun j => (sites (member j)).1
  have eqF : ω ∘ F = b' := funext hF
  refine ⟨F,⟨?_,?_⟩,by rw [eqF,re']⟩
  · intro v w same
    apply b'.ind.injective
    rw [← hF v,← hF w,same]
  · change certified K (segment ℝ a u) (ω (F 0))
      (fun j : Fin (k+1) => ω (F j.succ)-ω (F 0)) ω
    simp_rw [hF]
    have inK (j) : b' j ∈ K := hF j ▸ support (F j)
    have sphere (j) : dist (b' j) c = r := (sites (member j)).2
    refine ⟨anchor_span b',inK 0,fun i => by simpa only [add_sub_cancel] using inK i.succ,
      ⟨p-b' 0,anchor_facet b' nonneg lastZero,by simpa using hq⟩,c,?_,?_⟩
    · intro i
      simp [sphere]
    · intro j _
      change ω j ∉ ball c (dist (b' 0) c)
      rw [sphere]
      exact Set.disjoint_left.mp disj (mem_range_self j)

def labels {k n : ℕ} (K S : Set E) (ω : Fin n → E) : Finset (Fin (k+2) → Fin n) := by
  classical
  exact Finset.univ.filter (fun F => labelEvent K S F ω)

omit [BorelSpace E] in

theorem walk_le {k n : ℕ} (hd : Module.finrank ℝ E = k+1) {K : Set E}
    (rule : Selection K (k+1)) (ω : Fin n → E) (support : ω ∈ samplesIn K n)
    (separate : (rule.cells n ω : Set (Finset E)).Pairwise
      (fun s t => Disjoint (interior (simplex s)) (interior (simplex t))))
    (a b : E) :
    (hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card ≤
      1 + (labels (k:=k) K (segment ℝ a b) ω).card := by
  classical
  let Z := hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)
  let O := labels (k:=k) K (segment ℝ a b) ω
  let near (s : Finset E) := a ∈ interior (simplex s)
  let vertices (F : Fin (k+2) → Fin n) := Finset.univ.image (ω ∘ F)
  have small : (Z.filter near).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro s t hs ht
    obtain ⟨hs,hs'⟩ := Finset.mem_filter.mp hs
    obtain ⟨ht,ht'⟩ := Finset.mem_filter.mp ht
    by_contra different
    exact Set.disjoint_left.mp (separate (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1 different)
      hs' ht'
  have sub : Z.filter (fun s => ¬near s) ⊆ O.image vertices := by
    intro s hs
    obtain ⟨hz,outside⟩ := Finset.mem_filter.mp hs
    obtain ⟨selected,hit⟩ := Finset.mem_filter.mp hz
    obtain ⟨F,ok,eqset⟩ := charge hd rule ω support selected a b hit outside
    have inO : F ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩
    apply Finset.mem_image.mpr
    refine ⟨F,inO,Finset.coe_injective ?_⟩
    simpa only [vertices,Finset.coe_image,Finset.coe_univ,image_univ] using eqset
  have far := (Finset.card_le_card sub).trans Finset.card_image_le
  change Z.card ≤ 1+O.card
  rw [← Finset.card_filter_add_card_filter_not near]
  exact Nat.add_le_add small far

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

theorem labels_card_le {k n : ℕ} (K S : Set E) (ω : Fin n → E) :
    (labels (k:=k) K S ω).card ≤ n^(k+2) := by
  classical
  simpa using (Finset.card_le_univ (labels (k:=k) K S ω))

theorem expected_le_label_sum {k n : ℕ} (hd : Module.finrank ℝ E = k+1) {K : Set E}
    (rule : Selection K (k+1)) (μ : Measure E) [IsProbabilityMeasure μ]
    (hK : MeasurableSet K) (supported : μ Kᶜ = 0)
    (separate : ∀ᵐ ω ∂sampleLaw μ n, (rule.cells n ω : Set (Finset E)).Pairwise
      (fun s u => Disjoint (interior (simplex s)) (interior (simplex u)))) (a b : E)
    (meas : ∀ F : Fin (k+2) → Fin n, MeasurableSet {ω | labelEvent K (segment ℝ a b) F ω}) :
    Integrable (fun ω => ((hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ))
      (sampleLaw μ n) ∧
    expected rule μ n a b ≤ 1 + ∑ F : Fin (k+2) → Fin n,
      (sampleLaw μ n).real {ω | labelEvent K (segment ℝ a b) F ω} := by
  classical
  let M := sampleLaw μ n
  let cnt (ω : Fin n → E) : ℝ := (hits (rule.cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card
  let P (F : Fin (k+2) → Fin n) := {ω | labelEvent K (segment ℝ a b) F ω}
  let Y (F : Fin (k+2) → Fin n) := (P F).indicator (1 : (Fin n → E) → ℝ)
  have hY (F) : Integrable (Y F) M := (integrable_const (1:ℝ)).indicator (meas F)
  have hsum : Integrable (fun ω => ∑ F, Y F ω) M := integrable_finsetSum _ (fun F _ => hY F)
  have major : Integrable (fun ω => 1 + ∑ F, Y F ω) M := (integrable_const (1:ℝ)).add hsum
  have le : ∀ᵐ ω ∂M, cnt ω ≤ 1+∑ F, Y F ω := by
    filter_upwards [ae_samplesIn μ supported n,separate] with ω hω sep
    have h := walk_le hd rule ω hω sep a b
    have cast : cnt ω ≤ 1 + ((labels (k:=k) K (segment ℝ a b) ω).card : ℝ) := by dsimp [cnt]; exact_mod_cast h
    simpa [labels,Y,P,Set.indicator,Finset.sum_ite] using cast
  obtain ⟨_,hm⟩ := MeasurableSimplices.measurable_ball_and_segment_counts
    (fun I : Finset (Fin n) => I) (rule.index n) (rule.cells n)
    (rule.decision n) (rule.encodes n) (rule.distinct n)
  let D := samplesIn K n
  have md : MeasurableSet D := measurableSet_samplesIn hK n
  let outside : Set (Fin n → E) := Dᶜ
  have mext : Measurable (D.indicator cnt) := by
    apply measurable_of_restrict_of_restrict_compl md
    · change Measurable (fun ω : D => D.indicator cnt ω.val)
      simpa only [Set.indicator_of_mem (Subtype.property _)] using hm a b
    · change Measurable (fun ω : outside => D.indicator cnt ω.val)
      have out (ω : outside) : ω.val ∉ D := ω.property
      simpa only [Set.indicator_of_notMem (out _)] using (measurable_const : Measurable (fun _ : outside => (0:ℝ)))
  have eq : D.indicator cnt =ᵐ[M] cnt := by
    filter_upwards [ae_samplesIn μ supported n] with ω hω using Set.indicator_of_mem hω _
  have nonneg (ω) : 0 ≤ cnt ω := Nat.cast_nonneg _
  have integ : Integrable cnt M := major.mono' (mext.aestronglyMeasurable.congr eq) (by
    filter_upwards [le] with ω hω using (by simpa only [Real.norm_eq_abs,abs_of_nonneg (nonneg ω)] using hω))
  refine ⟨integ,?_⟩
  calc
    expected rule μ n a b ≤ ∫ ω, 1 + ∑ F, Y F ω ∂M := integral_mono_ae integ major le
    _ = _ := by
      rw [integral_add (integrable_const _) hsum,integral_finsetSum _ (fun F _ => hY F)]
      simp only [integral_const,probReal_univ,one_smul]
      congr 1
      exact Finset.sum_congr rfl (fun F _ => integral_indicator_one (meas F))

end Crossings.VolumeWalkFacets
