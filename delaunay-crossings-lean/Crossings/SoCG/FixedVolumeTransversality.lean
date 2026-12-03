-- Transversality to the facets for the volume crossing bound.
import Crossings.SliceFacetAvoidance
import Crossings.VolumeTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
namespace Crossings.SoCG.FixedSegment
open Set MeasureTheory SliceGeneralPosition Occupancy
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem hyperplane_null_of_ac {μ : Measure E}
    (ac : μ ≪ volume) : HyperplaneNull μ := by
  intro v hv c
  let L := (innerSL ℝ v).toLinearMap.toAffineMap
  let A : AffineSubspace ℝ E := (affineSpan ℝ ({c}:Set ℝ)).comap L
  have mem (x : E) : x∈A ↔ ⟪v,x⟫_ℝ=c := AffineSubspace.mem_affineSpan_singleton ℝ ℝ
  have proper : A≠⊤ := by
    intro h
    have a := (mem 0).mp (h ▸ AffineSubspace.mem_top ℝ E 0)
    have b := (mem v).mp (h ▸ AffineSubspace.mem_top ℝ E v)
    simp only [inner_zero_right] at a
    exact hv (inner_self_eq_zero.mp (b.trans a.symm))
  have eqn : {x | ⟪v,x⟫_ℝ=c}=(A:Set E) := Set.ext fun x => (mem x).symm
  exact ac (eqn ▸ Measure.addHaar_affineSubspace volume A proper)

private theorem restrict_law {X : Type} [MeasurableSpace X] {k n : ℕ} (F : Fin k ↪ Fin n)
    (ν : Measure X) [IsProbabilityMeasure ν] : MeasurePreserving (fun ω : Fin n → X => ω ∘ F)
      (sampleLaw ν n) (sampleLaw ν k) := by
  classical
  let T := ((range F)ᶜ : Set (Fin n))
  let G := (Fintype.equivFin T).symm
  let e := ((Equiv.ofInjective F F.injective).sumCongr G).trans (Equiv.Set.sumCompl (range F))
  let a := measurePreserving_arrowCongr' (fun _ : Fin n => ν)
    (fun _ : Fin k ⊕ Fin (Fintype.card T) => ν) e.symm (MeasurableEquiv.refl X)
    (fun _ => MeasurePreserving.id ν)
  let b := measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (Fintype.card T) => ν)
  exact measurePreserving_fst.comp (b.comp a)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem outside_flat {k : ℕ} (v : Fin k → E) (q : E)
    (hi : LinearIndependent ℝ (fun j => v j-q)) : q ∉ affineSpan ℝ (range v) := by
  intro hq
  obtain ⟨S,w,hw,atq⟩ := eq_affineCombination_of_mem_affineSpan hq
  rw [S.affineCombination_eq_linear_combination v w hw] at atq
  have rel : ∑ j ∈ S, w j • (v j-q) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw,one_smul,← atq,sub_self]
  have zer := (linearIndependent_iff'.mp hi) S w rel
  have sum0 : ∑ j ∈ S, w j=0 := Finset.sum_eq_zero (fun j hj => zer j hj)
  linarith

theorem endpoint_avoids {μ : Measure E} [IsProbabilityMeasure μ] (hyp : HyperplaneNull μ)
    (q : E) (k n : ℕ) (hk : k≤Module.finrank ℝ E) :
    ∀ᵐ ω ∂sampleLaw μ n, ∀ F : Fin k ↪ Fin n, q ∉ affineSpan ℝ (range (ω ∘ F)) := by
  apply ae_all_iff.mpr
  intro F
  filter_upwards [(restrict_law F μ).quasiMeasurePreserving.tendsto_ae (iid_independent μ hyp q k hk)] with ω h
  exact outside_flat _ _ h

theorem fixed_line_avoids {μ : Measure E} [IsProbabilityMeasure μ] (hyp : HyperplaneNull μ)
    (a b : E) (k n : ℕ) (hk : k < Module.finrank ℝ E) :
    ∀ᵐ ω ∂sampleLaw μ n, ∀ F : Fin k ↪ Fin n, ∀ t : ℝ,
      a+t • (b-a) ∉ affineSpan ℝ (range (ω ∘ F)) := by
  by_cases same : b=a
  · subst b; simpa using endpoint_avoids hyp a k n hk.le
  let W := (ℝ ∙ (b-a))ᗮ
  let P := W.orthogonalProjectionOnto
  let ν := μ.map P
  have pd : P (b-a)=0 := W.orthogonalProjectionOnto_eq_zero_iff.mpr
    ((ℝ ∙ (b-a)).le_orthogonal_orthogonal (Submodule.subset_span (by simp)))
  have dim := (ℝ ∙ (b-a)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (sub_ne_zero.mpr same)] at dim
  have hk' : k≤Module.finrank ℝ W := by dsimp [W]; omega
  have plaw : HyperplaneNull ν := by
    intro v hv c
    have hm : MeasurableSet {x : W | ⟪v,x⟫_ℝ=c} := isClosed_eq (by fun_prop) continuous_const |>.measurableSet
    rw [show ν=μ.map P from rfl,Measure.map_apply P.continuous.measurable hm]
    have h := hyp (v:E) (fun eq => hv (Subtype.ext eq)) c
    change μ {x | ⟪v,W.orthogonalProjectionOnto x⟫_ℝ=c}=0
    simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using h
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff P.continuous.measurable.aemeasurable).mpr inferInstance
  have projlaw : MeasurePreserving (fun ω : Fin n → E => P ∘ ω) (sampleLaw μ n) (sampleLaw ν n) :=
    ⟨Measurable.of_eval (fun j => P.continuous.measurable.comp (measurable_pi_apply j)),
      Measure.pi_map_pi (f:=fun _ => P) (μ:=fun _ => μ) (fun _ => P.continuous.measurable.aemeasurable)⟩
  filter_upwards [projlaw.quasiMeasurePreserving.tendsto_ae (endpoint_avoids plaw (P a) k n hk')] with ω h
  intro F t hit
  let A := affineSpan ℝ (range ((P ∘ ω) ∘ F))
  have le : affineSpan ℝ (range (ω ∘ F)) ≤ A.comap P.toLinearMap.toAffineMap := by
    apply affineSpan_le.mpr
    rintro z ⟨i,rfl⟩
    exact mem_affineSpan ℝ (mem_range_self i)
  have inc : P (a+t • (b-a))∈A := le hit
  rw [map_add,map_smul,pd,smul_zero,add_zero] at inc
  exact h F inc

theorem transverse {μ : Measure E} [IsProbabilityMeasure μ] (hyp : HyperplaneNull μ)
    (a b : E) (n : ℕ) :
    ∀ᵐ ω ∂sampleLaw μ n,
      (∀ k < Module.finrank ℝ E, ∀ F : Fin k ↪ Fin n, ∀ t : ℝ,
        a+t • (b-a) ∉ affineSpan ℝ (range (ω ∘ F))) ∧
      (∀ k ≤ Module.finrank ℝ E, ∀ F : Fin k ↪ Fin n,
        let H := affineSpan ℝ (range (ω ∘ F))
        a ∉ H ∧ b ∉ H ∧ (∀ t : ℝ, a+t • (b-a)∈H → b-a∉H.direction)) := by
  have line : ∀ᵐ ω ∂sampleLaw μ n, ∀ k, ∀ hk : k<Module.finrank ℝ E,
      ∀ F : Fin k ↪ Fin n, ∀ t : ℝ, a+t • (b-a)∉affineSpan ℝ (range (ω ∘ F)) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => fixed_line_avoids hyp a b k n hk
  have q (u : E) : ∀ᵐ ω ∂sampleLaw μ n, ∀ k, ∀ hk : k≤Module.finrank ℝ E,
      ∀ F : Fin k ↪ Fin n,u∉affineSpan ℝ (range (ω ∘ F)) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => endpoint_avoids hyp u k n hk
  filter_upwards [line,q a,q b] with ω hl ha hb
  refine ⟨hl,?_⟩
  intro k hk F
  refine ⟨ha k hk F,hb k hk F,?_⟩
  intro t hit dir
  apply ha k hk F
  let H := affineSpan ℝ (range (ω ∘ F))
  have v := H.vadd_mem_of_mem_direction (H.direction.smul_mem (-t) dir) hit
  simpa [vadd_eq_add, neg_smul,add_comm,add_left_comm,add_assoc] using v

theorem ac_of_density {K : Set E} (hK : MeasurableSet K) {μ : Measure E} [IsProbabilityMeasure μ]
    {m M : ℝ} (h : VolumeTheorem.Density K μ m M) : μ ≪ volume := by
  intro S hS
  let T := toMeasurable volume S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have nullT : volume T=0 := (measure_toMeasurable S).trans hS
  have nT : volume (T∩K)=0 := measure_mono_null inter_subset_left nullT
  have bnd := (h.2 (T∩K) inter_subset_right (hT.inter hK)).2
  have ν0 : μ.real (T∩K)=0 := by simpa [measureReal_def,nT] using le_antisymm bnd (by simp [measureReal_def,nT])
  have nul : μ T=0 := (measure_inter_conull (s:=T) h.1).symm.trans ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp ν0)
  exact measure_mono_null (subset_toMeasurable _ _) nul

theorem volume_segment {K : Set E} (hK : MeasurableSet K) {μ : Measure E} [IsProbabilityMeasure μ]
    {m M : ℝ} (law : VolumeTheorem.Density K μ m M) (a b : E) (n : ℕ) :
    ∀ᵐ ω ∂sampleLaw μ n,
      (∀ k < Module.finrank ℝ E, ∀ F : Fin k ↪ Fin n, ∀ t : ℝ,
        a+t • (b-a) ∉ affineSpan ℝ (range (ω ∘ F))) ∧
      (∀ k ≤ Module.finrank ℝ E, ∀ F : Fin k ↪ Fin n,
        let H := affineSpan ℝ (range (ω ∘ F))
        a ∉ H ∧ b ∉ H ∧ (∀ t : ℝ, a+t • (b-a)∈H → b-a∉H.direction)) :=
  transverse (hyperplane_null_of_ac (ac_of_density hK law)) a b n

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem enumerated_face {k n : ℕ} {ω : Fin n → E}
    (F : Fin (k+1) ↪ Fin n) (B : AffineBasis (Fin (k+1)) ℝ E) (sites : ∀ i, B i=ω (F i))
    (T : Finset (Fin (k+1))) :
    ∃ F' : Fin T.card ↪ Fin n, range (ω ∘ F') = B '' (T : Set (Fin (k+1))) := by
  classical
  let e := (T.orderIsoOfFin rfl).toEquiv
  let G := e.toEmbedding.trans ((Function.Embedding.subtype _).trans F)
  refine ⟨G,?_⟩
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨e j,(e j).property,sites _⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    exact ⟨i,by change ω (F (e i))=B j; rw [hi]; exact (sites j).symm⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem on_face {k : ℕ} (B : AffineBasis (Fin (k+1)) ℝ E) (p : E)
    (T : Finset (Fin (k+1))) (outside : ∀ j, j ∉ T → B.coord j p=0) :
    p ∈ affineSpan ℝ (B '' (T : Set (Fin (k+1)))) := by
  have h := affineCombination_mem_affineSpan_image (B.sum_coord_apply_eq_one p)
    (s':=(T : Set (Fin (k+1)))) (fun j _ => outside j) B
  simpa only [B.affineCombination_coord_eq_self] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem boundary_witness {C : Set E} (closed : IsClosed C) {a b : E}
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

theorem new_simplex {K : Set E} (hK : MeasurableSet K) {μ : Measure E} [IsProbabilityMeasure μ]
    {m M : ℝ} (law : VolumeTheorem.Density K μ m M) (a b : E) (n d : ℕ)
    (dim : Module.finrank ℝ E=d) :
    ∀ᵐ ω ∂sampleLaw μ n, ∀ (F : Fin (d+1) ↪ Fin n) (B : AffineBasis (Fin (d+1)) ℝ E),
      (∀ i, B i=ω (F i)) → (interior (convexHull ℝ (range B)) ∩ segment ℝ a b).Nonempty →
      a ∉ interior (convexHull ℝ (range B)) →
      ∃ t ∈ Ioo (0:ℝ) 1, ∃ i : Fin (d+1),
        let p := a+t • (b-a)
        B.coord i p=0 ∧ (∀ j, j≠i → 0<B.coord j p) ∧
        b-a ∉ (affineSpan ℝ (B '' ({i}ᶜ : Set (Fin (d+1))))).direction := by
  classical
  filter_upwards [volume_segment hK law a b n] with ω hh
  obtain ⟨lower,planes⟩ := hh
  intro F B sites hit outside
  obtain ⟨p,segp,hp,hb⟩ := boundary_witness ((finite_range B).isCompact_convexHull ℝ).isClosed hit outside
  rw [segment_eq_image'] at segp
  obtain ⟨t,interval,rfl⟩ := segp
  let p := a+t • (b-a)
  have hnon : ∀ i, 0≤B.coord i p := by
    rw [B.convexHull_eq_nonneg_coord] at hp
    exact hp
  rw [B.interior_convexHull] at hb
  change ¬ ∀ i, 0<B.coord i p at hb
  push Not at hb
  obtain ⟨i,hi⟩ := hb
  have zero := le_antisymm hi (hnon i)
  let T := (Finset.univ : Finset (Fin (d+1))).erase i
  have subT : (T : Set (Fin (d+1)))={i}ᶜ := by ext; simp [T]
  have cardT : T.card=d := by simp [T]
  have cp := on_face B p T (by
    intro j hj
    have : j=i := by simpa [T] using hj
    simpa [this] using zero)
  obtain ⟨I,hI⟩ := enumerated_face F B sites T
  have hpI : p ∈ affineSpan ℝ (range (ω ∘ I)) := hI ▸ cp
  obtain ⟨haI,hbI,trans⟩ := planes T.card (by omega) I
  have t0 : t≠0 := by intro e; exact haI (by simpa [p,e] using hpI)
  have t1 : t≠1 := by intro e; exact hbI (by simpa [p,e,add_comm] using hpI)
  refine ⟨t,⟨lt_of_le_of_ne interval.1 (Ne.symm t0),lt_of_le_of_ne interval.2 t1⟩,i,zero,?_,?_⟩
  · intro j ne
    refine lt_of_le_of_ne (hnon j) ?_
    intro z
    let U := T.erase j
    have jc : j∈T := by simp [T,ne]
    have small : U.card < Module.finrank ℝ E := by
      calc
        U.card < T.card := Finset.card_erase_lt_of_mem jc
        _ = Module.finrank ℝ E := cardT.trans dim.symm
    have back := on_face B p U (by
      intro l hl
      by_cases q : l=j
      · simpa [q] using z.symm
      · have : l=i := by simpa [U,T,q] using hl
        simpa [this] using zero)
    obtain ⟨J,hJ⟩ := enumerated_face F B sites U
    exact lower U.card small J t (hJ ▸ back)
  · rw [← subT,← hI]
    exact trans t hpI

theorem new_selected_simplex {K : Set E} (hK : MeasurableSet K) {μ : Measure E} [IsProbabilityMeasure μ]
    {m M : ℝ} (law : VolumeTheorem.Density K μ m M) (a b : E) (n k : ℕ)
    (dim : Module.finrank ℝ E=k+1) (rule : RegularTheorem.Selection K (k+1)) :
    ∀ᵐ ω ∂sampleLaw μ n, ∀ v ∈ rule.cells n ω,
      (interior (WindowWalk.simplex v) ∩ segment ℝ a b).Nonempty →
      a ∉ interior (WindowWalk.simplex v) →
      ∃ B : AffineBasis (Fin (k+2)) ℝ E, range B = (v:Set E) ∧
        ∃ t ∈ Ioo (0:ℝ) 1, ∃ i : Fin (k+2),
          let p := a+t • (b-a)
          B.coord i p=0 ∧ (∀ j, j≠i → 0<B.coord j p) ∧
          b-a ∉ (affineSpan ℝ (B '' ({i}ᶜ : Set (Fin (k+2))))).direction := by
  classical
  filter_upwards [new_simplex hK law a b n (k+1) dim, WindowWalk.ae_samplesIn μ law.1 n] with ω point support
  intro v hv hit outside
  obtain ⟨f,he,rangeF⟩ := VolumeWalkFacets.charge dim rule ω support hv a b hit outside
  let F : Fin (k+2) ↪ Fin n := ⟨f,he.1⟩
  have span : affineSpan ℝ (range (ω ∘ f)) = ⊤ := by
    rw [rangeF,← interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact hit.mono inter_subset_left
  have ind : AffineIndependent ℝ (ω ∘ f) := by
    apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ (ω ∘ f) (n:=k+1) (by simp)).mpr
    rw [← direction_affineSpan,span,AffineSubspace.direction_top,finrank_top,dim]
  let B : AffineBasis (Fin (k+2)) ℝ E := ⟨ω ∘ f,ind,span⟩
  have br : range B = (v:Set E) := rangeF
  refine ⟨B,br,point F B (fun _ => rfl) ?_ ?_⟩ <;> rwa [br]

end Crossings.SoCG.FixedSegment
