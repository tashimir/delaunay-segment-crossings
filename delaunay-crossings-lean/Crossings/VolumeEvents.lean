-- Borel tests for a specified empty spherical simplex and one of its facets.
import Crossings.VolumeLaw

noncomputable section

namespace Crossings.VolumeEvents

open Set MeasureTheory Metric VolumeDisplacements VolumeCandidate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem exists_closed {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [SigmaCompactSpace (X × Y)]
    {P : X → Y → Prop} (closed : IsClosed {q : X × Y | P q.1 q.2}) :
    MeasurableSet {x | ∃ y, P x y} := by
  have h := (isSigmaCompact_univ.of_isClosed_subset closed (subset_univ _)).image continuous_fst
  obtain ⟨F,hF,eq⟩ := h
  have id : Prod.fst '' {q : X × Y | P q.1 q.2} = {x | ∃ y, P x y} := by ext; simp
  rw [← id,← eq]
  exact .iUnion (fun i => (hF i).isClosed.measurableSet)

private theorem closed_forall {X I : Type*} [TopologicalSpace X] {P : I → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter h

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [SigmaCompactSpace X]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem facet_measurable {k : ℕ} (x : X → E) (z : X → Fin (k+1) → E)
    (hx : Continuous x) (hz : ∀ i, Continuous (fun v => z v i))
    {S : Set E} (hS : IsClosed S) :
    MeasurableSet {v | ∃ p ∈ facet (z v), x v+p ∈ S} := by
  classical
  let a : X → Fin (k+1) → E := fun (v : X) => Fin.cons (α:=fun _ => E) (0:E) (fun i : Fin k => z v i.castSucc)
  have ha (i : Fin (k+1)) : Continuous (fun v => a v i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [a] using (continuous_const : Continuous (fun _ : X => (0:E)))
    · simpa [a] using hz j.castSucc
  let P := fun (t : Finset (Fin (k+1))) (v : X) (w : Fin (k+1) → ℝ) =>
    (∀ i : t, 0 ≤ w i) ∧ ∑ i ∈ t, w i = 1 ∧ x v+(∑ i ∈ t, w i • a v i) ∈ S
  have mP (t) : MeasurableSet {v | ∃ w, P t v w} := by
    apply exists_closed
    have ev (j : Fin (k+1)) : Continuous (fun p : X × (Fin (k+1) → ℝ) => p.2 j) := (continuous_apply j).comp continuous_snd
    exact (closed_forall fun i : t => isClosed_le continuous_const (ev i.val)).inter
      ((isClosed_eq (continuous_finsetSum t fun i _ => ev i) continuous_const).inter
      (hS.preimage ((hx.comp continuous_fst).add (continuous_finsetSum t fun i _ =>
        (ev i).smul ((ha i).comp continuous_fst)))))
  have eq : {v | ∃ p ∈ facet (z v), x v+p ∈ S} = ⋃ t, {v | ∃ w, P t v w} := by
    ext v
    have hr : facet (z v) = convexHull ℝ (range (a v)) := by simp [a,facet]
    simp only [Set.mem_ofPred_eq,mem_iUnion,hr,convexHull_range_eq_exists_affineCombination]
    constructor
    · rintro ⟨p,⟨t,w,hw,h1,he⟩,hp⟩
      rw [t.affineCombination_eq_linear_combination _ _ h1] at he
      exact ⟨t,w,fun i => hw _ i.2,h1,he ▸ hp⟩
    · rintro ⟨t,w,hw,h1,hp⟩
      exact ⟨_,⟨t,w,fun i hi => hw ⟨i,hi⟩,h1,t.affineCombination_eq_linear_combination _ _ h1⟩,hp⟩
  rw [eq]
  exact .iUnion mP

abbrev Data (E : Type*) (k N : ℕ) := (E × (Fin (k+1) → E)) × (Fin N → E)

def event {k N : ℕ} (K S : Set E) : Set (Data E k N) :=
  {p | certified K S p.1.1 (fun i => p.1.2 i-p.1.1) p.2}

theorem measurable_event {k N : ℕ} (hd : Module.finrank ℝ E = k+1) {K S : Set E}
    (hK : IsClosed K) (hS : IsClosed S) : MeasurableSet (event (k:=k) (N:=N) K S) := by
  let x := fun p : Data E k N => p.1.1
  let z := fun (p : Data E k N) i => p.1.2 i-p.1.1
  have hx : Continuous x := continuous_fst.comp continuous_fst
  have hz (i) : Continuous (fun p => z p i) := ((continuous_apply i).comp
    (continuous_snd.comp continuous_fst)).sub hx
  have span : MeasurableSet {p | Submodule.span ℝ (range (z p)) = ⊤} := by
    have rank : Fintype.card (Fin (k+1)) = Module.finrank ℝ E := by simp [hd]
    convert (isOpen_setOfPred_linearIndependent (𝕜:=ℝ) (E:=E)).measurableSet.preimage
      (continuous_pi hz).measurable using 1
    ext p
    exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge rank,
      fun h => h.span_eq_top_of_card_eq_finrank rank⟩
  let C := fun (p : Data E k N) (c : E) =>
    (∀ i, dist (x p+z p i) c = dist (x p) c) ∧ (∀ i, dist (x p) c ≤ dist (p.2 i) c)
  have sphere : MeasurableSet {p | ∃ c, C p c} := by
    apply exists_closed
    exact (closed_forall fun i => isClosed_eq (((hx.add (hz i)).comp continuous_fst).dist continuous_snd)
      ((hx.comp continuous_fst).dist continuous_snd)).inter (closed_forall fun i =>
      isClosed_le ((hx.comp continuous_fst).dist continuous_snd)
        (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).dist continuous_snd))
  have body := (hK.preimage hx).measurableSet.inter (closed_forall (fun i => hK.preimage (hx.add (hz i)))).measurableSet
  convert span.inter (body.inter ((facet_measurable x z hx hz hS).inter sphere)) using 1
  ext p
  simp [event,certified,Occupancy.missed,Set.mem_pi,mem_ball,C,x,z,and_assoc]

end Crossings.VolumeEvents
