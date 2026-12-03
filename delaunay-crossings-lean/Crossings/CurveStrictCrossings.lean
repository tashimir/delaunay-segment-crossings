-- Borel counting of strict Delaunay tetrahedra crossed by one fixed segment.
import Crossings.CurveSimultaneousPhysical
import Crossings.MeasurableSimplices
import Crossings.CurveSimultaneousRates
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section
namespace Crossings.CurveStrictCrossings
open Set Metric Filter MeasureTheory CircleGeometry CurveSimultaneousPhysical MeasurableSimplices
open scoped Topology

variable {n : ℕ}

def SphereWitness (s : Fin n → Space) (I : Finset (Fin n)) : Prop :=
  ∃ c : Space, ∃ R> (0:ℝ), (∀ i∈I, s i∈sphere c R) ∧ ∀ j∉I, R<dist (s j) c

theorem measurable_sphere (I : Finset (Fin n)) :
    MeasurableSet {s : Fin n → Space | SphereWitness s I} := by
  classical
  let Z := (Fin n → Space) × (Space × ℝ)
  let C : Set Z := ⋂ i : {i // i∈I}, {z | dist (z.1 i) z.2.1 = z.2.2}
  let O : Set Z := {z | 0<z.2.2} ∩ ⋂ j : {j // j∉I}, {z | z.2.2 < dist (z.1 j) z.2.1}
  have closedC : IsClosed C := isClosed_iInter fun i => isClosed_eq
    (((continuous_apply (i:Fin n)).comp continuous_fst).dist (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)
  have openO : IsOpen O := (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt (continuous_snd.comp continuous_snd)
      (((continuous_apply (j:Fin n)).comp continuous_fst).dist (continuous_fst.comp continuous_snd)))
  let : LocallyCompactSpace O := openO.locallyCompactSpace
  have pre := closedC.preimage (continuous_subtype_val (p:=fun z => z∈O))
  have σ := isSigmaCompact_univ.of_isClosed_subset pre (subset_univ _)
  let f : O → (Fin n → Space) := fun z => z.val.1
  have proj := σ.image (f:=f) (continuous_fst.comp continuous_subtype_val)
  obtain ⟨K,hK,eq⟩ := proj
  have correct : {s : Fin n → Space | SphereWitness s I} = f '' ((↑) ⁻¹' C : Set O) := by
    ext s
    constructor
    · rintro ⟨c,R,hR,onSphere,out⟩
      let z : Z := (s,c,R)
      have inside : z∈O := ⟨hR,mem_iInter.mpr fun j => out j j.property⟩
      exact ⟨⟨z,inside⟩,mem_iInter.mpr (fun i => mem_sphere.mp (onSphere i i.property)),rfl⟩
    · rintro ⟨⟨⟨s,c,R⟩,hO⟩,hC,rfl⟩
      exact ⟨c,R,hO.1,(fun i hi => mem_sphere.mpr (mem_iInter.mp hC ⟨i,hi⟩)),
        fun j hj => mem_iInter.mp hO.2 ⟨j,hj⟩⟩
  rw [correct,←eq]
  exact MeasurableSet.iUnion fun k => (hK k).measurableSet

def Condition (s : Fin n → Space) (a b : Space) (I : Finset (Fin n)) : Prop :=
  (∃ e : Fin 4 → Fin n, range e = (I:Set (Fin n)) ∧ AffineIndependent ℝ (s ∘ e)) ∧
  SphereWitness s I ∧ (interior (WindowWalk.simplex (sampledVertices I s)) ∩ segment ℝ a b).Nonempty

theorem measurable_condition (a b : Space) (I : Finset (Fin n)) :
    MeasurableSet {s : Fin n → Space | Condition s a b I} := by
  classical
  have independent (e : Fin 4 → Fin n) : MeasurableSet {s : Fin n → Space |
      range e=(I:Set (Fin n)) ∧ AffineIndependent ℝ (s ∘ e)} :=
    by
      have O : IsOpen {p : Fin 4 → Space | AffineIndependent ℝ p} := isOpen_setOfPred_affineIndependent
      have c : Continuous (fun s : Fin n → Space => s ∘ e) := continuous_pi fun i => continuous_apply (e i)
      exact (MeasurableSet.const _).inter (O.preimage c).measurableSet
  exact (show MeasurableSet {s : Fin n → Space | ∃ e : Fin 4 → Fin n,
    range e=(I:Set (Fin n)) ∧ AffineIndependent ℝ (s ∘ e)} by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion independent).inter
    ((measurable_sphere I).inter (isOpen_interior_simplex_hits I (segment ℝ a b)).measurableSet)

def cells (s : Fin n → Space) (a b : Space) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (Condition s a b)

theorem measurable_count (a b : Space) :
    Measurable (fun s : Fin n → Space => ((cells s a b).card:ℝ)) := by
  classical
  let S := fun I : Finset (Fin n) => {s : Fin n → Space | Condition s a b I}
  have count (s : Fin n → Space) : ((cells s a b).card:ℝ) =
      ∑ I : Finset (Fin n), (S I).indicator (fun _ => (1:ℝ)) s := by
    simpa only [cells,Set.indicator,S,Set.mem_ofPred_eq] using
      Finset.natCast_card_filter (R:=ℝ) (fun I : Finset (Fin n) => s ∈ S I) Finset.univ
  simp_rw [count]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (measurable_condition a b i))

theorem common_subset (s : Fin n → Space) {u v a b : Space} {ρ : ℝ}
    (ha : a∈ball u ρ) (hb : b∈ball v ρ) : commonCells s u v ρ ⊆ cells s a b := by
  classical
  intro I hI
  obtain ⟨ind,sw,cross⟩ := (Finset.mem_filter.mp hI).2
  obtain ⟨p,hs,hp⟩ := cross a ha b hb
  have eq : (sampledVertices I s : Set Space)=s '' (I:Set (Fin n)) := by
    ext y; simp [sampledVertices]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,ind,sw,p,?_,openSegment_subset_segment _ _ _ hs⟩
  change p ∈ interior (convexHull ℝ (sampledVertices I s : Set Space))
  rwa [eq]

theorem integrable_count (μ : Measure (Fin n → Space)) [IsFiniteMeasure μ] (a b : Space) :
    Integrable (fun s : Fin n → Space => ((cells s a b).card:ℝ)) μ := by
  apply (integrable_const (c:=(Fintype.card (Finset (Fin n)):ℝ))).mono'
    (measurable_count a b).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Finset.card_le_univ _

theorem strict_liminf (μ : Measure Space) [IsProbabilityMeasure μ] {u v a b : Space}
    {ρ p L c : ℝ} (hL : 0<L) (hc : 0<c) (ha : a∈ball u ρ) (hb : b∈ball v ρ)
    (tail : ∀ᶠ n : ℕ in Filter.atTop, (Occupancy.sampleLaw μ n).real
      {s | ((commonCells s u v ρ).card:ℝ)<L*(n:ℝ)^p} ≤ Real.exp (-c*(n:ℝ)^(1/3:ℝ))) :
    (L:EReal) ≤ Filter.liminf (fun n : ℕ =>
      (((∫ s, ((cells s a b).card:ℝ) ∂Occupancy.sampleLaw μ n)/(n:ℝ)^p:ℝ):EReal)) Filter.atTop := by
  have lower := CurveSimultaneousRates.expectation_from_cells μ (fun _ s => commonCells s u v ρ)
    (fun _ s => ((cells s a b).card:ℝ)) hL hc (fun _ => measurable_count a b)
    (fun _ => integrable_count _ a b) (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall
      fun s => by exact_mod_cast Finset.card_le_card (common_subset s ha hb)) tail
  rw [le_liminf_iff]
  intro k hk
  obtain ⟨q,hkq,hqL⟩ := EReal.exists_between_coe_real hk
  have hq : q<L := EReal.coe_lt_coe_iff.mp hqL
  have h := lower (L-q) (sub_pos.mpr hq)
  filter_upwards [h,Filter.eventually_ge_atTop 1] with n hn hn1
  have pos : 0<(n:ℝ)^p := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
  rw [show L-(L-q)=q by ring] at hn
  exact hkq.trans_le (EReal.coe_le_coe_iff.mpr ((le_div_iff₀ pos).mpr hn))

end Crossings.CurveStrictCrossings
