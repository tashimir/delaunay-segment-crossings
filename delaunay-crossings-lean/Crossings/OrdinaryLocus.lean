-- Openness of ordinary contact incidence in each chart and of the interior queries at which every supporting ball has only ordinary contacts.
import Crossings.FiniteContacts
import Crossings.SupportFamily

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Crossings.OrdinaryLocus

open OrdinaryPower SupportFamily FiniteContacts

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {V : Set F}

def ChartOrdinary (e : OpenPartialHomeomorph E V) (b : F × ℝ) (p : V) : Prop :=
  p ∈ e.target ∧ ∀ u : E, ‖u‖ = 1 →
    0 < curvature (chartPower (fun x => (e x : F))) (b,e.symm p) (0,u)

def Ordinary (e : ι → OpenPartialHomeomorph E V) (b : F × ℝ) (p : V) : Prop :=
  ∃ i, ChartOrdinary (e i) b p

theorem chartOrdinary_isOpen (e : OpenPartialHomeomorph E V)
    (hs : ContDiffOn ℝ 2 (fun x => (e x : F)) e.source) :
    IsOpen {w : (F × ℝ) × V | ChartOrdinary e w.1 w.2} := by
  let S := Metric.sphere (0 : E) 1
  let X := ((F × ℝ) × V) × S
  let D : Set X := {a | a.1.2 ∈ e.target}
  let coord (a : X) := (a.1.1,e.symm a.1.2)
  let dir (a : X) : (F × ℝ) × E := (0,a.2)
  let f := chartPower (fun x => (e x : F))
  let H (a : X) := curvature f (coord a) (dir a)
  have hD : IsOpen D := e.open_target.preimage (continuous_snd.comp continuous_fst)
  have hdir : Continuous dir := continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)
  have hH : ContinuousOn H D := by
    intro a ha
    have hcoord : ContinuousAt coord a :=
      (continuous_fst.comp continuous_fst).continuousAt.prodMk
        (ContinuousAt.comp (f := fun a : X => a.1.2) (x := a)
          (e.continuousAt_symm ha) (continuous_snd.comp continuous_fst).continuousAt)
    have hfa : ContDiffAt ℝ 2 f (coord a) := chartPower_contDiffAt _ _
      (hs.contDiffAt (e.open_source.mem_nhds (e.map_target ha)))
    have hhes : ContinuousAt (fun x => fderiv ℝ (fderiv ℝ f) (coord x)) a :=
      ContinuousAt.comp (f := coord) (x := a)
        (((hfa.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
          (by norm_num)).continuousAt) hcoord
    exact ((hhes.clm_apply hdir.continuousAt).clm_apply hdir.continuousAt).continuousWithinAt
  have hopen := hH.isOpen_inter_preimage hD (isOpen_Ioi (a := (0:ℝ)))
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨b,p⟩ hp
  obtain ⟨W,T,hW,_,hb,hT,hWT⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (b,p))) (isCompact_univ (X := S)) hopen
    (by rintro ⟨w,s⟩ ⟨(rfl : w = (b,p)),_⟩
        exact ⟨hp.1,hp.2 s (mem_sphere_zero_iff_norm.mp s.2)⟩)
  have htarget : {w : (F × ℝ) × V | w.2 ∈ e.target} ∈ 𝓝 (b,p) :=
    (e.open_target.preimage continuous_snd).mem_nhds hp.1
  filter_upwards [hW.mem_nhds (hb (mem_singleton _)), htarget] with w hw ht
  refine ⟨ht, ?_⟩
  intro u hu
  let s : S := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  exact (hWT (a := (w,s)) (mk_mem_prod hw (hT (mem_univ s)))).2

theorem ordinary_isOpen (e : ι → OpenPartialHomeomorph E V)
    (hs : ∀ i, ContDiffOn ℝ 2 (fun x => (e i x : F)) (e i).source) :
    IsOpen {w : (F × ℝ) × V | Ordinary e w.1 w.2} := by
  change IsOpen {w : (F × ℝ) × V | ∃ i, ChartOrdinary (e i) w.1 w.2}
  simp only [ofPred_exists]
  exact isOpen_iUnion fun i => chartOrdinary_isOpen _ (hs i)

omit [FiniteDimensional ℝ E] in

theorem ordinaryContactChart_of_ordinary (e : ι → OpenPartialHomeomorph E V)
    (hs : ∀ i, ContDiffOn ℝ 2 (fun x => (e i x : F)) (e i).source)
    {b : F × ℝ} {p : V} (hp : Ordinary e b p) :
    Nonempty (OrdinaryContactChart E V b p.val) := by
  obtain ⟨i,hi,ho⟩ := hp
  let c := e i
  have hx : c.symm p ∈ c.source := c.map_target hi
  refine ⟨⟨fun x => (c x : F),c.symm p,congrArg Subtype.val (c.right_inv hi),
    (hs i).contDiffAt (c.open_source.mem_nhds hx),Eventually.of_forall (fun x => (c x).2),?_,ho⟩⟩
  intro W hW
  rw [← map_nhds_subtype_val p]
  change ∀ᶠ y : V in 𝓝 p, (y : F) ∈ (fun x => (c x : F)) '' W
  filter_upwards [c.open_target.mem_nhds hi, (c.continuousAt_symm hi).preimage_mem_nhds hW]
    with y hy hyw
  exact ⟨c.symm y,hyw,congrArg Subtype.val (c.right_inv hy)⟩

def exceptional (e : ι → OpenPartialHomeomorph E V) (Q : Set F) : Set F :=
  {q | ∃ c r, (q,c,r) ∈ family V Q ∧ ∃ p : V, (p : F) ∈ sphere c r ∧ ¬ Ordinary e (c,r) p}

variable [FiniteDimensional ℝ F]

theorem isCompact_exceptional (e : ι → OpenPartialHomeomorph E V)
    (hs : ∀ i, ContDiffOn ℝ 2 (fun x => (e i x : F)) (e i).source)
    (hV : IsCompact V) {Q : Set F} (hQ : IsCompact Q) (hi : Q ⊆ interior (convexHull ℝ V)) :
    IsCompact (exceptional e Q) := by
  let : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let S := (family V Q ×ˢ (univ : Set V)) ∩
    {w | dist (w.2 : F) w.1.2.1 = w.1.2.2} ∩
    {w | ¬ Ordinary e w.1.2 w.2}
  have hclosed : IsClosed {w : (F × F × ℝ) × V | ¬ Ordinary e w.1.2 w.2} :=
    (ordinary_isOpen e hs).isClosed_compl.preimage
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hc : IsCompact S := (((isCompact_family hV hQ hi).prod isCompact_univ).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))).inter_right hclosed
  have him : (fun w : (F × F × ℝ) × V => w.1.1) '' S = exceptional e Q := by
    ext q
    constructor
    · rintro ⟨⟨⟨q,c,r⟩,p⟩,⟨⟨⟨hf,_⟩,ht⟩,ho⟩,rfl⟩
      exact ⟨c,r,hf,p,ht,ho⟩
    · rintro ⟨c,r,hf,p,ht,ho⟩
      exact ⟨((q,c,r),p),⟨⟨⟨hf,mem_univ _⟩,ht⟩,ho⟩,rfl⟩
  rw [← him]
  exact hc.image (continuous_fst.comp continuous_fst)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem exceptional_restrict (e : ι → OpenPartialHomeomorph E V) (Q : Set F) :
    exceptional e Q = Q ∩ exceptional e univ := by
  ext q
  constructor
  · rintro ⟨c,r,hf,hp⟩
    exact ⟨hf.1,c,r,⟨mem_univ _,hf.2⟩,hp⟩
  · rintro ⟨hq,c,r,hf,hp⟩
    exact ⟨c,r,⟨hq,hf.2⟩,hp⟩

theorem isOpen_ordinary_domain (e : ι → OpenPartialHomeomorph E V)
    (hs : ∀ i, ContDiffOn ℝ 2 (fun x => (e i x : F)) (e i).source)
    (hV : IsCompact V) : IsOpen (interior (convexHull ℝ V) \ exceptional e univ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨hq,hgood⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let Q := closedBall q (r/2)
  have hQ : Q ⊆ interior (convexHull ℝ V) :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hclosed := (isCompact_exceptional e hs hV (isCompact_closedBall q (r/2)) hQ).isClosed
  rw [exceptional_restrict] at hclosed
  have hnear := hclosed.isOpen_compl.mem_nhds (x := q) (fun h => hgood h.2)
  filter_upwards [hnear, ball_mem_nhds q (half_pos hr)] with y hy hyq
  have hym : y ∈ Q := ball_subset_closedBall hyq
  exact ⟨hQ hym,fun h => hy ⟨hym,h⟩⟩

end Crossings.OrdinaryLocus
