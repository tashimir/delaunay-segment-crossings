-- Analytic continuation across overlapping charts and intrinsic hyperplane nullity on connected embedded manifolds with full affine span.
import Crossings.AnalyticHyperplanes
import Crossings.SliceGeneralPosition
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

namespace Crossings.AnalyticHyperplaneManifold

open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def Charts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → ℝ) : Prop :=
  ∀ x : X, ∃ (e : OpenPartialHomeomorph E X) (B : Set E) (L : ℝ≥0),
    IsOpen B ∧ Convex ℝ B ∧ B ⊆ e.source ∧ x ∈ e '' B ∧
    LipschitzOnWith L e B ∧ AnalyticOnNhd ℝ (f ∘ e) B

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E] in
theorem no_zero_neighborhood [PreconnectedSpace X] {f : X → ℝ} (atlas : Charts E f)
    (witness : ∃ p, f p≠0) : interior {p | f p=0}=∅ := by
  let Z := {p | f p=0}
  let W := interior Z
  have closed : IsClosed W := by
    apply closure_subset_iff_isClosed.mp
    intro p hp
    obtain ⟨e,B,L,op,cv,src,contains,_,regular⟩ := atlas p
    have img := e.isOpen_image_of_subset_source op src
    obtain ⟨q,⟨x,hx,rfl⟩,hw⟩ := mem_closure_iff.mp hp (e '' B) img contains
    have near := (e.continuousOn.continuousAt (e.open_source.mem_nhds (src hx))).preimage_mem_nhds
      (isOpen_interior.mem_nhds hw)
    have same : (f ∘ e)=ᶠ[𝓝 x] 0 := by
      filter_upwards [near] with y hy
      exact (show e y ∈ Z from interior_subset hy)
    have identical := regular.eqOn_zero_of_preconnected_of_eventuallyEq_zero cv.isPreconnected hx same
    apply img.subset_interior_iff.mpr _ contains
    rintro _ ⟨z,hz,rfl⟩
    exact identical hz
  obtain ⟨p,hp⟩ := witness
  apply (isClopen_iff.mp (show IsClopen W from ⟨closed,isOpen_interior⟩)).resolve_right
  intro all
  have mem : p∈W := all ▸ mem_univ _
  exact hp (show p ∈ Z from interior_subset mem)

theorem intrinsic_zeros [PreconnectedSpace X] [SecondCountableTopology X] {f : X → ℝ}
    (atlas : Charts E f) (witness : ∃ p, f p≠0) :
    (μH[(Module.finrank ℝ E:ℝ)] : Measure X) {p | f p=0}=0 := by
  classical
  let Z := {p | f p=0}
  have empty := no_zero_neighborhood atlas witness
  have around (p:X) : ∃ S∈𝓝[Z] p, μH[(Module.finrank ℝ E:ℝ)] S=0 := by
    obtain ⟨e,B,L,op,cv,src,contains,lip,regular⟩ := atlas p
    have img := e.isOpen_image_of_subset_source op src
    have nonzero : ∃ z∈B, (f ∘ e) z≠0 := by
      by_contra! zero
      have sub : e '' B ⊆ Z := by rintro _ ⟨x,hx,rfl⟩; exact zero x hx
      have contradiction := img.subset_interior_iff.mpr sub contains
      rw [show interior Z=∅ from empty] at contradiction
      exact contradiction
    obtain ⟨q,hq,nz⟩ := nonzero
    let S := {z∈B | (f ∘ e) z=0}
    have hn := AnalyticHyperplanes.convex_zeros op cv regular hq nz
    have imageNull : μH[(Module.finrank ℝ E:ℝ)] (e '' S)=0 := by
      apply le_antisymm ((lip.mono (show S ⊆ B from fun z h => h.1)).hausdorffMeasure_image_le
        (Nat.cast_nonneg (Module.finrank ℝ E)) |>.trans _) bot_le
      change _ * μH[(Module.finrank ℝ E:ℝ)] {z∈B | (f ∘ e) z=0} ≤ 0
      rw [hn,mul_zero]
    refine ⟨Z ∩ e '' B,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (img.mem_nhds contains)),
      measure_mono_null ?_ imageNull⟩
    rintro _ ⟨hz,⟨z,hz',rfl⟩⟩
    exact ⟨z,⟨hz',hz⟩,rfl⟩
  choose U hU zero using around
  obtain ⟨A,_,hc,cover⟩ := countable_cover_nhdsWithin (s:=Z) (fun p _ => hU p)
  exact measure_mono_null cover ((measure_biUnion_null_iff hc).mpr fun p _ => zero p)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

def AnalyticCharts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Set Y) : Prop :=
  ∀ x : V, ∃ e : OpenPartialHomeomorph E V, x∈e.target ∧
    ContDiffAt ℝ ω (fun z => (e z:Y)) (e.symm x)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ E] in
theorem from_ambient {V : Set Y} (atlas : AnalyticCharts E V) (g : Y → ℝ)
    (reg : ∀ y, AnalyticAt ℝ g y) : Charts E (fun p : V => g p.val) := by
  intro p
  obtain ⟨e,ht,analytic⟩ := atlas p
  let z := e.symm p
  let h (q : E) := (e q:Y)
  have der := (analytic.of_le (m:=1) (by norm_cast)).hasStrictFDerivAt one_ne_zero
  obtain ⟨K,T,nt,lip⟩ := der.exists_lipschitzOnWith
  have loc : ∀ᶠ q in 𝓝 z, AnalyticAt ℝ h q := analytic.analyticAt.eventually_analyticAt
  obtain ⟨r,hr,fit⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds (e.map_target ht)) (inter_mem nt loc))
  refine ⟨e,ball z r,K,isOpen_ball,convex_ball _ _,fun x hx => (fit hx).1,
    ⟨z,mem_ball_self hr,e.right_inv ht⟩,?_,?_⟩
  · intro x hx y hy
    exact lip ((fit hx).2.1) ((fit hy).2.1)
  · intro x hx
    exact (reg _).comp ((fit hx).2.2)

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem witness_of_span {V : Set Y} (full : affineSpan ℝ V=⊤) {v : Y} (hv : v≠0) (c : ℝ) :
    ∃ p : V, ⟪v,(p:Y)⟫_ℝ ≠ c := by
  by_contra! all
  let L := (innerSL ℝ v).toLinearMap.toAffineMap
  let P := ({c} : AffineSubspace ℝ ℝ).comap L
  have span : affineSpan ℝ V ≤ P := affineSpan_le_of_subset_coe (fun x hx => all ⟨x,hx⟩)
  rw [full] at span
  have eq (y : Y) : ⟪v,y⟫_ℝ=c := span (show y ∈ (⊤:AffineSubspace ℝ Y) from trivial)
  have h := (eq v).trans (eq 0).symm
  exact hv (by simpa using h)

theorem hyperplanes {V : Set Y} [PreconnectedSpace V] (atlas : AnalyticCharts E V)
    (full : affineSpan ℝ V=⊤) (μ : Measure V) (ac : μ ≪ μH[(Module.finrank ℝ E:ℝ)]) :
    SliceGeneralPosition.HyperplaneNull (μ.map ((↑): V → Y)) := by
  intro v hv c
  have jet : ∀ p:Y, AnalyticAt ℝ (fun y => ⟪v,y⟫_ℝ-c) p := fun p =>
    ((innerSL ℝ v).analyticAt p).sub analyticAt_const
  have chart := from_ambient atlas _ jet
  obtain ⟨p,hp⟩ := witness_of_span full hv c
  have null := intrinsic_zeros chart ⟨p,sub_ne_zero.mpr hp⟩
  rw [Measure.map_apply measurable_subtype_coe (isClosed_eq (by fun_prop) continuous_const).measurableSet]
  apply ac
  change μH[(Module.finrank ℝ E:ℝ)] {p : V | ⟪v,(p:Y)⟫_ℝ = c}=0
  simpa only [sub_eq_zero] using null

end Crossings.AnalyticHyperplaneManifold
