-- Closed tangent incidence for a regular embedded parametrization.
import Crossings.ChartMass
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace Crossings.TangentIncidence

open Set Filter Topology

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_range_of_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → D →L[ℝ] E} {B : D →L[ℝ] E} {w : ι → E} {v : E}
    (hA : Tendsto A l (𝓝 B)) (hw : Tendsto w l (𝓝 v)) (hinj : Function.Injective B)
    (hrange : ∀ᶠ i in l, w i ∈ LinearMap.range (A i).toLinearMap) :
    v ∈ LinearMap.range B.toLinearMap := by
  let b := Module.finBasis ℝ D
  have span_eq (L : D →L[ℝ] E) :
      Submodule.span ℝ (range (fun j => L (b j))) = LinearMap.range L.toLinearMap := by
    change Submodule.span ℝ (range (L.toLinearMap ∘ b)) = _
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  by_contra hv
  have hcols : LinearIndependent ℝ (fun j => B (b j)) :=
    b.linearIndependent.map' B.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  have hind := hcols.finCons (x := v) (by rwa [span_eq])
  let cols (L : D →L[ℝ] E) (y : E) : Fin (Module.finrank ℝ D + 1) → E :=
    Fin.cons y (fun j => L (b j))
  have hlim : Tendsto (fun i => cols (A i) (w i)) l (𝓝 (cols B v)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa only [cols, Fin.cons_zero] using hw
    · have heval : Continuous (fun L : D →L[ℝ] E => L (b k)) := by fun_prop
      exact (heval.tendsto B).comp hA
  obtain ⟨i, hi, him⟩ := ((hlim.eventually hind.eventually).and hrange).exists
  change LinearIndependent ℝ (Fin.cons (w i) (fun j => A i (b j)) :
    Fin (Module.finrank ℝ D + 1) → E) at hi
  exact (linearIndependent_finCons.mp hi).2 (by rwa [span_eq])

def RegularTangentAtlas (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (V : Set E) (T : E → Submodule ℝ E) : Prop :=
  ∀ x : V, ∃ e : OpenPartialHomeomorph D V, x ∈ e.target ∧
    ContDiffOn ℝ 1 (fun z => (e z : E)) e.source ∧
    Function.Injective (fderiv ℝ (fun z => (e z : E)) (e.symm x)) ∧
    ∀ y ∈ e.target, T (y : E) =
      LinearMap.range (fderiv ℝ (fun z => (e z : E)) (e.symm y)).toLinearMap

theorem RegularTangentAtlas.chart_cover {V : Set E} {T : E → Submodule ℝ E}
    (h : RegularTangentAtlas D V T) :
    ∃ c : V → ChartMass.PatchChart D V, ∀ x : V, x ∈ (c x).parametrization.target := by
  apply ChartMass.embedded_chart_cover
  intro x
  obtain ⟨e, hx, he, hi, _⟩ := h x
  exact ⟨e, hx, he.contDiffAt (e.open_source.mem_nhds (e.map_target hx)), hi⟩

omit [FiniteDimensional ℝ D] in

theorem tangentConeAt_eq_range {V : Set E} (e : OpenPartialHomeomorph D V)
    (g : E → D) (x : V) (hx : x ∈ e.target)
    (he : DifferentiableAt ℝ (fun z => (e z : E)) (e.symm x))
    (hg : DifferentiableAt ℝ g (x : E)) (hinv : ∀ᶠ y : V in 𝓝 x, g (y : E) = e.symm y) :
    tangentConeAt ℝ V (x : E) =
      (LinearMap.range (fderiv ℝ (fun z => (e z : E)) (e.symm x)).toLinearMap : Set E) := by
  let f : D → E := fun z => e z
  let A := fderiv ℝ f (e.symm x)
  let B := fderiv ℝ g (x : E)
  have hfx : f (e.symm x) = x := congrArg Subtype.val (e.right_inv hx)
  have hder : HasFDerivAt f A (g x) := hinv.self_of_nhds.symm ▸ he.hasFDerivAt
  have hlocal : id =ᶠ[𝓝[V] (x : E)] f ∘ g := by
    rw [← map_nhds_subtype_val x]
    change ∀ᶠ y : V in 𝓝 x, (y : E) = f (g y)
    filter_upwards [e.open_target.mem_nhds hx, hinv] with y hy hy'
    rw [hy']
    exact (congrArg Subtype.val (e.right_inv hy)).symm
  have hxid : id (x : E) = (f ∘ g) x := by
    simp only [Function.comp_apply, hinv.self_of_nhds, hfx, id_eq]
  have hid : HasFDerivWithinAt id (A.comp B) V (x : E) :=
    (hder.comp (x : E) hg.hasFDerivAt).hasFDerivWithinAt.congr_of_eventuallyEq hlocal hxid
  apply Subset.antisymm
  · intro v hv
    exact ⟨B v, hid.unique_on (hasFDerivAt_id _).hasFDerivWithinAt hv⟩
  · rintro _ ⟨w, rfl⟩
    have hsource : w ∈ tangentConeAt ℝ e.source (e.symm x) := by
      rw [tangentConeAt_of_mem_nhds (e.open_source.mem_nhds (e.map_target hx))]
      exact mem_univ _
    have hmem := (he.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hsource)
    have hsub : (f '' e.source) ⊆ V := by rintro _ ⟨z, _, rfl⟩; exact (e z).property
    have hmem' := tangentConeAt_mono (𝕜 := ℝ) hsub hmem
    change A w ∈ tangentConeAt ℝ V (f (e.symm x)) at hmem'
    rwa [hfx] at hmem'

omit [FiniteDimensional ℝ D] in

theorem regularTangentAtlas_of_graph_charts {V : Set E}
    (atlas : ∀ x : V, ∃ e : OpenPartialHomeomorph D V, ∃ g : E → D,
      x ∈ e.target ∧ ContDiffOn ℝ 1 (fun z => (e z : E)) e.source ∧
      (∀ y ∈ e.target, DifferentiableAt ℝ g (y : E)) ∧
      ∀ y ∈ e.target, g (y : E) = e.symm y) :
    RegularTangentAtlas D V (fun y => Submodule.span ℝ (tangentConeAt ℝ V y)) := by
  intro x
  obtain ⟨e, g, hx, he, hg, hinv⟩ := atlas x
  let f : D → E := fun z => e z
  have hdiff (y : V) (hy : y ∈ e.target) : DifferentiableAt ℝ f (e.symm y) :=
    (he.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).differentiableAt one_ne_zero
  refine ⟨e, hx, he, ?_, ?_⟩
  · let u := e.symm x
    have hf : f u = x := congrArg Subtype.val (e.right_inv hx)
    have hcomp := ((hf ▸ hg x hx : DifferentiableAt ℝ g (f u)).hasFDerivAt).comp u
      (hdiff x hx).hasFDerivAt
    have hlocal : id =ᶠ[𝓝 u] g ∘ f := by
      filter_upwards [e.open_source.mem_nhds (e.map_target hx)] with z hz
      exact ((hinv (e z) (e.map_source hz)).trans (e.left_inv hz)).symm
    have heq := (hcomp.congr_of_eventuallyEq hlocal).unique (hasFDerivAt_id u)
    intro v w hvw
    have hv := congrArg (fun L : D →L[ℝ] D => L v) heq
    have hw := congrArg (fun L : D →L[ℝ] D => L w) heq
    exact hv.symm.trans ((congrArg (fderiv ℝ g (f u)) hvw).trans hw)
  · intro y hy
    change Submodule.span ℝ (tangentConeAt ℝ V (y : E)) = _
    have hevent : ∀ᶠ p : V in 𝓝 y, g p = e.symm p := by
      filter_upwards [e.open_target.mem_nhds hy] with p hp using hinv p hp
    rw [tangentConeAt_eq_range e g y hy (hdiff y hy) (hg y hy) hevent, Submodule.span_eq]

theorem tangentConeAt_eq_range_of_injective [FiniteDimensional ℝ E] {V : Set E}
    (e : OpenPartialHomeomorph D V) (x : V) (hx : x ∈ e.target)
    (he : ContDiffAt ℝ 1 (fun z => (e z : E)) (e.symm x))
    (hi : Function.Injective (fderiv ℝ (fun z => (e z : E)) (e.symm x))) :
    tangentConeAt ℝ V (x : E) =
      (LinearMap.range (fderiv ℝ (fun z => (e z : E)) (e.symm x)).toLinearMap : Set E) := by
  let f : D → E := fun z => e z
  let a := e.symm x
  let A := fderiv ℝ f a
  obtain ⟨p, hp⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let P := p.toContinuousLinearMap
  let F : D → D := P ∘ f
  let I := ContinuousLinearEquiv.refl ℝ D
  have hPA : P.comp A = (I : D →L[ℝ] D) := by
    ext w
    exact DFunLike.congr_fun hp w
  have hder : HasStrictFDerivAt F (I : D →L[ℝ] D) a := by
    rw [← hPA]
    exact P.hasStrictFDerivAt.comp a (he.hasStrictFDerivAt one_ne_zero)
  let G := hder.localInverse F I a
  have hf : f a = x := congrArg Subtype.val (e.right_inv hx)
  have hF : F a = P x := congrArg P hf
  have hG : DifferentiableAt ℝ G (P x) := hF ▸ hder.to_localInverse.differentiableAt
  apply tangentConeAt_eq_range e (G ∘ P) x hx (he.differentiableAt one_ne_zero)
    (hG.comp (x : E) P.differentiableAt)
  have hne := (e.symm.continuousAt hx).tendsto.eventually hder.eventually_left_inverse
  filter_upwards [hne, e.open_target.mem_nhds hx] with y hy hy'
  have hfy : F (e.symm y) = P y := congrArg P (congrArg Subtype.val (e.right_inv hy'))
  change G (F (e.symm y)) = e.symm y at hy
  rwa [hfy] at hy

theorem regularAtlas_of_injective_parametrizations [FiniteDimensional ℝ E] {V : Set E}
    (atlas : ∀ x : V, ∃ e : OpenPartialHomeomorph D V, x ∈ e.target ∧
      ContDiffAt ℝ 1 (fun z => (e z : E)) (e.symm x) ∧
      Function.Injective (fderiv ℝ (fun z => (e z : E)) (e.symm x))) :
    RegularTangentAtlas D V (fun y => Submodule.span ℝ (tangentConeAt ℝ V y)) := by
  intro x
  obtain ⟨e, hx, he, hi⟩ := atlas x
  let f : D → E := fun z => e z
  have he' : ContDiffAt ℝ 1 f (e.symm x) := he
  have hnear : ∀ᶠ z in 𝓝 (e.symm x), ContDiffAt ℝ 1 f z ∧ Function.Injective (fderiv ℝ f z) :=
    (he'.eventually (by norm_num)).and ((he'.continuousAt_fderiv one_ne_zero).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds hi))
  obtain ⟨r, hr, hfit⟩ := Metric.mem_nhds_iff.mp hnear
  let u := e.restrOpen (Metric.ball (e.symm x) r) Metric.isOpen_ball
  refine ⟨u, ⟨hx, Metric.mem_ball_self hr⟩, fun z hz => (hfit hz.2).1.contDiffWithinAt, hi, ?_⟩
  intro y hy
  change Submodule.span ℝ (tangentConeAt ℝ V (y : E)) = _
  have hgood := hfit (u.map_target hy).2
  rw [tangentConeAt_eq_range_of_injective u y hy hgood.1 hgood.2, Submodule.span_eq]

theorem isClosed_tangent_incidence {V : Set E} (hV : IsClosed V) (T : E → Submodule ℝ E)
    (h : RegularTangentAtlas D V T) :
    IsClosed {p : E × E | p.1 ∈ V ∧ p.2 ∈ T p.1} ∧
      ∀ x ∈ V, Module.finrank ℝ (T x) = Module.finrank ℝ D := by
  constructor
  · apply isSeqClosed_iff_isClosed.mp
    intro u p hu hp
    have hfst := (continuous_fst.tendsto p).comp hp
    have hsnd := (continuous_snd.tendsto p).comp hp
    have hbase : p.1 ∈ V := hV.mem_of_tendsto hfst (Eventually.of_forall (fun n => (hu n).1))
    refine ⟨hbase, ?_⟩
    let a (n : ℕ) : V := ⟨(u n).1, (hu n).1⟩
    let x : V := ⟨p.1, hbase⟩
    have ha : Tendsto a atTop (𝓝 x) := tendsto_subtype_rng.mpr hfst
    obtain ⟨e, hx, he, hi, hT⟩ := h x
    let D' := fderiv ℝ (fun z => (e z : E))
    have hcoord := (e.symm.continuousAt hx).tendsto.comp ha
    have hder : Tendsto (fun n => D' (e.symm (a n))) atTop (𝓝 (D' (e.symm x))) :=
      ((he.continuousOn_fderiv_of_isOpen e.open_source le_rfl).continuousAt
        (e.open_source.mem_nhds (e.map_target hx))).tendsto.comp hcoord
    change p.2 ∈ T (x : E)
    rw [hT x hx]
    apply mem_range_of_limit hder hsnd hi
    filter_upwards [ha.eventually (e.open_target.mem_nhds hx)] with n hn
    have hmem : (u n).2 ∈ T (a n : E) := (hu n).2
    rwa [hT (a n) hn] at hmem
  · intro x hx
    obtain ⟨e, he, _, hi, hT⟩ := h ⟨x,hx⟩
    rw [show T x = _ from hT ⟨x,hx⟩ he]
    exact LinearMap.finrank_range_of_inj hi

theorem embedded_tangent_incidence [FiniteDimensional ℝ E] {V : Set E} (hV : IsClosed V)
    (atlas : ∀ x : V, ∃ e : OpenPartialHomeomorph D V, x ∈ e.target ∧
      ContDiffAt ℝ 1 (fun z => (e z : E)) (e.symm x) ∧
      Function.Injective (fderiv ℝ (fun z => (e z : E)) (e.symm x))) :
    let T := fun x => Submodule.span ℝ (tangentConeAt ℝ V x)
    IsClosed {p : E × E | p.1 ∈ V ∧ p.2 ∈ T p.1} ∧
      ∀ x ∈ V, Module.finrank ℝ (T x) = Module.finrank ℝ D :=
  isClosed_tangent_incidence hV _ (regularAtlas_of_injective_parametrizations atlas)

end Crossings.TangentIncidence
