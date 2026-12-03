-- Joint continuity of the equations and their configuration derivatives in the topology of smooth embeddings.
import Crossings.GlobalIncidenceFields

noncomputable section
namespace Crossings.GlobalIncidenceFieldsContinuity

open Filter Set Function SmoothEmbeddingSpace Secant ExtraContacts GlobalIncidenceFields
open scoped ContDiff Topology InnerProductSpace

variable {M Z F G : Type*} [TopologicalSpace M] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Joint (f : M → Z → F) (m : M) (z : Z) : Prop where
  value : ContinuousAt (fun w : M × Z => f w.1 w.2) (m,z)
  diff : ∀ᶠ w : M × Z in 𝓝 (m,z), DifferentiableAt ℝ (f w.1) w.2
  derivative : ContinuousAt (fun w : M × Z => fderiv ℝ (f w.1) w.2) (m,z)

theorem fixed (g : Z → F) (hg : ContDiff ℝ ∞ g) (m : M) (z : Z) :
    Joint (fun _ : M => g) m z where
  value := (hg.continuous.comp continuous_snd).continuousAt
  diff := Eventually.of_forall (fun _ => hg.differentiable (by simp) _)
  derivative := ((hg.continuous_fderiv (by simp)).comp continuous_snd).continuousAt

theorem Joint.comp {f : M → Z → F} {g : M → F → G} {m : M} {x : Z}
    (hg : Joint g m (f m x)) (hf : Joint f m x) :
    Joint (fun p z => g p (f p z)) m x := by
  let t (w : M × Z) := (w.1,f w.1 w.2)
  have near : ContinuousAt t (m,x) := continuousAt_fst.prodMk hf.value
  have good := near.tendsto.eventually hg.diff
  refine ⟨hg.value.comp_of_eq near rfl,?_,?_⟩
  · filter_upwards [hf.diff,good] with w h1 h2
    change DifferentiableAt ℝ (g w.1) (f w.1 w.2) at h2
    exact h2.comp w.2 h1
  · apply ((hg.derivative.comp_of_eq near rfl).clm_comp hf.derivative).congr_of_eventuallyEq
    filter_upwards [hf.diff,good] with w h1 h2
    change DifferentiableAt ℝ (g w.1) (f w.1 w.2) at h2
    exact fderiv_comp w.2 h2 h1

theorem Joint.prod [FiniteDimensional ℝ Z] {f : M → Z → F} {g : M → Z → G} {m : M} {x : Z}
    (hf : Joint f m x) (hg : Joint g m x) :
    Joint (fun p z => (f p z,g p z)) m x := by
  refine ⟨hf.value.prodMk hg.value,?_,?_⟩
  · filter_upwards [hf.diff,hg.diff] with w h1 h2
    exact h1.prodMk h2
  · have c : ContinuousAt (fun w : M × Z => (fderiv ℝ (f w.1) w.2).prod
          (fderiv ℝ (g w.1) w.2)) (m,x) := by
      apply continuousAt_clm_apply.mpr
      intro v
      exact (hf.derivative.clm_apply continuousAt_const).prodMk (hg.derivative.clm_apply continuousAt_const)
    apply c.congr_of_eventuallyEq
    filter_upwards [hf.diff,hg.diff] with w h1 h2
    exact (h1.hasFDerivAt.prodMk h2.hasFDerivAt).fderiv

theorem joint_pi [FiniteDimensional ℝ Z] {J : Type*} [Fintype J] {f : J → M → Z → F}
    {m : M} {x : Z} (hf : ∀ j, Joint (f j) m x) :
    Joint (fun p z j => f j p z) m x := by
  have gd := Filter.eventually_all.mpr (fun j => (hf j).diff)
  refine ⟨continuousAt_pi.mpr (fun j => (hf j).value),?_,?_⟩
  · filter_upwards [gd] with w h
    exact (hasFDerivAt_pi.mpr (fun j => (h j).hasFDerivAt)).differentiableAt
  · have c : ContinuousAt (fun w : M × Z =>
        ContinuousLinearMap.pi (fun j => fderiv ℝ (f j w.1) w.2)) (m,x) := by
      apply continuousAt_clm_apply.mpr
      intro v
      apply continuousAt_pi.mpr
      exact fun j => (hf j).derivative.clm_apply continuousAt_const
    apply c.congr_of_eventuallyEq
    filter_upwards [gd] with w h
    exact (hasFDerivAt_pi.mpr (fun j => (h j).hasFDerivAt)).fderiv

variable {δ d : ℕ} {X I : Type*} [TopologicalSpace X]
  {C : I → OpenPartialHomeomorph (Site δ) X}

theorem chart_jet (b : M → Map C (Site d)) (cb : Continuous b) (i : I) (n : ℕ)
    (m : M) (x : Site δ) (hx : x∈(C i).source) :
    Joint (fun p => iteratedFDeriv ℝ n (coord (b p) i)) m x := by
  let S : Set (M × Site δ) := Prod.snd ⁻¹' (C i).source
  have near : S ∈ 𝓝 (m,x) := ((C i).open_source.preimage continuous_snd).mem_nhds hx
  have c (r : ℕ) : ContinuousAt (fun w : M × Site δ =>
      iteratedFDeriv ℝ r (coord (b w.1) i) w.2) (m,x) := by
    apply ContinuousWithinAt.continuousAt (s:=S) _ near
    apply ContinuousOn.continuousWithinAt _ (show (m,x)∈S from hx)
    apply continuousOn_iff_continuous_domRestrict.mpr
    let t (w : S) : Map C (Site d) × (C i).source := (b w.val.1,⟨w.val.2,w.property⟩)
    have tc : Continuous t := (cb.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (eval_jet (C:=C) (E:=Site d) i r).comp tc
  refine ⟨c n,?_,?_⟩
  · filter_upwards [near] with w hw
    have hh : ContDiffAt ℝ (n+1 : ℕ) (coord (b w.1) i) w.2 :=
      (((b w.1).smooth i).contDiffAt ((C i).open_source.mem_nhds hw)).of_le (by simp)
    exact hh.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  · exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Site δ) (Site d)).continuous.continuousAt.comp
      (c (n+1)))

theorem chart_value (b : M → Map C (Site d)) (cb : Continuous b) (i : I)
    (m : M) (x : Site δ) (hx : x∈(C i).source) : Joint (fun p => coord (b p) i) m x := by
  let T := fun A : (Site δ [×0]→L[ℝ] Site d) => A (fun _ => 0)
  have sm : ContDiff ℝ ∞ T := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Site δ) (Site d) (fun _ : Fin 0 => (0:Site δ))).contDiff
  simpa only [T,iteratedFDeriv_zero_apply] using
    (fixed T sm m _).comp (chart_jet b cb i 0 m x hx)

theorem chart_first (b : M → Map C (Site d)) (cb : Continuous b) (i : I)
    (m : M) (x v : Site δ) (hx : x∈(C i).source) :
    Joint (fun p y => fderiv ℝ (coord (b p) i) y v) m x := by
  let T := fun A : (Site δ [×1]→L[ℝ] Site d) => A (fun _ => v)
  have sm : ContDiff ℝ ∞ T := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Site δ) (Site d) (fun _ : Fin 1 => v)).contDiff
  simpa only [T,iteratedFDeriv_one_apply] using
    (fixed T sm m _).comp (chart_jet b cb i 1 m x hx)

theorem sphere_joint [FiniteDimensional ℝ Z] (b : M → Map C (Site d)) (cb : Continuous b)
    (i : I) (u : Z → Site δ) (c : Z → Site d) (r : Z → ℝ)
    (su : ContDiff ℝ ∞ u) (sc : ContDiff ℝ ∞ c) (sr : ContDiff ℝ ∞ r)
    (m : M) (z : Z) (hz : u z∈(C i).source) :
    Joint (fun p y => sphereJet (coord (b p) i) (u y) (c y) (r y)) m z := by
  have pos := (chart_value b cb i m (u z) hz).comp (fixed u su m z)
  have diff := (fixed (fun a : Site d × Site d => a.1-a.2)
    (by fun_prop) m _).comp (pos.prod (fixed c sc m z))
  have value := (fixed (fun a : Site d × ℝ => ‖a.1‖^2-a.2^2)
    ((contDiff_fst.norm_sq ℝ).sub (contDiff_snd.pow 2)) m _).comp (diff.prod (fixed r sr m z))
  apply value.prod (joint_pi _)
  intro j
  have grad := (chart_first b cb i m (u z) (EuclideanSpace.single j 1) hz).comp (fixed u su m z)
  exact (fixed (fun a : Site d × Site d => 2*⟪a.1,a.2⟫_ℝ) (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd)) m _).comp (diff.prod grad)

theorem two_joint {r : ℕ} (b₀ : M → Map C (Site d)) (cb : Continuous b₀)
    (a : Fin (r+1) → I) (b : Fin 2 → I) (m : M) (z : Two δ r d)
    (ha : ∀ j, z.1.1 j∈(C (a j)).source) (hb : ∀ j, z.2.1 j∈(C (b j)).source) :
    Joint (fun p => twoTests (fun j => coord (b₀ p) (a j)) (fun j => coord (b₀ p) (b j))) m z := by
  apply Joint.prod (joint_pi _) (joint_pi _)
  · intro j
    exact sphere_joint b₀ cb _ (fun y : Two δ r d => y.1.1 j) (fun y => y.2.2.1)
      (fun y => y.2.2.2) (by fun_prop) (by fun_prop) (by fun_prop) m z (ha j)
  · intro j
    exact sphere_joint b₀ cb _ (fun y : Two δ r d => y.2.1 j) (fun y => y.2.2.1)
      (fun y => y.2.2.2) (by fun_prop) (by fun_prop) (by fun_prop) m z (hb j)

theorem parameter (g : M → F) (cg : Continuous g) (m : M) (z : Z) :
    Joint (fun p _ => g p) m z where
  value := cg.continuousAt.comp_of_eq continuousAt_fst rfl
  diff := Eventually.of_forall (fun _ => differentiableAt_const _)
  derivative := by simp only [fderiv_const_apply]; exact continuousAt_const

theorem sphere_variation_cont (b : M → Embeddings C (Site d)) (cb : Continuous b)
    (c : M → Site d) (cc : Continuous c) (u : M → Site δ) (cu : Continuous u)
    (i : I) (Y : Map C (Site d)) (p : M) (hz : u p∈(C i).source) :
    ContinuousAt (fun w => sphereVariation (b w) i (u w) (c w) Y) p := by
  let Φ := fun w => coord (b w).val i
  let G := fun w z => 2*⟪Φ w z-c w,coord Y i z⟫_ℝ
  have pos := chart_value (fun w => (b w).val) (continuous_subtype_val.comp cb) i p (u p) hz
  have dY := chart_value (fun _ : M => Y) continuous_const i p (u p) hz
  have rad := (fixed (fun s : Site d × Site d => s.1-s.2) (by fun_prop) p _).comp
    (pos.prod (parameter c cc p (u p)))
  have jg : Joint G p (u p) :=
    (fixed (fun s : Site d × Site d => 2*⟪s.1,s.2⟫_ℝ)
      (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd)) p _).comp (rad.prod dY)
  have near : ContinuousAt (fun w => (w,u w)) p := continuousAt_id.prodMk cu.continuousAt
  apply (jg.value.comp_of_eq near rfl).prodMk
  apply continuousAt_pi.mpr
  intro j
  exact (jg.derivative.comp_of_eq near rfl).clm_apply continuousAt_const

theorem two_variation_cont {r : ℕ} (a : Fin (r+1) → I) (b : Fin 2 → I)
    (Y : Map C (Site d)) (m : Embeddings C (Site d)) (z : Two δ r d)
    (ha : ∀ j, z.1.1 j∈(C (a j)).source) (hb : ∀ j, z.2.1 j∈(C (b j)).source) :
    ContinuousAt (fun w : Embeddings C (Site d) × Two δ r d => twoVariation w.1 a b w.2 Y) (m,z) := by
  apply ContinuousAt.prodMk (continuousAt_pi.mpr _) (continuousAt_pi.mpr _)
  · intro j
    exact sphere_variation_cont (M:=Embeddings C (Site d) × Two δ r d) (C:=C) Prod.fst continuous_fst (fun w => w.2.2.2.1) (by fun_prop)
      (fun w => w.2.1.1 j) (by fun_prop) _ Y (m,z) (ha j)
  · intro j
    exact sphere_variation_cont (M:=Embeddings C (Site d) × Two δ r d) (C:=C) Prod.fst continuous_fst (fun w => w.2.2.2.1) (by fun_prop)
      (fun w => w.2.2.1 j) (by fun_prop) _ Y (m,z) (hb j)

end Crossings.GlobalIncidenceFieldsContinuity
