-- The differential tests for contacts lying on both a sphere and a hyperplane.
import Crossings.GlobalIncidenceFieldsContinuity
import Crossings.CoplanarContactPhysical

noncomputable section
namespace Crossings.GlobalIncidenceFieldsPlane

open Set Function Filter Secant ExtraContacts SmoothEmbeddingSpace
open GlobalIncidenceFields GlobalIncidenceFieldsContinuity SubcriticalSecantsConstraints
open scoped Topology ContDiff InnerProductSpace

variable {M Z X I : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {δ d r : ℕ} {C : I → OpenPartialHomeomorph (Site δ) X}

theorem plane_joint (b : M → Map C (Site d)) (cb : Continuous b)
    (i : I) (u : Z → Site δ) (ν : Z → Site d) (l : Z → ℝ)
    (su : ContDiff ℝ ∞ u) (sn : ContDiff ℝ ∞ ν) (sl : ContDiff ℝ ∞ l)
    (m : M) (z : Z) (hz : u z∈(C i).source) :
    Joint (fun p y => planeJet (coord (b p) i) (u y) (ν y) (l y)) m z := by
  have pos := (chart_value b cb i m (u z) hz).comp (fixed u su m z)
  have n := fixed ν sn m z
  have dot := (fixed (fun a : Site d × Site d => ⟪a.1,a.2⟫_ℝ)
    (contDiff_fst.inner ℝ contDiff_snd) m _).comp (n.prod pos)
  have val := (fixed (fun a : ℝ × ℝ => a.1-a.2) (by fun_prop) m _).comp (dot.prod (fixed l sl m z))
  apply val.prod (joint_pi _)
  intro j
  have grad := (chart_first b cb i m (u z) (EuclideanSpace.single j 1) hz).comp (fixed u su m z)
  exact (fixed (fun a : Site d × Site d => ⟪a.1,a.2⟫_ℝ)
    (contDiff_fst.inner ℝ contDiff_snd) m _).comp (n.prod grad)

theorem plane_variation_cont (ν : M → Site d) (cν : Continuous ν) (u : M → Site δ)
    (cu : Continuous u) (i : I) (Y : Map C (Site d)) (p : M) (hz : u p∈(C i).source) :
    ContinuousAt (fun w => planeVariation i (u w) (ν w) Y) p := by
  let G := fun w z => ⟪ν w,coord Y i z⟫_ℝ
  have dY := chart_value (fun _ : M => Y) continuous_const i p (u p) hz
  have jg : Joint G p (u p) :=
    (fixed (fun s : Site d × Site d => ⟪s.1,s.2⟫_ℝ)
      (contDiff_fst.inner ℝ contDiff_snd) p _).comp ((parameter ν cν p (u p)).prod dY)
  have near : ContinuousAt (fun w => (w,u w)) p := continuousAt_id.prodMk cu.continuousAt
  apply (jg.value.comp_of_eq near rfl).prodMk
  apply continuousAt_pi.mpr
  intro j
  exact (jg.derivative.comp_of_eq near rfl).clm_apply continuousAt_const

def superVariation (m : Embeddings C (Site d)) (a : Fin (r+1) → I) (G : SpherePlaneChart d)
    (z : Config δ r d) (Y : Map C (Site d)) : Constraints δ r := fun j =>
  (sphereVariation m (a j) (z.1.1 j) (G.center z.2) Y,planeVariation (a j) (z.1.1 j) (G.normal z.2) Y)

theorem super_joint (f : M → Map C (Site d)) (cf : Continuous f) (a : Fin (r+1) → I)
    (G : SpherePlaneChart d) (sc : ContDiff ℝ ∞ G.center) (sr : ContDiff ℝ ∞ G.radius)
    (sν : ContDiff ℝ ∞ G.normal) (sh : ContDiff ℝ ∞ G.offset)
    (m : M) (z : Config δ r d) (src : ∀ j, z.1.1 j∈(C (a j)).source) :
    Joint (fun p => equations (fun j => coord (f p) (a j)) G) m z := by
  apply joint_pi
  intro j
  exact (sphere_joint f cf _ (fun y : Config δ r d => y.1.1 j) (G.center ∘ Prod.snd) (G.radius ∘ Prod.snd)
    (by fun_prop) (sc.comp contDiff_snd) (sr.comp contDiff_snd) m z (src j)).prod
    (plane_joint f cf _ (fun y : Config δ r d => y.1.1 j) (G.normal ∘ Prod.snd) (G.offset ∘ Prod.snd)
    (by fun_prop) (sν.comp contDiff_snd) (sh.comp contDiff_snd) m z (src j))

theorem super_variation_cont (a : Fin (r+1) → I) (G : SpherePlaneChart d)
    (cc : Continuous G.center) (cn : Continuous G.normal) (Y : Map C (Site d))
    (m : Embeddings C (Site d)) (z : Config δ r d) (src : ∀ j, z.1.1 j∈(C (a j)).source) :
    ContinuousAt (fun w : Embeddings C (Site d) × Config δ r d => superVariation w.1 a G w.2 Y) (m,z) := by
  apply continuousAt_pi.mpr
  intro j
  let P := Embeddings C (Site d) × Config δ r d
  exact (sphere_variation_cont (M:=P) (C:=C) Prod.fst continuous_fst
    (fun w => G.center w.2.2) (cc.comp (by fun_prop)) (fun w => w.2.1.1 j)
    (by fun_prop) _ Y (m,z) (src j)).prodMk (plane_variation_cont (M:=P)
    (fun w => G.normal w.2.2) (cn.comp (by fun_prop)) (fun w => w.2.1.1 j)
    (by fun_prop) _ Y (m,z) (src j))

theorem super_surjective (m : Embeddings C (Site d)) (a : Fin (r+1) → I) (G : SpherePlaneChart d)
    (z : Config δ r d) (src : ∀ j, z.1.1 j∈(C (a j)).source)
    (sep : Injective (fun j => coord m.val (a j) (z.1.1 j))) (normal : G.normal z.2≠0)
    (dim : δ<d) (high : d<(r+1)*(δ+1)) (zero : equations (fun j => coord m.val (a j)) G z=0) :
    Surjective (superVariation m a G z) := by
  have hr : r≠0 := by
    rintro rfl
    simp at high
    omega
  let _ : Nontrivial (Fin (r+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply sphere_plane_surjective m a z.1.1 src sep _ _ normal (G.radius z.2) (G.offset z.2)
  · intro j
    exact sub_eq_zero.mp (congrArg (fun q : Constraints δ r => (q j).1.1) zero)
  · intro j
    exact sub_eq_zero.mp (congrArg (fun q : Constraints δ r => (q j).2.1) zero)

theorem super_normal_ne (j : Fin d) (t : Site (2*d)) : (SubcriticalSecantsCharts.chart j).normal t≠0 := by
  intro hz
  have h := congrArg (fun y : Site d => y j) hz
  change (if j=j then (1:ℝ) else _) = 0 at h
  simp at h

def coplanarVariation (m : Embeddings C (Site d)) (a : Fin (r+1) → I) (b : I) (ν : Site d → Site d)
    (z : Coplanar δ r d) (Y : Map C (Site d)) : CoplanarTests δ r :=
  ((fun j => (sphereVariation m (a j) (z.1.1 j) z.2.2.1.1 Y,
     planeVariation (a j) (z.1.1 j) (ν z.2.2.2) Y)),
    sphereVariation m b z.2.1 z.2.2.1.1 Y,⟪ν z.2.2.2,coord Y b z.2.1⟫_ℝ)

theorem coplanar_joint (f : M → Map C (Site d)) (cf : Continuous f) (a : Fin (r+1) → I)
    (b : I) (ν : Site d → Site d) (l : Site d → ℝ)
    (sn : ContDiff ℝ ∞ ν) (sl : ContDiff ℝ ∞ l)
    (m : M) (z : Coplanar δ r d) (src : ∀ j, z.1.1 j∈(C (a j)).source) (extra : z.2.1∈(C b).source) :
    Joint (fun p => planeTests (fun j => coord (f p) (a j)) (coord (f p) b) ν l) m z := by
  let n := fun y : Coplanar δ r d => ν y.2.2.2
  let h := fun y : Coplanar δ r d => l y.2.2.2
  have hn : ContDiff ℝ ∞ n := sn.comp (by fun_prop)
  have hh : ContDiff ℝ ∞ h := sl.comp (by fun_prop)
  have H (i : I) (u : Coplanar δ r d → Site δ) (su : ContDiff ℝ ∞ u) (hs : u z∈(C i).source) :=
    (sphere_joint f cf i u (fun y => y.2.2.1.1) (fun y => y.2.2.1.2)
       su (by fun_prop) (by fun_prop) m z hs).prod (plane_joint f cf i u n h su hn hh m z hs)
  have E := H b (fun y => y.2.1) (by fun_prop) extra
  let pr := fun w : Jet δ × Jet δ => (w.1,w.2.1)
  exact (joint_pi (fun j => H (a j) (fun y => y.1.1 j) (by fun_prop) (src j))).prod
    ((fixed pr (by dsimp [pr]; fun_prop) m _).comp E)

theorem coplanar_variation_cont (a : Fin (r+1) → I) (b : I) (ν : Site d → Site d)
    (sn : Continuous ν) (Y : Map C (Site d)) (m : Embeddings C (Site d)) (z : Coplanar δ r d)
    (src : ∀ j, z.1.1 j∈(C (a j)).source) (extra : z.2.1∈(C b).source) :
    ContinuousAt (fun w : Embeddings C (Site d) × Coplanar δ r d =>
      coplanarVariation w.1 a b ν w.2 Y) (m,z) := by
  let P := Embeddings C (Site d) × Coplanar δ r d
  have H (i : I) (u : P → Site δ) (cu : Continuous u) (hs : u (m,z)∈(C i).source) :=
    (sphere_variation_cont (M:=P) (C:=C) Prod.fst continuous_fst
      (fun w => w.2.2.2.1.1) (by fun_prop) u cu i Y (m,z) hs).prodMk
       (plane_variation_cont (M:=P) (fun w => ν w.2.2.2.2) (sn.comp (by fun_prop))
         u cu i Y (m,z) hs)
  have E := H b (fun y => y.2.2.1) (by fun_prop) extra
  exact (continuousAt_pi.mpr (fun j => H (a j) (fun y => y.2.1.1 j) (by fun_prop) (src j))).prodMk
    ((continuousAt_fst.comp E).prodMk (continuousAt_fst.comp (continuousAt_snd.comp E)))

theorem coplanar_surjective (m : Embeddings C (Site d)) (a : Fin (r+1) → I) (b : I)
    (ν : Site d → Site d) (l : Site d → ℝ) (z : Coplanar δ r d)
    (src : ∀ j, z.1.1 j∈(C (a j)).source) (extra : z.2.1∈(C b).source) (normal : ν z.2.2.2≠0)
    (sep : Injective (Sum.elim (fun j => coord m.val (a j) (z.1.1 j))
      (fun _ : Unit => coord m.val b z.2.1)))
    (zero : planeTests (fun j => coord m.val (a j)) (coord m.val b) ν l z=0) :
    Surjective (coplanarVariation m a b ν z) := by
  let i := Sum.elim a (fun _ : Unit => b)
  let u := Sum.elim z.1.1 (fun _ : Unit => z.2.1)
  let p j := coord m.val (i j) (u j)
  have hp : p=Sum.elim (fun j => coord m.val (a j) (z.1.1 j)) (fun _ : Unit => coord m.val b z.2.1) :=
    by funext j; cases j <;> rfl
  have hi : Injective p := hp ▸ sep
  have hs (j) : u j∈(C (i j)).source := by cases j with | inl j => exact src j | inr j => exact extra
  have sp (j) : ‖p j-z.2.2.1.1‖^2=z.2.2.1.2^2 := by
    cases j with
    | inl j => exact sub_eq_zero.mp (congrArg (fun v : CoplanarTests δ r => (v.1 j).1.1) zero)
    | inr j => exact sub_eq_zero.mp (congrArg (fun v : CoplanarTests δ r => v.2.1.1) zero)
  have eqn (j) : ⟪ν z.2.2.2,p j⟫_ℝ=l z.2.2.2 := by
    cases j with
    | inl j => exact sub_eq_zero.mp (congrArg (fun v : CoplanarTests δ r => (v.1 j).2.1) zero)
    | inr j => exact sub_eq_zero.mp (congrArg (fun v : CoplanarTests δ r => v.2.2) zero)
  intro v
  let t : Fin (r+1) ⊕ Unit → Jet δ × Jet δ := Sum.elim v.1 (fun _ => (v.2.1,v.2.2,0))
  obtain ⟨Y,hY⟩ := sphere_plane_surjective m i u hs hi _ _ normal _ _ sp eqn t
  exact ⟨Y,Prod.ext (funext fun j => congrFun hY (Sum.inl j))
    (Prod.ext (congrArg (fun q : Jet δ × Jet δ => q.1) (congrFun hY (Sum.inr ())))
      (congrArg (fun q : Jet δ × Jet δ => q.2.1) (congrFun hY (Sum.inr ()))) )⟩

theorem coplanar_normal_ne {k : ℕ} (j : Fin (k+1)) (t : Site (k+1)) :
    CoplanarContactPhysical.normal j t≠0 := by
  intro hz
  have h := congrArg (fun y : Site (k+1) => y j) hz
  change (if j=j then (1:ℝ) else _) = 0 at h
  simp at h

end Crossings.GlobalIncidenceFieldsPlane
