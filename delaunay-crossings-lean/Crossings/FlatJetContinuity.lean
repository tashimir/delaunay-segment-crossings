-- Joint value and configuration derivative of the physical flat-contact equations.
import Crossings.JointJetCalculus
import Crossings.SpherePowerJetFormulas
import Crossings.FlatContactPhysical

noncomputable section
namespace Crossings.FlatJetContinuity
open Filter Set Function Secant SmoothEmbeddingSpace ExtraContacts GlobalIncidenceFields
  GlobalIncidenceFieldsContinuity JointJetCalculus FlatContactIncidence FlatContactPhysical
open scoped ContDiff Topology InnerProductSpace
variable {M Z E : Type*} [TopologicalSpace M] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem scalar_row {f g h k : M → Z → E} {m : M} {z : Z}
    (c : ℝ) (a : Joint f m z) (b : Joint g m z) (u : Joint h m z) (v : Joint k m z) :
    Joint (fun p y => 2*(⟪f p y,g p y⟫_ℝ+c*⟪h p y,k p y⟫_ℝ)) m z :=
  (fixed (fun q : (E × E) × E × E => 2*(⟪q.1.1,q.1.2⟫_ℝ+c*⟪q.2.1,q.2.2⟫_ℝ))
    (contDiff_const.mul (((contDiff_fst.comp contDiff_fst).inner ℝ (contDiff_snd.comp contDiff_fst)).add
      (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).inner ℝ (contDiff_snd.comp contDiff_snd))))) m _).comp
        ((a.prod b).prod (u.prod v))

variable {ι X : Type*} [TopologicalSpace X] {δ d r : ℕ}
  {C : ι → OpenPartialHomeomorph (Site (δ+1)) X}

theorem flat_joint (b₀ : M → Map C (Site d)) (cb : Continuous b₀)
    (a : Fin (r+1) → ι) (idx : Fin (r+1)) (j : DirIndex δ) (m : M) (z : Config δ r d)
    (src : ∀ l, z.1.1 l∈(C (a l)).source) (dirsrc : z.2.2∈((SliceSphereGeometry.atlas δ).chart j).source) :
    Joint (fun p => equations (fun l => coord (b₀ p) (a l)) idx (direction j)) m z := by
  let x (y : Config δ r d) := y.1.1 idx
  let c (y : Config δ r d) := y.2.1.1
  let R (y : Config δ r d) := y.2.1.2
  let v (y : Config δ r d) := direction j y.2.2
  let φ (p : M) := coord (b₀ p) (a idx)
  have sx : ContDiff ℝ ∞ x := by dsimp [x]; fun_prop
  have sc : ContDiff ℝ ∞ c := by dsimp [c]; fun_prop
  have sj : ContDiffAt ℝ 2 (direction j) z.2.2 := ((SliceSphereGeometry.atlas δ).smooth j).contDiffAt (((SliceSphereGeometry.atlas δ).chart j).open_source.mem_nhds dirsrc)
  have sv : ContDiffAt ℝ 2 v z := sj.comp (f:=fun y : Config δ r d => y.2.2) z (by fun_prop)
  have V := fixedAt sv m
  have A (n : ℕ) : Joint (fun p y => iteratedFDeriv ℝ n (φ p) (x y)) m z :=
    (chart_jet b₀ cb (a idx) n m _ (src idx)).comp (fixed x sx m z)
  have pos := (chart_value b₀ cb (a idx) m _ (src idx)).comp (fixed x sx m z)
  have rad : Joint (fun p y => φ p (x y)-c y) m z :=
    (fixed (fun q : Site d × Site d => q.1-q.2) (by fun_prop) m _).comp (pos.prod (fixed c sc m z))
  have d1 : Joint (fun p y => fderiv ℝ (φ p) (x y) (v y)) m z := by
    simpa only [iteratedFDeriv_one_apply] using
      (applyJet (v:=fun _ y _ => v y) (A 1) (fun _ => V))
  have d2 (w : Config δ r d → Site (δ+1)) (W : Joint (fun _ : M => w) m z) :
      Joint (fun p y => fderiv ℝ (fderiv ℝ (φ p)) (x y) (v y) (w y)) m z := by
    have B : ∀ i : Fin 2, Joint (fun _ : M => fun y => (![v y,w y] : Fin 2 → Site (δ+1)) i) m z := by
      intro i
      fin_cases i
      · exact V
      · exact W
    simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using
      (applyJet (A 2) B)
  have d3 := applyJet (v:=fun _ y _ => v y) (A 3) (fun _ => V)
  let U := x ⁻¹' (C (a idx)).source
  have op : IsOpen U := (C (a idx)).open_source.preimage sx.continuous
  have sm (p : M) (y : Config δ r d) (h : y∈U) : ContDiffAt ℝ ∞ (φ p) (x y) :=
    ((b₀ p).smooth (a idx)).contDiffAt ((C (a idx)).open_source.mem_nhds h)
  apply Joint.prod (joint_pi _) (Joint.prod (joint_pi _) _)
  · intro l
    exact sphere_joint b₀ cb (a l) (fun y : Config δ r d => y.1.1 l) c R
      (by fun_prop) sc (by dsimp [R]; fun_prop) m z (src l)
  · intro l
    let e := EuclideanSpace.single l (1:ℝ)
    have de := (chart_first b₀ cb (a idx) m (x z) e (src idx)).comp (fixed x sx m z)
    have he := scalar_row 1 rad (d2 (fun _ => e) (fixed _ contDiff_const m z)) d1 de
    apply JointJetCalculus.congr he op (src idx)
    intro p y hy
    change fderiv ℝ (fderiv ℝ (SpherePowerJetFormulas.power (φ p) (c y) (R y))) (x y) (v y) e = 2*(⟪φ p (x y)-c y, fderiv ℝ (fderiv ℝ (φ p)) (x y) (v y) e⟫_ℝ + 1*⟪fderiv ℝ (φ p) (x y) (v y),fderiv ℝ (φ p) (x y) e⟫_ℝ)
    rw [one_mul]
    exact SpherePowerJetFormulas.hessian ((sm p y hy).of_le (by simp)) (c y) (R y) (v y) e
  · have he := scalar_row 3 rad d3 d1 (d2 v V)
    apply JointJetCalculus.congr he op (src idx)
    intro p y hy
    exact SpherePowerJetFormulas.cubic ((sm p y hy).of_le (by simp)) (c y) (R y) (v y)

end Crossings.FlatJetContinuity
