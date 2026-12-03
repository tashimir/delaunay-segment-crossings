-- Joint derivatives of the physical sphere equations with a marked degenerate contact.
import Crossings.IncidenceFamilyJetsTwo
import Crossings.FlatContactPhysical

noncomputable section
namespace Crossings.IncidenceFamilyJetsFlat

open Set Function Filter Secant ExtraContacts SmoothEmbeddingSpace IncidenceFamilyJets IncidenceFamilyJetsTwo
open scoped ContDiff Topology InnerProductSpace

variable {δ d r N : ℕ} {X ι : Type*} [TopologicalSpace X]
  {C : ι → OpenPartialHomeomorph (Site (δ+1)) X}

theorem smooth_direction (j : FlatContactPhysical.DirIndex δ) {u : Site δ}
    (hu : u∈((SliceSphereGeometry.atlas δ).chart j).source) :
    ContDiffAt ℝ ∞ (FlatContactPhysical.direction j) u := by
  let all (S : Set (Site (δ+1))) (A : RegularManifold.EmbeddedAtlas (Site δ) S (Fin (δ+1)×Bool)) :=
    ∀ j, ∀ u∈(A.chart j).source, ContDiffAt ℝ ∞ (fun x => (A.chart j x : Site (δ+1))) u
  have transport {S T : Set (Site (δ+1))} (e : S=T) (A : RegularManifold.EmbeddedAtlas (Site δ) S _) :
      all S A → all T (e ▸ A) := by subst T; exact id
  let axes (_ : Fin (δ+1)) := (1:ℝ)
  have reg : all _ (EllipsoidAtlas.atlas axes (fun _ => zero_lt_one)) := by
    intro ⟨i,b⟩ x hx
    have pos : 0<EllipsoidAtlas.remaining axes i x := hx
    have rem : ContDiff ℝ ∞ (EllipsoidAtlas.remaining axes i) := by
      unfold EllipsoidAtlas.remaining
      fun_prop
    have g : ContDiffAt ℝ ∞ (EllipsoidAtlas.graph axes i b) x := by
      apply (contDiffAt_piLp 2).mpr
      intro l
      refine i.succAboveCases ?_ (fun l => ?_) l
      · simp_rw [EllipsoidAtlas.graph_at]
        exact contDiffAt_const.mul (rem.contDiffAt.sqrt pos.ne')
      · simp_rw [EllipsoidAtlas.graph_other]
        exact (EuclideanSpace.proj (𝕜:=ℝ) l).contDiff.contDiffAt
    exact g.congr_of_eventuallyEq (EllipsoidAtlas.chart_eventuallyEq_graph (a:=axes) _ i b hx)
  exact (transport SliceSphereGeometry.surface_eq _ reg) j u hu

private theorem smooth_apply {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} (F : P → D [×k]→L[ℝ] ℝ)
    (v : P → Fin k → D) {p : P} (hF : ContDiffAt ℝ ∞ F p) (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (fun a => F a (v a)) p := by
  let L := ContinuousLinearMap.id ℝ (D [×k]→L[ℝ] ℝ)
  exact (L.analyticAt_uncurry_of_multilinear (x:=(F p,v p))).contDiffAt.comp p (hF.prodMk hv)

def eval (a : Fin (r+1) → ι) (m : Fin (r+1)) (j : FlatContactPhysical.DirIndex δ)
    (f : Map C (Site d)) :=
  FlatContactIncidence.equations (fun i => chartMap f (a i)) m (FlatContactPhysical.direction j)

def variation (a : Fin (r+1) → ι) (m : Fin (r+1)) (j : FlatContactPhysical.DirIndex δ)
    (f : Map C (Site d)) (z : FlatContactIncidence.Config δ r d) (Y : Map C (Site d)) :
    FlatContactIncidence.Tests δ r :=
  let V i := powerVariation (chartMap f (a i)) (chartMap Y (a i)) z.2.1.1
  let x := z.1.1 m
  let v := FlatContactPhysical.direction j z.2.2
  ((fun i => firstJet (V i) (z.1.1 i)),(fun b => fderiv ℝ (fderiv ℝ (V m)) x v (EuclideanSpace.single b 1)),
      iteratedFDeriv ℝ 3 (V m) x (fun _ => v))

theorem along (a : Fin (r+1) → ι) (m : Fin (r+1)) (j : FlatContactPhysical.DirIndex δ)
    (f : Map C (Site d)) (Y : Fin N → Map C (Site d)) (t : Fin N → ℝ)
    (z : FlatContactIncidence.Config δ r d) (U : ∀ i, z.1.1 i∈(C (a i)).source)
    (V : z.2.2 ∈ ((SliceSphereGeometry.atlas δ).chart j).source) :
    let G := fun u : (Fin N → ℝ) × FlatContactIncidence.Config δ r d => eval a m j (perturb f Y u.1) u.2
    ContDiffAt ℝ ∞ G (t,z) ∧ ∀ v, fderiv ℝ G (t,z) (v,0) =
      ∑ k, v k • variation a m j (perturb f Y t) z (Y k) := by
  let P := (Fin N → ℝ) × FlatContactIncidence.Config δ r d
  let G := fun u : P => eval a m j (perturb f Y u.1) u.2
  let ξ (i : Fin (r+1)) (u : P) := u.2.1.1 i
  let c (u : P) := u.2.2.1.1
  let R (u : P) := u.2.2.1.2
  let v (u : P) := FlatContactPhysical.direction j u.2.2.2
  let φ (i : Fin (r+1)) (u : P) := chartMap (perturb f Y u.1) (a i)
  let g (u : P) := power (φ m u) (c u) (R u)
  have hx (i) : ContDiffAt ℝ ∞ (ξ i) (t,z) := by dsimp [ξ]; fun_prop
  have hc : ContDiffAt ℝ ∞ c (t,z) := by dsimp [c]; fun_prop
  have hR : ContDiffAt ℝ ∞ R (t,z) := by dsimp [R]; fun_prop
  have hv : ContDiffAt ℝ ∞ v (t,z) :=
    (smooth_direction j V).fun_comp (f:=fun q : P => q.2.2.2) (t,z) (by fun_prop)
  have hφ (i) : ContDiffAt ℝ ∞ (uncurry (φ i)) ((t,z),ξ i (t,z)) :=
    chart_family_smooth f Y (a i) Prod.fst contDiffAt_fst (U i)
  have hg : ContDiffAt ℝ ∞ (uncurry g) ((t,z),ξ m (t,z)) :=
    (((hφ m).sub (hc.fun_comp (f:=Prod.fst) _ contDiffAt_fst)).norm_sq (𝕜:=ℝ)).sub ((hR.fun_comp (f:=Prod.fst) _ contDiffAt_fst).pow 2)
  have jets (l : ℕ) : ContDiffAt ℝ ∞ (fun u : P => iteratedFDeriv ℝ l (g u) (ξ m u)) (t,z) :=
    (smooth_spatial_jet l g hg).fun_comp (f:=fun u : P => (u,ξ m u)) (t,z) (contDiffAt_id.prodMk (hx m))
  have hrow (b : Fin (δ+1)) : ContDiffAt ℝ ∞
      (fun u : P => fderiv ℝ (fderiv ℝ (g u)) (ξ m u) (v u) (EuclideanSpace.single b 1)) (t,z) := by
    let dirs (u : P) : Fin 2 → Site (δ+1) := ![v u,EuclideanSpace.single b 1]
    have hdirs : ContDiffAt ℝ ∞ dirs (t,z) := by
      apply contDiffAt_pi.mpr
      intro l
      fin_cases l
      · exact hv
      · exact contDiffAt_const
    have sm := smooth_apply _ dirs (jets 2) hdirs
    simpa only [iteratedFDeriv_two_apply,dirs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using sm
  have smooth : ContDiffAt ℝ ∞ G (t,z) := by
    exact (contDiffAt_pi.mpr fun i => smooth_sphereJet (φ i) (ξ i) c R (hφ i) (hx i) hc hR).prodMk
      ((contDiffAt_pi.mpr hrow).prodMk (smooth_apply _ (fun u _ => v u) (jets 3) (contDiffAt_pi.mpr (fun _ => hv))))
  refine ⟨smooth,parameter_component (smooth.differentiableAt (by simp)) ?_⟩
  intro l
  have one (i) := sphereJet_line (chart_smooth (perturb f Y t) (a i) (U i))
    (chart_smooth (Y l) (a i) (U i)) (c (t,z)) (R (t,z))
  have higher (k : ℕ) (w : Fin k → Site (δ+1)) :=
    power_jet_line_apply k (chart_smooth (perturb f Y t) (a m) (U m))
      (chart_smooth (Y l) (a m) (U m)) (c (t,z)) (R (t,z)) w
  change HasDerivAt (fun s : ℝ => FlatContactIncidence.equations
    (fun i => chartMap (perturb f Y (t+s • Pi.single l 1)) (a i)) m (FlatContactPhysical.direction j) z)
    (variation a m j (perturb f Y t) z (Y l)) 0
  simp_rw [chart_line]
  refine (hasDerivAt_pi.mpr one).prodMk ((hasDerivAt_pi.mpr (fun b => ?_)).prodMk (higher 3 _))
  have row := higher 2 ![v (t,z),EuclideanSpace.single b 1]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at row
  exact row

end Crossings.IncidenceFamilyJetsFlat
