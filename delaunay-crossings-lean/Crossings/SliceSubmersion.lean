-- Coordinates for a regular axial level, with their first parameter equal to the physical axial coordinate throughout the chart.
import Crossings.InterfaceChartTransport
import Crossings.ChartMass
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

namespace Crossings.SliceSubmersion

open Set Metric Crossings.RegularManifold Crossings.ChartMass
open scoped Topology

variable {D W E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem split_functional (L : D →L[ℝ] ℝ) {u : D} (hu : L u≠0)
    (dim : Module.finrank ℝ D = 1+Module.finrank ℝ W) :
    ∃ A : D ≃L[ℝ] ℝ×W, ∀ d, (A d).1=L d := by
  let v := (L u)⁻¹ • u
  have lv : L v=1 := by simp [v,hu]
  let p : D →ₗ[ℝ] D := LinearMap.id-L.toLinearMap.smulRight v
  have hp (d : D) : p d ∈ L.ker := by
    change L (d - L d • v)=0
    simp [lv]
  let P := p.codRestrict L.ker hp
  let T := L.toLinearMap.prod P
  have left (d : D) : (T d).1 • v+((T d).2:D) = d := by
    change L d • v + (d-L d • v)=d
    abel
  have right (w : ℝ×L.ker) : T (w.1 • v+(w.2:D))=w := by
    have h1 : L (w.1 • v+(w.2:D))=w.1 := by simp [lv]
    apply Prod.ext h1
    apply Subtype.ext
    change w.1 • v+(w.2:D)- L (w.1 • v+(w.2:D)) • v = (w.2:D)
    rw [h1]
    abel
  let inv (w : ℝ×L.ker) : D := w.1 • v+(w.2:D)
  have linv : Function.LeftInverse inv T := left
  let A := (LinearEquiv.ofBijective T ⟨linv.injective,
    fun w => ⟨_,right w⟩⟩).toContinuousLinearEquiv
  have dim' : Module.finrank ℝ L.ker = Module.finrank ℝ W := by
    have ha := A.finrank_eq
    rw [Module.finrank_prod,Module.finrank_self] at ha
    omega
  let B : L.ker ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq dim'
  refine ⟨A.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr B),fun _ => rfl⟩

omit [FiniteDimensional ℝ E] in
theorem axial_chart {V : Set E} (e : OpenPartialHomeomorph D V) (p : V) (hp : p ∈ e.target)
    (axis : E →L[ℝ] ℝ) (dim : Module.finrank ℝ D = 1+Module.finrank ℝ W)
    (reg : ContDiffAt ℝ 1 (fun z => (e z:E)) (e.symm p))
    (imm : Function.Injective (fderiv ℝ (fun z => (e z:E)) (e.symm p)))
    (subm : ∃ u, axis (fderiv ℝ (fun z => (e z:E)) (e.symm p) u) ≠ 0) :
    ∃ c : PatchChart (ℝ×W) V, p ∈ c.parametrization.target ∧
      ∀ z ∈ c.parametrization.source, axis (c.parametrization z:E)=z.1 := by
  let u := e.symm p
  let φ := fun z : D => (e z:E)
  let L := fderiv ℝ φ u
  obtain ⟨w,hw⟩ := subm
  obtain ⟨T,hT⟩ := split_functional (axis.comp L) (u:=w) hw dim
  let snd := (ContinuousLinearMap.snd ℝ ℝ W).comp (T : D →L[ℝ] ℝ×W)
  let f (z : D) := (axis (φ z),snd z)
  have ds : HasFDerivAt f (T : D →L[ℝ] ℝ×W) u := by
    have dφ : HasFDerivAt φ L u := (reg.differentiableAt one_ne_zero).hasFDerivAt
    have hh := (axis.hasFDerivAt.comp u dφ).prodMk snd.hasFDerivAt
    have eq : (axis.comp L).prod snd=(T : D →L[ℝ] ℝ×W) := by
      ext v
      · exact (hT v).symm
      · rfl
    rwa [←eq]
  have smooth : ContDiffAt ℝ 1 f u :=
    (axis.contDiff.contDiffAt.comp u reg).prodMk snd.contDiff.contDiffAt
  let g := smooth.toOpenPartialHomeomorph f ds one_ne_zero
  let c := g.symm.trans e
  have src : u ∈ g.source := smooth.mem_toOpenPartialHomeomorph_source ds one_ne_zero
  have cu : p ∈ c.target := ⟨hp,src⟩
  have inv : g.symm (f u)=u := g.left_inv src
  have dinv : HasFDerivAt g.symm (T.symm : (ℝ×W) →L[ℝ] D) (f u) :=
    (smooth.hasStrictFDerivAt' ds one_ne_zero).to_localInverse.hasFDerivAt
  have cinv : ContDiffAt ℝ 1 g.symm (f u) := smooth.to_localInverse ds one_ne_zero
  have c1 : ContDiffAt ℝ 1 (fun z => (c z:E)) (c.symm p) :=
    ((inv.symm ▸ reg) : ContDiffAt ℝ 1 φ (g.symm (f u))).comp (f u) cinv
  have dψ : HasFDerivAt (fun z => (c z:E)) (L.comp (T.symm : (ℝ×W) →L[ℝ] D)) (c.symm p) := by
    have hφ : HasFDerivAt φ L (g.symm (f u)) := by
      rw [inv]
      exact (reg.differentiableAt one_ne_zero).hasFDerivAt
    exact hφ.comp (f u) dinv
  obtain ⟨C,hpC,eq,on⟩ := regular_parametrization_chart c p cu c1 (by
    rw [dψ.fderiv]; exact imm.comp T.symm.injective)
  refine ⟨C,hpC,?_⟩
  intro z hz
  have hz' : z ∈ c.source := on hz
  change axis ((C.parametrization z):E)=z.1
  rw [congrFun eq z]
  exact congrArg Prod.fst (g.right_inv hz'.1)

theorem of_tangent {ι : Type*} {V : Set E} (atlas : EmbeddedAtlas D V ι)
    (axis : E →L[ℝ] ℝ) (dim : Module.finrank ℝ D=1+Module.finrank ℝ W)
    (p : V) (subm : ∃ v ∈ tangent V (p:E), axis v≠0) :
    ∃ c : PatchChart (ℝ×W) V, p ∈ c.parametrization.target ∧
      ∀ z ∈ c.parametrization.source, axis (c.parametrization z:E)=z.1 := by
  obtain ⟨i,hi⟩ := atlas.cover p
  let e := atlas.chart i
  let u := e.symm p
  have hu : u ∈ e.source := e.map_target hi
  have hreg := ((atlas.smooth i).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt
    (e.open_source.mem_nhds hu)
  apply axial_chart e p hi axis dim hreg (atlas.immersion i _ hu)
  obtain ⟨v,hv,hn⟩ := subm
  have tang := Crossings.InterfaceChartTransport.tangent_at_coordinate atlas i hu
  rw [e.right_inv hi] at tang
  rw [tang] at hv
  obtain ⟨w,rfl⟩ := hv
  exact ⟨w,hn⟩

end Crossings.SliceSubmersion
