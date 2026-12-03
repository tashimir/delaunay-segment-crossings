-- Tangent ranges and chart-independent ordinary endpoint tests in an embedded atlas.
import Crossings.ChartInvariance
import Crossings.RegularManifold
import Crossings.BaseEndpoints
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

namespace Crossings.InterfaceChartTransport

open Set Filter Crossings.TangentIncidence Crossings.RegularManifold Crossings.ChartInvariance
open Crossings.OrdinaryLocus Crossings.FiniteContacts Crossings.SphereSupport Crossings.SupportSlopes
open scoped Topology

variable {D F ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {V : Set F}

theorem ambient_inverse_coordinates (e : OpenPartialHomeomorph D V) (p : V) (h : p ∈ e.target)
    (hs : ContDiffAt ℝ 2 (fun u => (e u:F)) (e.symm p))
    (hi : Function.Injective (fderiv ℝ (fun u => (e u:F)) (e.symm p))) :
    ∃ G : F → D, ContDiffAt ℝ 2 G (p:F) ∧ ∀ᶠ y : V in 𝓝 p, G (y:F) = e.symm y := by
  let f (u : D) : F := e u
  let x := e.symm p
  let A := fderiv ℝ f x
  obtain ⟨l,hl⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let P := l.toContinuousLinearMap
  let g := P ∘ f
  let I := ContinuousLinearEquiv.refl ℝ D
  have hi' : P.comp A = (I : D →L[ℝ] D) := by ext v; exact DFunLike.congr_fun hl v
  have hd : HasFDerivAt g (I : D →L[ℝ] D) x := by
    rw [←hi']
    exact P.hasFDerivAt.comp x (hs.differentiableAt (by norm_num)).hasFDerivAt
  have hg : ContDiffAt ℝ 2 g x := P.contDiff.contDiffAt.comp x hs
  let inv := hg.localInverse hd (by norm_num)
  have hp : g x = P (p:F) := congrArg (fun v : V => P (v:F)) (e.right_inv h)
  have hinv : ContDiffAt ℝ 2 inv (P (p:F)) := hp ▸ hg.to_localInverse hd (by norm_num)
  refine ⟨inv ∘ P,hinv.comp (p:F) P.contDiff.contDiffAt,?_⟩
  have hleft : ∀ᶠ u in 𝓝 x, inv (g u) = u :=
    (hg.hasStrictFDerivAt' hd (by norm_num)).eventually_left_inverse
  filter_upwards [(e.symm.continuousAt h).tendsto.eventually hleft,e.open_target.mem_nhds h] with y hy ht
  have he : g (e.symm y) = P (y:F) := congrArg (fun v : V => P (v:F)) (e.right_inv ht)
  change inv (P (y:F)) = e.symm y
  rwa [he] at hy

theorem overlap_transition (a e : OpenPartialHomeomorph D V) (p : V)
    (ha : p ∈ a.target) (he : p ∈ e.target)
    (hφ : ContDiffAt ℝ 2 (fun u => (a u:F)) (a.symm p))
    (hψ : ContDiffAt ℝ 2 (fun u => (e u:F)) (e.symm p))
    (iφ : Function.Injective (fderiv ℝ (fun u => (a u:F)) (a.symm p)))
    (iψ : Function.Injective (fderiv ℝ (fun u => (e u:F)) (e.symm p))) :
    ContDiffAt ℝ 2 (fun u => a.symm (e u)) (e.symm p) ∧
    (fderiv ℝ (fun u => a.symm (e u)) (e.symm p)).IsInvertible := by
  let τ (u : D) := a.symm (e u)
  let φ (u : D) : F := a u
  let ψ (u : D) : F := e u
  let x := e.symm p
  obtain ⟨G,hG,hcoord⟩ := ambient_inverse_coordinates a p ha hφ iφ
  have hpoint : ψ x = (p:F) := congrArg Subtype.val (e.right_inv he)
  have hτx : τ x = a.symm p := congrArg a.symm (e.right_inv he)
  have near : Tendsto e (𝓝 x) (𝓝 p) := by
    simpa only [e.right_inv he,x] using (e.continuousAt (e.map_target he)).tendsto
  have eqn : τ =ᶠ[𝓝 x] G ∘ ψ := (near.eventually hcoord).mono fun _ hy => hy.symm
  have hτ : ContDiffAt ℝ 2 τ x := (((hpoint.symm ▸ hG) : ContDiffAt ℝ 2 G (ψ x)).comp x hψ).congr_of_eventuallyEq eqn
  have heq : ψ =ᶠ[𝓝 x] φ ∘ τ :=
    (near.eventually (a.open_target.mem_nhds ha)).mono fun u hu => (congrArg Subtype.val (a.right_inv hu)).symm
  let L := fderiv ℝ τ x
  have hchain : fderiv ℝ ψ x = (fderiv ℝ φ (τ x)).comp L :=
    heq.fderiv_eq.trans (fderiv_comp x (hτx.symm ▸ hφ.differentiableAt (by norm_num))
      (hτ.differentiableAt (by norm_num)))
  have hinj : Function.Injective L := by
    intro v w hv
    apply iψ
    change fderiv ℝ ψ x v = fderiv ℝ ψ x w
    rw [hchain]
    exact congrArg (fderiv ℝ φ (τ x)) hv
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mp hinj
  exact ⟨hτ,(LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv,rfl⟩

theorem ordinary_in_chosen_chart (a : EmbeddedAtlas D V ι) (i : ι) (p : V) (B : F × ℝ)
    (hp : p ∈ (a.chart i).target)
    (hs : IsSupport V height (powerPlane B.1 (B.2^2))) (hb : (p:F) ∈ ballContacts V B) :
    Ordinary a.chart B p ↔ ChartOrdinary (a.chart i) B p := by
  refine ⟨?_,fun h => ⟨i,h⟩⟩
  rintro ⟨j,hj⟩
  have smooth (k) (h : p ∈ (a.chart k).target) := (a.smooth k).contDiffAt
    ((a.chart k).open_source.mem_nhds ((a.chart k).map_target h))
  obtain ⟨ht,hi⟩ := overlap_transition (a.chart j) (a.chart i) p hj.1 hp
    (smooth j hj.1) (smooth i hp) (a.immersion j _ ((a.chart j).map_target hj.1))
    (a.immersion i _ ((a.chart i).map_target hp))
  exact (chartOrdinary_iff_on_overlap (a.chart j) (a.chart i) p B hj.1 hp
    (smooth j hj.1) (smooth i hp) ht hi hs hb).mpr hj

theorem tangent_at_coordinate (a : EmbeddedAtlas D V ι) (i : ι) {u : D}
    (hu : u ∈ (a.chart i).source) :
    tangent V (a.chart i u:F) = (fderiv ℝ (fun x => (a.chart i x:F)) u).range := by
  let e := a.chart i
  have h := tangentConeAt_eq_range_of_injective e (e u) (e.map_source hu)
    (by rw [e.left_inv hu]; exact ((a.smooth i).of_le (show 1 ≤ (2:WithTop ℕ∞) by norm_num)).contDiffAt
          (e.open_source.mem_nhds hu)) (by rw [e.left_inv hu]; exact a.immersion i u hu)
  rw [e.left_inv hu] at h
  change Submodule.span ℝ (tangentConeAt ℝ V (e u:F)) = _
  rw [h,Submodule.span_eq]

theorem tangent_near_tuple {I : Type*} [Fintype I] (a : EmbeddedAtlas D V ι) (chart : I → ι)
    (x₀ : I → D) (hs : ∀ i, x₀ i ∈ (a.chart (chart i)).source) :
    ∀ᶠ x in 𝓝 x₀, ∀ i, x i ∈ (a.chart (chart i)).source ∧
      tangent V (a.chart (chart i) (x i):F) = (fderiv ℝ (fun y => (a.chart (chart i) y:F)) (x i)).range := by
  apply Filter.eventually_all.mpr
  intro i
  have H := ((continuous_apply i).continuousAt (x := x₀)).tendsto.eventually
    ((a.chart (chart i)).open_source.mem_nhds (hs i))
  exact H.mono fun x h => ⟨h,tangent_at_coordinate a (chart i) h⟩

open Crossings.Secant Crossings.BasePencil Crossings.BaseEndpoints

theorem endpoint_in_base_charts {δ r d : ℕ} {V : Set (Site d)}
    (atlas : EmbeddedAtlas (Site δ) V ι) (chart : Fin (r+1) → ι)
    (x : Tuple δ r) (src : ∀ i, x i ∈ (atlas.chart (chart i)).source)
    (B : Site d × ℝ) (tip : V) (supp : IsSupport V height (powerPlane B.1 (B.2^2)))
    (list : ballContacts V B = insert (tip:Site d) (range (sites (fun i => atlas.chart (chart i)) x)))
    (ordinary : ∀ y : V, (y:Site d) ∈ ballContacts V B → Ordinary atlas.chart B y) :
    ∃ P : Endpoint (fun i => atlas.chart (chart i)) x B, P.extra P.u = tip := by
  let e (i : Fin (r+1)) := atlas.chart (chart i)
  obtain ⟨j,hj⟩ := atlas.cover tip
  let g := atlas.chart j
  have ht : (tip:Site d) ∈ ballContacts V B := list ▸ mem_insert _ _
  have base (i) : sites e x i ∈ ballContacts V B := by rw [list]; exact Or.inr ⟨i,rfl⟩
  have hb (i) := (ordinary_in_chosen_chart atlas (chart i) (e i (x i)) B
    ((e i).map_source (src i)) supp (base i)).mp (ordinary _ (base i))
  have hx := (ordinary_in_chosen_chart atlas j tip B hj supp ht).mp (ordinary tip ht)
  refine ⟨{ extra := g, u := g.symm tip, mem_source := g.map_target hj
            smooth := (atlas.smooth j).contDiffAt (g.open_source.mem_nhds (g.map_target hj))
            support := supp, base_zero := fun i => (mem_ballContacts.mp (base i)).2
            power_zero := ?_, ordinary := hx.2, ordinary_base := ?_, cover := ?_ },g.right_inv hj⟩
  · rw [g.right_inv hj]
    exact (mem_ballContacts.mp ht).2
  · intro i
    have h := (hb i).2
    change ∀ v : Site δ, ‖v‖ = 1 →
      0 < OrdinaryPower.curvature (OrdinaryPower.chartPower (fun y => (e i y:Site d)))
            (B,(e i).symm (e i (x i))) (0,v) at h
    rwa [(e i).left_inv (src i)] at h
  · intro y hy
    have hm := mem_ballContacts.mpr ⟨y.property,hy⟩
    rw [list] at hm
    rcases hm with h | ⟨i,h⟩
    · exact Or.inl ((Subtype.ext h).trans (g.right_inv hj).symm)
    · exact Or.inr ⟨i,Subtype.ext h⟩

end Crossings.InterfaceChartTransport
