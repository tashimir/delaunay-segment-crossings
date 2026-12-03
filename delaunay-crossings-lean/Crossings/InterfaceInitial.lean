-- Used in window estimates for regular contacts.
import Crossings.PencilUniqueness
import Crossings.InterfaceSecants
import Crossings.ChartInvariance
import Crossings.RegularManifold

namespace Crossings.InterfaceInitial

open Set Metric Crossings.BaseEndpoints Crossings.Secant Crossings.FiniteContacts
open Crossings.SupportSlopes Crossings.SphereSupport Crossings.OrdinaryPower Crossings.BasePencil
open Crossings.EndpointPower Crossings.PencilUniqueness Crossings.RegularContacts
open scoped InnerProductSpace

variable {δ r d : ℕ} {V : Set (Site d)}

theorem minimal_weights {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Finset E} {q : E} (hmin : MinimalRep q F) (hcard : F.card = r+1) :
    ∃ lab : Fin (r+1) ≃ F, ∃ w : Fin (r+1) → ℝ, (∀ i, 0<w i) ∧
      ∑ i,w i=1 ∧ ∑ i,w i • (lab i:E) = q := by
  classical
  obtain ⟨a,ha,hs,hb⟩ := Finset.mem_convexHull'.mp hmin.1
  have pos (x : F) : 0<a x := by
    by_contra! h
    have hx := le_antisymm h (ha _ x.property)
    have hs' : ∑ y ∈ F.erase x.val, a y = 1 := by
      rw [← Finset.sum_erase_add F a x.property, hx, add_zero] at hs
      exact hs
    have hb' : ∑ y ∈ F.erase x.val, a y • y = q := by
      rw [← Finset.sum_erase_add F (fun y => a y • y) x.property] at hb
      simpa only [hx,zero_smul,add_zero] using hb
    apply hmin.2 (F.erase x.val) (Finset.erase_ssubset x.property)
    rw [← hb']
    exact (convex_convexHull ℝ _).sum_mem
      (fun y hy => ha y (Finset.mem_of_mem_erase hy)) hs'
      (fun y hy => subset_convexHull ℝ (F.erase x.val : Set E) hy)
  let lab : Fin (r+1) ≃ F := Fintype.equivOfCardEq (by simpa using hcard.symm)
  refine ⟨lab,fun i => a (lab i), fun i => pos (lab i),?_,?_⟩
  · rw [lab.sum_comp (fun x : F => a x)]
    simpa [Finset.sum_attach] using hs
  · rw [lab.sum_comp (fun x : F => a x • (x:E))]
    exact (Finset.sum_attach F (fun y : E => a y • y)).trans hb

theorem charts_of_minimal {I : Type*} (atlas : Crossings.RegularManifold.EmbeddedAtlas (Site δ) V I)
    {q : Site d} {F : Finset (Site d)} (hmin : MinimalRep q F) (hcard : F.card=r+1)
    (hV : (F:Set (Site d)) ⊆ V) :
    ∃ (a : Fin (r+1) → I) (z : Parameters δ r), let e : Charts δ r V := fun i => atlas.chart (a i)
      (∀ i, z.1 i ∈ (e i).source) ∧
      (∀ i, ContDiffAt ℝ 2 (fun u => (e i u:Site d)) (z.1 i)) ∧
      (∀ i, Function.Injective (fderiv ℝ (fun u => (e i u:Site d)) (z.1 i))) ∧
      range (sites e z.1) = (F:Set (Site d)) ∧ (∀ i,0<z.2 i) ∧ 0<1-∑ i,z.2 i ∧
      Crossings.InterfaceSecants.query e z = q := by
  classical
  obtain ⟨lab,w,pos,hs,hb⟩ := minimal_weights hmin hcard
  let pp (i) : V := ⟨lab i,hV (lab i).property⟩
  choose a ha using fun i => atlas.cover (pp i)
  let e : Charts δ r V := fun i => atlas.chart (a i)
  let x : Tuple δ r := fun i => (e i).symm (pp i)
  let z : Parameters δ r := (x,fun i => w i.castSucc)
  have hx i : x i ∈ (e i).source := (e i).map_target (ha i)
  have he i : sites e x i = (lab i:Site d) := congrArg Subtype.val ((e i).right_inv (ha i))
  have hr : range (sites e x) = (F:Set (Site d)) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩; rw [he]; exact (lab i).property
    · intro hy
      obtain ⟨i,hi⟩ := lab.surjective ⟨y,hy⟩
      exact ⟨i,(he i).trans (congrArg Subtype.val hi)⟩
  have hlast := hs
  rw [Fin.sum_univ_castSucc] at hlast
  refine ⟨a,z,hx,(fun i => (atlas.smooth (a i)).contDiffAt ((e i).open_source.mem_nhds (hx i))),
    (fun i => atlas.immersion _ _ (hx i)),hr,(fun i => pos i.castSucc),by
      change 0<1-∑ i : Fin r,w i.castSucc; linarith [pos (Fin.last r)],?_⟩
  change secantMap (fun i u => (e i u:Site d)) (x,fun i => w i.castSucc) = q
  rw [secantMap_of_sum_one _ _ w hs]
  change ∑ i, w i • sites e x i = _
  simpa only [he] using hb

private theorem normalized_sphere {e : Charts δ r V} {x : Tuple δ r} {c c' : Site d} {s : ℝ}
    (hs : 0≤s) (h : chartPower id ((c,s),anchor e x)=0) :
    sphere c (anchor e x) (c'-c) 0 = (c,s) := by
  have he : ‖anchor e x-c‖=s := (sq_eq_sq₀ (norm_nonneg _) hs).mp (sub_eq_zero.mp h)
  simp [BaseEndpoints.sphere,he]

theorem of_physical_endpoints (e : Charts δ r V) (z : Parameters δ r)
    {cL cR : Site d} {rL rR : ℝ} (hrL : 0≤rL) (hrR : 0≤rR) (hne : cL ≠ cR)
    (L : Endpoint e z.1 (cL,rL)) (R : Endpoint e z.1 (cR,rR))
    (hφ : ∀ i, DifferentiableAt ℝ (fun u => (e i u:Site d)) (z.1 i))
    (hL : (L.extra L.u:Site d) ∉ range (sites e z.1))
    (hR : (R.extra R.u:Site d) ∉ range (sites e z.1))
    (hLR : L.extra L.u ≠ R.extra R.u) :
    let N := cR-cL
    N ≠ 0 ∧ N ∈ (chordTangents (fun i u => (e i u:Site d)) z)ᗮ ∧
    sphere cL (anchor e z.1) N 0 = (cL,rL) ∧ sphere cL (anchor e z.1) N 2 = (cR,rR) ∧
    ⟪N,(L.extra L.u:Site d)-anchor e z.1⟫_ℝ < 0 ∧
    0 < ⟪N,(R.extra R.u:Site d)-anchor e z.1⟫_ℝ := by
  let N := cR-cL
  let φ (i : Fin (r+1)) (v : Site δ) : Site d := e i v
  have L' := rows_of_support e z.1 cL rL L.support
    (fun i => mem_ballContacts.mpr ⟨(e i (z.1 i)).property,L.base_zero i⟩) hφ
  have R' := rows_of_support e z.1 cR rR R.support
    (fun i => mem_ballContacts.mpr ⟨(e i (z.1 i)).property,R.base_zero i⟩) hφ
  have hperp : N ∈ (chordTangents φ z)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hle : chordTangents φ z ≤ LinearMap.ker (innerSL ℝ N).toLinearMap := by
      rw [← span_siteRows]
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change ⟪cR-cL,siteRows φ z.1 k⟫_ℝ = 0
      rw [real_inner_comm,inner_sub_right]
      exact sub_eq_zero.mpr ((R' k).trans (L' k).symm)
    rw [real_inner_comm]
    exact hle hv
  have hleft : BaseEndpoints.sphere cL (anchor e z.1) N 0 = (cL,rL) :=
    normalized_sphere (c':=cR) hrL (L.base_zero (Fin.last r))
  have sr : ‖anchor e z.1-cR‖=rR :=
    (sq_eq_sq₀ (norm_nonneg _) hrR).mp (sub_eq_zero.mp (R.base_zero (Fin.last r)))
  have hright : sphere cL (anchor e z.1) N 2 = (cR,rR) := by simp [BaseEndpoints.sphere,N,sr]
  have strikt {b : Site d × ℝ} (E : Endpoint e z.1 b) (p : V)
      (nonbase : (p:Site d) ∉ range (sites e z.1)) (nontip : p ≠ E.extra E.u) :
      0 < chartPower id (b,(p:Site d)) := by
    have l := sub_nonneg.mpr (E.support p p.property)
    change 0 ≤ gap height (powerPlane b.1 (b.2^2)) p at l
    rw [gap_eq_power] at l
    apply lt_of_le_of_ne l
    intro hz
    rcases E.cover p hz.symm with h | ⟨i,hi⟩
    · exact nontip h
    · exact nonbase ⟨i,congrArg Subtype.val hi⟩
  have equiv (a : ℝ) (p : Site d) : power cL (anchor e z.1) N a p =
      chartPower id (sphere cL (anchor e z.1) N a,p) := rfl
  have line (p : Site d) := power_increment cL (anchor e z.1) N p 0 2
  have line' (p : Site d) : chartPower id ((cR,rR),p) =
      chartPower id ((cL,rL),p) - 2*⟪N,p-anchor e z.1⟫_ℝ := by
    simpa only [equiv,hright,hleft,sub_zero] using line p
  refine ⟨sub_ne_zero.mpr hne.symm,hperp,hleft,hright,?_,?_⟩
  · linarith only [line' (L.extra L.u),L.power_zero,strikt R (L.extra L.u) hL hLR]
  · linarith only [line' (R.extra R.u),R.power_zero,strikt L (R.extra R.u) hR hLR.symm]

theorem common_base_of_supporting_cells {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {H : E → ℝ} {u v : Plane E} {F : Finset E} {q : E}
    (hu : IsSupport S H u) (hv : IsSupport S H v)
    (rep : MinimalRep q F) (card : F.card=r+1) (base : (F:Set E) ⊆ contacts S H u)
    (query : q ∈ cell S H v) : (F:Set E) ⊆ contacts S H v := by
  classical
  obtain ⟨lab,w,hw,hs,hq⟩ := minimal_weights rep card
  have hU : q ∈ cell S H u := convexHull_mono base rep.1
  have hval := (lowerHeight_eq_on_cell hu hU).symm.trans (lowerHeight_eq_on_cell hv query)
  have share := positive_atoms w (fun i => (lab i:E)) hw hs (fun i => base (lab i).property)
    hv (by rwa [hq])
  intro p hp
  obtain ⟨i,hi⟩ := lab.surjective ⟨p,hp⟩
  simpa [hi] using share i

end Crossings.InterfaceInitial
