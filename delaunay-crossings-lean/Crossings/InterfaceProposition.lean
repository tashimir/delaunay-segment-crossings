-- Used in window estimates for regular contacts.
import Crossings.InterfaceTheorem
import Crossings.InterfaceInitial
import Crossings.InterfaceChartTransport

namespace Crossings.InterfaceProposition

open Set Metric Crossings.Secant Crossings.BasePencil Crossings.BaseEndpoints Crossings.RegularManifold
open Crossings.InterfaceChartTransport Crossings.FiniteContacts Crossings.RegularContacts
open Crossings.OrdinaryLocus Crossings.InterfaceInitial Crossings.SupportSlopes Crossings.SphereSupport
open scoped InnerProductSpace
open Crossings.OrdinaryPower

variable {δ r d : ℕ} {V : Set (Site d)} {I : Type*}

theorem tangent_chord_span (atlas : EmbeddedAtlas (Site δ) V I) (chart : Fin (r+1) → I)
    (z : Parameters δ r) (hx : ∀ i, z.1 i ∈ (atlas.chart (chart i)).source) :
    let e : Charts δ r V := fun i => atlas.chart (chart i)
    chordTangents (fun i u => (e i u:Site d)) z = contactSpan (tangent V) (range (sites e z.1)) := by
  let e : Charts δ r V := fun i => atlas.chart (chart i)
  let φ (i : Fin (r+1)) (u : Site δ) : Site d := e i u
  let P := sites e z.1
  have ht i : (tangent V (P i) : Set (Site d)) = range (fderiv ℝ (φ i) (z.1 i)) := by
    rw [show tangent V (P i) = _ from tangent_at_coordinate atlas (chart i) (hx i)]
    rfl
  let b := Fin.last r
  change chordTangents φ z = contactSpan (tangent V) (range P)
  rw [chordTangents_eq_at_base _ _ b]
  let L := Submodule.span ℝ (range (fun i => P i-P b) ∪ ⋃ i, range (fderiv ℝ (φ i) (z.1 i)))
  have hch (i) : P i-P b ∈ L := Submodule.subset_span (Or.inl (mem_range_self i))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v (⟨i,rfl⟩ | hv)
    · apply Submodule.subset_span
      exact Or.inl ⟨P i,mem_range_self i,P b,mem_range_self b,rfl⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hv
      apply Submodule.subset_span
      exact Or.inr (mem_iUnion.mpr ⟨P i,mem_iUnion.mpr ⟨mem_range_self i,(ht i).symm ▸ hi⟩⟩)
  · apply Submodule.span_le.mpr
    rintro v (⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ | hv)
    · exact (show P i-P b-(P j-P b)=P i-P j by abel) ▸ L.sub_mem (hch i) (hch j)
    · obtain ⟨_, hv'⟩ := mem_iUnion.mp hv
      obtain ⟨⟨i,rfl⟩, hi⟩ := mem_iUnion.mp hv'
      exact Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨i,ht i ▸ hi⟩))

theorem endpoint_of_contact_set (atlas : EmbeddedAtlas (Site δ) V I) (chart : Fin (r+1) → I)
    (x : Tuple δ r) (hx : ∀ i, x i ∈ (atlas.chart (chart i)).source) (c : Site d) {s : ℝ}
    (hr : 0≤s) (hempty : Disjoint V (ball c s)) (p : V)
    (exhaust : V ∩ Metric.sphere c s = insert (p:Site d) (range (sites (fun i => atlas.chart (chart i)) x)))
    (ord : ∀ y : V, (y:Site d) ∈ Metric.sphere c s → Ordinary atlas.chart (c,s) y) :
    ∃ L : Endpoint (fun i => atlas.chart (chart i)) x (c,s), L.extra L.u = p := by
  have phys : ballContacts V (c,s) = V ∩ Metric.sphere c s := contacts_eq_sphere V c hr
  exact endpoint_in_base_charts atlas chart x hx (c,s) p ((support_iff_empty_ball V c hr).2 hempty)
    (phys.trans exhaust) (fun y hy => ord y ((phys ▸ hy).2))

theorem proposition_A_1_uniform (atlas : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
    (hδ : 0<δ) (hd : d=(r+1)*(δ+1)) (q : Site d) (F : Finset (Site d))
    (rep : MinimalRep q F) (card : F.card=r+1)
    (rank : Module.finrank ℝ (contactSpan (tangent V) (F:Set (Site d))) = d-1)
    (cL cR : Site d) (rL rR : ℝ) (hrL : 0≤rL) (hrR : 0≤rR) (hne : cL≠cR)
    (emptyL : Disjoint V (ball cL rL)) (emptyR : Disjoint V (ball cR rR))
    (pL pR : V) (extL : (pL:Site d) ∉ F) (extR : (pR:Site d) ∉ F) (sep : pL≠pR)
    (setL : V ∩ Metric.sphere cL rL = insert (pL:Site d) (F:Set (Site d)))
    (setR : V ∩ Metric.sphere cR rR = insert (pR:Site d) (F:Set (Site d)))
    (ordL : ∀ y : V, (y:Site d) ∈ Metric.sphere cL rL → Ordinary atlas.chart (cL,rL) y)
    (ordR : ∀ y : V, (y:Site d) ∈ Metric.sphere cR rR → Ordinary atlas.chart (cR,rR) y)
    : InterfaceTheorem.CommonLocalWindow V q δ := by
  classical
  have hF : (F:Set (Site d)) ⊆ V := by
    intro x hx
    exact (show x ∈ V ∩ Metric.sphere cL rL from setL.symm ▸ Or.inr hx).1
  obtain ⟨chart,z,src,smooth,imm,image,hfirst,hlast,query⟩ := charts_of_minimal atlas rep card hF
  let e : Charts δ r V := fun i => atlas.chart (chart i)
  have hrank : Module.finrank ℝ (chordTangents (fun i u => (e i u:Site d)) z) = d-1 := by
    rw [tangent_chord_span atlas chart z src, image]; exact rank
  obtain ⟨L,hL⟩ := endpoint_of_contact_set atlas chart z.1 src cL hrL emptyL pL
    (by rwa [image]) ordL
  obtain ⟨R,hR⟩ := endpoint_of_contact_set atlas chart z.1 src cR hrR emptyR pR
    (by rwa [image]) ordR
  have hsites : range (sites e z.1) = (F:Set (Site d)) := image
  have hdiff := fun i => (smooth i).differentiableAt (by norm_num : (2:WithTop ℕ∞) ≠ 0)
  obtain ⟨_,hn,hleft,hright,hneg,hpos⟩ := of_physical_endpoints e z hrL hrR hne L R hdiff
    (by rw [hL,hsites]; exact extL) (by rw [hR,hsites]; exact extR) (by simpa only [hL,hR] using sep)
  let N := cR-cL
  have package (BL BR : Site d × ℝ) (hl : BL=(cL,rL)) (hr : BR=(cR,rR)) :
      ∃ EL : Endpoint e z.1 BL, ∃ ER : Endpoint e z.1 BR,
        ⟪N,(EL.extra EL.u:Site d)-anchor e z.1⟫_ℝ < 0 ∧
        0 < ⟪N,(ER.extra ER.u:Site d)-anchor e z.1⟫_ℝ := by
    subst BL; subst BR; exact ⟨L,R,hneg,hpos⟩
  obtain ⟨EL,ER,hnL,hnR⟩ := package _ _ hleft hright
  rw [← query]
  exact InterfaceTheorem.count_at_endpoints_uniform atlas compact e z cL N hδ hd hrank hn smooth imm src
    hfirst hlast 0 2 (by norm_num) EL ER hnL hnR
    (by
      rw [hleft]; intro p hp
      have hh : ballContacts V (cL,rL) = V ∩ Metric.sphere cL rL := contacts_eq_sphere V cL hrL
      exact ordL p ((hh ▸ hp).2))
    (by
      rw [hright]; intro p hp
      have hh : ballContacts V (cR,rR) = V ∩ Metric.sphere cR rR := contacts_eq_sphere V cR hrR
      exact ordR p ((hh ▸ hp).2))

theorem proposition_A_1 (atlas : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
    (hδ : 0<δ) (hd : d=(r+1)*(δ+1)) (q : Site d) (F : Finset (Site d))
    (rep : MinimalRep q F) (card : F.card=r+1)
    (rank : Module.finrank ℝ (contactSpan (tangent V) (F:Set (Site d))) = d-1)
    (cL cR : Site d) (rL rR : ℝ) (hrL : 0≤rL) (hrR : 0≤rR) (hne : cL≠cR)
    (emptyL : Disjoint V (ball cL rL)) (emptyR : Disjoint V (ball cR rR))
    (pL pR : V) (extL : (pL:Site d) ∉ F) (extR : (pR:Site d) ∉ F) (sep : pL≠pR)
    (setL : V ∩ Metric.sphere cL rL = insert (pL:Site d) (F:Set (Site d)))
    (setR : V ∩ Metric.sphere cR rR = insert (pR:Site d) (F:Set (Site d)))
    (ordL : ∀ y : V, (y:Site d) ∈ Metric.sphere cL rL → Ordinary atlas.chart (cL,rL) y)
    (ordR : ∀ y : V, (y:Site d) ∈ Metric.sphere cR rR → Ordinary atlas.chart (cR,rR) y)
    {m M : ℝ} (hm : 0<m) (hM : 0<M) : InterfaceTheorem.LocalWindow V q δ m M := by
  exact (proposition_A_1_uniform atlas compact hδ hd q F rep card rank cL cR rL rR hrL hrR hne
    emptyL emptyR pL pR extL extR sep setL setR ordL ordR).specialize hm hM

end Crossings.InterfaceProposition
