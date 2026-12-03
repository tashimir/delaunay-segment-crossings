-- An open subset of the hull supporting all finite moments and all sampling laws.
import Crossings.InterfaceMomentFrames
import Crossings.GeometricInterfaceWalk

noncomputable section
namespace Crossings.InterfaceWindowMoments
open Set Metric Crossings.Secant Crossings.BasePencil Crossings.BaseEndpoints Crossings.RegularManifold
open Crossings.InterfaceChartTransport Crossings.FiniteContacts Crossings.RegularContacts
open Crossings.OrdinaryLocus Crossings.InterfaceInitial Crossings.SupportSlopes Crossings.SphereSupport
open scoped InnerProductSpace
open Crossings.OrdinaryPower

variable {δ r d : ℕ} {V : Set (Site d)} {I : Type*}

open InterfaceProposition
theorem of_ordinary_endpoints (atlas : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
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
    : InterfaceMomentFrames.Common V q δ := by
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
  exact InterfaceMomentFrames.at_endpoints atlas compact e z cL N hδ hd hrank hn smooth imm src
    hfirst hlast 0 2 (by norm_num) EL ER hnL hnR
    (by
      rw [hleft]; intro p hp
      have hh : ballContacts V (cL,rL) = V ∩ Metric.sphere cL rL := contacts_eq_sphere V cL hrL
      exact ordL p ((hh ▸ hp).2))
    (by
      rw [hright]; intro p hp
      have hh : ballContacts V (cR,rR) = V ∩ Metric.sphere cR rR := contacts_eq_sphere V cR hrR
      exact ordR p ((hh ▸ hp).2))

open GeometricInterfaceWalk (PhysicalInterface classified)

theorem common_domain [Nonempty V] (atlas : EmbeddedAtlas (Site δ) V I) (hV : IsCompact V)
    (hδ : 0<δ) :
    ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ V) ∧ classified atlas ⊆ G ∧
      ∀ m M p : ℝ, 0<m → 0<M → 1≤p → G ⊆ RegularWindowMoments.good V d δ m M p := by
  let G := regular atlas ∪ {x | InterfaceMomentFrames.Common V x δ}
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · refine (isOpen_regular atlas hV).union (isOpen_iff_mem_nhds.mpr ?_)
    intro x hx
    obtain ⟨U,ho,hu,sub,est⟩ := hx
    exact Filter.mem_of_superset (ho.mem_nhds hu) fun y hy => ⟨U,ho,hy,sub,est⟩
  · intro q hq
    rcases hq with h | ⟨U,_,h,sub,_⟩
    · exact h.1
    · exact sub h
  · intro q hq
    change q ∈ regular atlas ∨ Nonempty (PhysicalInterface atlas q) at hq
    rcases hq with hr | nonempty
    · exact Or.inl hr
    · let x : PhysicalInterface atlas q := Classical.choice nonempty
      exact Or.inr (of_ordinary_endpoints atlas hV hδ x.resonance q x.base x.minimal x.card
        x.rank x.cL x.cR x.rL x.rR x.hrL x.hrR x.distinctCenters x.emptyL x.emptyR
        x.pL x.pR x.extraL x.extraR x.distinctExtra x.contactsL x.contactsR x.ordinaryL x.ordinaryR)
  · intro m M p hm hM hp q hq
    rcases hq with h | ⟨U,_,hu,_,est⟩
    · have regularBound := RegularWindowMoments.regular_subset_good atlas hV
          (by simpa [Site] using hδ) hm hM hp h
      simpa [Site] using regularBound
    · exact est m M p hm hM hp hu

end Crossings.InterfaceWindowMoments
