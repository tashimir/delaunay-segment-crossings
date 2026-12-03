-- The same secant neighbourhood works for every finite moment order.
import Crossings.InterfaceMomentGeometry
import Crossings.InterfaceTheorem

noncomputable section
namespace Crossings.InterfaceMomentFrames
open Set Crossings.Secant Crossings.BaseEndpoints Crossings.InterfaceSecants
open Crossings.OrdinaryLocus Crossings.FiniteContacts Crossings.RegularManifold Crossings.InterfaceTheorem
open scoped Topology InnerProductSpace

variable {δ r d : ℕ} {V : Set (Site d)}

def Common (V : Set (Site d)) (x : Site d) (δ : ℕ) : Prop :=
  ∃ U : Set (Site d), IsOpen U ∧ x∈U ∧ U⊆interior (convexHull ℝ V) ∧
    ∀ m M p : ℝ, 0<m → 0<M → 1≤p → U ⊆ RegularWindowMoments.good V d δ m M p

theorem at_endpoints {ι : Type*} (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (e : Charts δ r V) (z₀ : Parameters δ r) (C N : Site d)
    (hδ : 0 < δ) (hd : d = (r+1)*(δ+1))
    (rank : Module.finrank ℝ (chordTangents (fun i u => (e i u : Site d)) z₀) = d-1)
    (hnorm : N ∈ (chordTangents (fun i u => (e i u : Site d)) z₀)ᗮ)
    (hs : ∀ i, ContDiffAt ℝ 2 (fun u => (e i u:Site d)) (z₀.1 i))
    (hi : ∀ i, Function.Injective (fderiv ℝ (fun u => (e i u:Site d)) (z₀.1 i)))
    (hsrc : ∀ i, z₀.1 i ∈ (e i).source)
    (first : ∀ i, 0 < z₀.2 i) (last : 0 < 1-∑ i, z₀.2 i)
    (a b : ℝ) (hab : a < b)
    (EL : Endpoint e z₀.1 (BaseEndpoints.sphere C (anchor e z₀.1) N a))
    (ER : Endpoint e z₀.1 (BaseEndpoints.sphere C (anchor e z₀.1) N b))
    (neg : ⟪N,(EL.extra EL.u:Site d)-anchor e z₀.1⟫_ℝ < 0)
    (pos : 0 < ⟪N,(ER.extra ER.u:Site d)-anchor e z₀.1⟫_ℝ)
    (ordL : ∀ p : V, (p:Site d) ∈ ballContacts V (BaseEndpoints.sphere C (anchor e z₀.1) N a) →
      Ordinary atlas.chart (BaseEndpoints.sphere C (anchor e z₀.1) N a) p)
    (ordR : ∀ p : V, (p:Site d) ∈ ballContacts V (BaseEndpoints.sphere C (anchor e z₀.1) N b) →
      Ordinary atlas.chart (BaseEndpoints.sphere C (anchor e z₀.1) N b) p)
    : Common V (query e z₀) δ := by
  have : Nonempty V := ⟨e (Fin.last r) (z₀.1 (Fin.last r))⟩
  obtain ⟨J,hJ,c,available⟩ := configurations_at_endpoints atlas hV e z₀ C N hδ hd rank hnorm
    hs hi hsrc first last a b hab EL ER neg pos ordL ordR
  obtain ⟨U,hU,hq,hin,estimate⟩ := InterfaceMomentGeometry.of_configurations hV (tangent V)
    (canonical_atlas atlas) (by simpa using hδ) (query e z₀) J hJ c available
  refine ⟨U,hU,hq,hin,?_⟩
  intro m M p hm hM hp
  obtain ⟨β,hβ,A,hA,H⟩ := estimate m M p hm hM hp
  have S := RegularWindowMoments.of_uniform_window hU hβ hA H
  simpa [Site] using S

end Crossings.InterfaceMomentFrames
