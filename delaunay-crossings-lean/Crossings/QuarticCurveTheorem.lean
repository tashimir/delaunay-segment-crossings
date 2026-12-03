-- Used in fourth-order contact on a connected analytic curve.
import Crossings.AnalyticPolarRealization
import Crossings.AnalyticPolarHarmonics
import Crossings.AnalyticShrinkingArcs
import Crossings.AnalyticShrinkingPiercing
import Crossings.AnalyticShrinkingCount
import Crossings.AnalyticShrinkingGeneralPosition

noncomputable section
namespace Crossings.QuarticCurveTheorem
open Set Metric Filter Real MeasureTheory CircleGeometry SmoothCircleLength
open scoped Topology

theorem contact_order {ε : ℝ} (ep : 0<ε) :
    ∃ M : ℕ, 4≤M ∧ 2<ε*((M-1:ℕ):ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  refine ⟨m+4,by omega,?_⟩
  have h := (div_lt_iff₀ ep).mp hm
  have sub : m+4-1=m+3 := by omega
  rw [sub,Nat.cast_add,Nat.cast_ofNat]
  linarith

theorem theorem_5_1 {ε : ℝ} (ep : 0<ε) (es : ε<1/3) :
    ∃ L : Loop, AnalyticOnNhd ℝ L.curve univ ∧ IsConnected L.Γ ∧
      (∀ j : Fin 3, AnalyticPolarHarmonics.FiniteExpansion (fun t => L.curve t j)) ∧
      (∀ᵐ stream ∂Measure.infinitePi (fun _ : ℕ => L.sampling), ∀ n : ℕ,
        (∀ e : Fin 4 ↪ Fin n, AffineIndependent ℝ (fun j => stream (e j))) ∧
        ∀ e : Fin 5 ↪ Fin n, ¬ ∃ c : Space, ∃ r : ℝ, ∀ j, stream (e j)∈sphere c r) ∧
      ∃ u v : Space, ∃ ρ>0, closure (ball u ρ)⊆interior (convexHull ℝ L.Γ) ∧
        closure (ball v ρ)⊆interior (convexHull ℝ L.Γ) ∧
        Disjoint (closure (ball u ρ)) (closure (ball v ρ)) ∧
        AnalyticShrinkingConclusion.Counts L.Γ L.sampling u v ρ ε := by
  obtain ⟨M,hM,rate⟩ := contact_order ep
  obtain ⟨A,H,L,param,analytic,G,image,germs⟩ := AnalyticPolarRealization.realization M hM
  obtain ⟨r,rp,l,lp,b,_,bounds⟩ :=
    AnalyticShrinkingArcs.helical_mass_bounds L G.γ G.smooth germs
  have common := AnalyticShrinkingCount.from_germs G ep es rate
    (AnalyticShrinkingPiercing.phase_balls G (by omega)) L.sampling
    (image.symm ▸ L.supported) ⟨r,rp,l,lp,b,bounds⟩
  have gp := AnalyticShrinkingGeneralPosition.all_prefixes L analytic G.γ _ (G.smooth 0)
    G.jets hM (germs 0)
  refine ⟨L,analytic,L.connected,?_,gp,image ▸ common⟩
  intro j
  rw [param]
  exact AnalyticPolarHarmonics.coordinates_finite A H j

end Crossings.QuarticCurveTheorem
