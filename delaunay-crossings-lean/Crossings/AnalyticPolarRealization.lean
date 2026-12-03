-- A single closed analytic polar graph realizes the prescribed finite helical jets.
import Crossings.AnalyticPolarLocalGuards
import Crossings.AnalyticPolarLift
import Crossings.AnalyticQuartetLoop

noncomputable section
namespace Crossings.AnalyticPolarRealization
open Set Filter Real CircleGeometry HelicalAngularCharts HelicalPolarCharts HelicalContact
open AnalyticHermite AnalyticPolarPhysical AnalyticPolarInterpolation AnalyticQuartetGuards
open SmoothHelixAssembly SmoothCircleLength
open scoped ContDiff Topology

theorem realization (M : ℕ) (hM : 4≤M) :
    ∃ A H : Poly, ∃ L : Loop,
      L.curve=AnalyticPolarPhysical.curve (evalP A) (evalP H) ∧ AnalyticOnNhd ℝ L.curve univ ∧
      ∃ G : Germs M, G.Γ=L.Γ ∧ ∀ i,
        L.curve ∘ (fun u => offset i+angle i u) =ᶠ[𝓝 (0:ℝ)] G.γ i := by
  choose φ sm phase using AnalyticPolarJets.smooth_phase
  obtain ⟨A,H,fields⟩ := scalar_pair M φ phase
  obtain ⟨B,clear,lift⟩ := AnalyticPolarLift.raise_radius M A H
    (AnalyticPolarLocalGuards.neighborhood hM A H φ sm phase fields)
  let c := AnalyticPolarPhysical.curve (evalP B) (evalP H)
  have an : ContDiff ℝ ω c := curve_analytic (evalP_smooth _) (evalP_smooth _)
  obtain ⟨regular,embed⟩ := geometry (evalP_smooth B) (evalP_smooth H) (fun q hq => (clear q hq).1)
  let L : Loop := ⟨c, an.of_le (by simp), regular, periodic _ _, embed⟩
  let γ (i : Fin 3) (u : ℝ) := c (φ i u)
  have gS (i) : ContDiff ℝ ∞ (γ i) := (an.of_le (by simp)).comp (sm i)
  have jets : AnalyticBandJets.Matches M γ := AnalyticPolarLocalGuards.adjust_jets A H B φ sm phase fields lift
  have gc (i : Fin 3) : L.curve ∘ (fun u => offset i+angle i u) =ᶠ[𝓝 (0:ℝ)] γ i := by
    filter_upwards [phase i] with u hu
    exact congrArg c hu.symm
  have exterior (x : Space) (hx : x∈L.Γ) (notMark : ∀ i, x≠γ i 0) : 0<power 0 x := by
    obtain ⟨α,rfl⟩ := hx
    induction α using Angle.induction_on with | _ t =>
      change 0<power 0 (site (dir t) (evalP B (dir t)) (evalP H (dir t)))
      rw [site_power (dir_unit t)]
      apply sub_pos.mpr
      apply (clear _ (dir_unit t)).2
      rintro ⟨i,hi⟩
      have same : dir t=frame (φ i) 0 := hi.symm.trans (AnalyticPolarLocalGuards.frame_zero i (phase i)).symm
      apply notMark i
      change site (dir t) (evalP B (dir t)) (evalP H (dir t)) =
        site (frame (φ i) 0) (evalP B (frame (φ i) 0)) (evalP H (frame (φ i) 0))
      rw [same]
  let G := AnalyticQuartetLoop.of_local_charts L γ (fun i u => offset i + angle i u)
    (by omega) gS jets gc exterior
  exact ⟨B,H,L,rfl,an.analyticOnNhd,G,rfl,gc⟩

end Crossings.AnalyticPolarRealization
