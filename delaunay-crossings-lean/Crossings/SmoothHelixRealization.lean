-- One smooth embedded circle in physical space with the three prescribed screw germs.
import Crossings.SmoothHelixAssemblyGerms
import Crossings.HelicalPolarCharts

noncomputable section
namespace Crossings.SmoothHelixRealization
open Set Function Filter CircleGeometry Topology Real HelicalAngularCharts HelicalPolarCharts
open scoped ContDiff

theorem realization :
    ∃ (γ : ℝ → Space) (hper : Periodic γ (2*π)),
      ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧
      IsClosedEmbedding (hper.lift : Real.Angle → Space) ∧
      (∀ i : Fin 3, ∀ᶠ u in 𝓝 0, γ (offset i+angle i u)=helix i u) ∧
      (∀ x∈range γ, (∀ i : Fin 3, x≠helix i 0) → 2<‖x-HelicalContact.center 0‖) := by
  apply SmoothHelixAssembly.assemble_from_germs pole_injective radius slope
    (fun i u => offset i+angle i u) helix fields_smooth radius_pole radius_strict
  · intro i
    have e : direction i =ᶠ[𝓝 0] (fun u => SmoothHelixAssembly.dir (offset i+angle i u)) := direction_eq i
    exact e.eq_of_nhds.symm.trans (direction_zero i)
  · intro i
    have cp : Tendsto (direction i) (𝓝 0) (𝓝 (pole i)) :=
      direction_zero i ▸ (direction_continuousAt i).tendsto
    exact cp.congr' (direction_eq i)
  · intro i
    filter_upwards [direction_eq i,realize_helix i] with u eq he
    change point (cos _,sin _) _ _=_
    simp only [eq] at he
    exact he

end Crossings.SmoothHelixRealization
