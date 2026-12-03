-- The interpolated angular graph has the required strict margin in all three contact charts.
import Crossings.AnalyticPolarInterpolation

noncomputable section
namespace Crossings.AnalyticPolarLocalGuards
open Set Filter Real CircleGeometry HelicalAngularCharts HelicalPolarCharts HelicalContact
open AnalyticPolarPhysical AnalyticPolarJets AnalyticHermite SmoothHelixAssembly AnalyticPolarInterpolation
open scoped Topology ContDiff

theorem frame_zero (i : Fin 3) {φ : ℝ→ℝ}
    (agree : φ =ᶠ[𝓝 (0:ℝ)] (fun u => offset i+angle i u)) :
    frame φ 0=HelicalPolarCharts.pole i := by
  have e : direction i =ᶠ[𝓝 0] fun u => dir (offset i+angle i u) := direction_eq i
  have h := e.eq_of_nhds
  rw [←direction_zero i]
  exact (show frame φ 0 = dir (offset i+angle i 0) from congrArg dir agree.eq_of_nhds).trans h.symm

theorem neighborhood {M : ℕ} (hm : 4≤M) (A H : Poly) (φ : Fin 3→ℝ→ℝ)
    (φs : ∀ i, ContDiff ℝ ∞ (φ i))
    (ag : ∀ i, φ i =ᶠ[𝓝 (0:ℝ)] (fun u => offset i+angle i u))
    (fields : ∀ i, Same M (fun u => evalP A (frame (φ i) u)) (cylRad i) ∧
       Same M (fun u => evalP H (frame (φ i) u)) (cylZ i)) :
    ∀ i, ∀ᶠ q in 𝓝 (HelicalPolarCharts.pole i), unit q →
      0<evalP A q ∧ (q≠HelicalPolarCharts.pole i → 4<(evalP A q)^2+(evalP H q)^2) := by
  let γ (i : Fin 3) (u : ℝ) := AnalyticPolarPhysical.curve (evalP A) (evalP H) (φ i u)
  have smooth (i : Fin 3) : ContDiff ℝ ∞ (γ i) :=
    ((curve_analytic (evalP_smooth _) (evalP_smooth _)).of_le (by simp)).comp (φs i)
  obtain ⟨r,rp,localPos⟩ := AnalyticQuartetExterior.punctured_arcs smooth
    (vector_jets A H φ φs ag fields) hm
  intro i
  have orig : evalP A (HelicalPolarCharts.pole i)=2 := by
    rw [←frame_zero i (ag i),←len_proj_zero i]
    exact (fields i).1 0 (Nat.zero_le _)
  have nearby : ∀ᶠ q in 𝓝 (HelicalPolarCharts.pole i), 0<evalP A q :=
    (evalP_smooth A).continuous.continuousAt.eventually
      (lt_mem_nhds (show 0<evalP A (HelicalPolarCharts.pole i) by rw [orig]; norm_num))
  have p := parameter_continuousAt i
  have tend : Tendsto (parameter i) (𝓝 (HelicalPolarCharts.pole i)) (𝓝 0) := by
    simpa only [parameter_zero] using p.tendsto
  filter_upwards [nearby,realize_local i,tend.eventually (ag i),tend.eventually (direction_eq i),
    tend.eventually (Ioo_mem_nhds (neg_lt_zero.mpr rp) rp)] with q hp recover changeP dq close
  intro uq
  refine ⟨hp,?_⟩
  intro ne
  let u := parameter i q
  have back : direction i u=q := (recover uq).1
  have nu : u≠0 := by intro hu; apply ne; rw [←back,hu,direction_zero]
  have dp : dir (φ i u)=q := by
    rw [changeP]
    exact dq.symm.trans back
  have powerPos := localPos i u nu (abs_le.mpr ⟨close.1.le,close.2.le⟩)
  change 0<power 0 (site (dir (φ i u)) (evalP A (dir (φ i u))) (evalP H (dir (φ i u)))) at powerPos
  rw [dp,site_power uq] at powerPos
  linarith

theorem adjust_jets {M : ℕ} (A H B : Poly) (φ : Fin 3→ℝ→ℝ) (φs : ∀ i, ContDiff ℝ ∞ (φ i))
    (ag : ∀ i, φ i =ᶠ[𝓝 (0:ℝ)] (fun u => offset i+angle i u))
    (fields : ∀ i, Same M (fun u => evalP A (frame (φ i) u)) (cylRad i) ∧
       Same M (fun u => evalP H (frame (φ i) u)) (cylZ i))
    (adjust : ∀ i, ∃ E : ℝ → ℝ, ContDiffAt ℝ ω E 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ),
      evalP B (dir (offset i+x))=evalP A (dir (offset i+x))+x^(M+1)*E x) :
    AnalyticBandJets.Matches M (fun i u => AnalyticPolarPhysical.curve (evalP B) (evalP H) (φ i u)) := by
  apply vector_jets B H φ φs ag
  intro i
  obtain ⟨E,sm,expansion⟩ := adjust i
  have ang : ContDiffAt ℝ ω (angle i) 0 := angle_smooth i
  have tend : Tendsto (angle i) (𝓝 0) (𝓝 0) := by simpa only [angle_zero] using ang.continuousAt.tendsto
  have same : Same M (fun u => evalP B (frame (φ i) u)) (fun u => evalP A (frame (φ i) u)) := by
    apply factor (gS:=(((evalP_smooth A).of_le (by simp)).comp (dir_smooth.comp (φs i))).contDiffAt)
      (aS:=ang.of_le (by simp)) (E:=E ∘ angle i) (eS:=?_) (az:=angle_zero i)
    · filter_upwards [ag i,tend.eventually expansion] with u eq ex
      simpa only [frame,eq,Function.comp_apply] using ex
    · apply ContDiffAt.comp _ _ (ang.of_le (by simp))
      rw [angle_zero]
      exact sm.of_le (by simp)
  exact ⟨fun j hj => (same j hj).trans ((fields i).1 j hj),(fields i).2⟩

end Crossings.AnalyticPolarLocalGuards
