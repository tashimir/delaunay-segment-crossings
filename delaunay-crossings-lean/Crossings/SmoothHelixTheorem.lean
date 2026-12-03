-- The connected smooth example with a fixed interval of exact quartic and quadratic contacts.
import Crossings.SmoothCircleChartLength
import Crossings.SmoothHelixRealization
import Crossings.HelixGlobal
import Crossings.HelixSphereTrace
import Crossings.HelixChartSeparation

noncomputable section
namespace Crossings.SmoothHelixTheorem
open Set Function Filter Metric MeasureTheory Real CircleGeometry SmoothCircleLength
open HelicalAngularCharts ExactFamilyCharts ExactFamilyConclusion
open scoped ContDiff Topology

theorem exact_loop : ∃ (L : Loop), IsConnected L.Γ ∧ ∃ T : ℝ,
    Pairwise (fun i j : Fin 3 => Disjoint (helix i '' Icc (-T) (T+T)) (helix j '' Icc (-T) (T+T))) ∧
    Nonempty (Hyp (HelixGlobal.charts L.Γ T T)) ∧
    ExactFamilyTheorem.Density (HelixGlobal.charts L.Γ T T) L.sampling L.length 1 1 := by
  obtain ⟨γ,per,sm,vel,emb,arcs,outside⟩ := SmoothHelixRealization.realization
  let L : Loop := ⟨γ,sm,vel,per,emb⟩
  let θ (i : Fin 3) (x : ℝ) := HelicalPolarCharts.offset i + angle i x
  have hs (i : Fin 3) : ContDiffAt ℝ ∞ (θ i) 0 :=
    contDiffAt_const.add (HelicalPolarCharts.angle_smooth i)
  have dp (i : Fin 3) : 0<deriv (θ i) 0 := by
    have h : HasDerivAt (θ i) (√2/2) 0 := (angle_derivative i).const_add _
    rw [h.deriv]
    positivity
  have mark (i : Fin 3) : θ i 0∈Ioo (-π) (-π+2*π) := by
    simp only [θ,HelicalPolarCharts.angle_zero,add_zero]
    rw [show -π+2*π=π by ring]
    exact HelicalPolarCharts.offset_mem i
  have germs (i : Fin 3) : (L.curve ∘ θ i) =ᶠ[𝓝 0] helix i := arcs i
  choose w wp law using fun i => SmoothCircleChartLength.germ_window L (helix i) (θ i)
    (hs i) (dp i) (mark i) (germs i)
  let bound := min (w 0) (min (w 1) (w 2))
  have bp : 0<bound := lt_min (wp 0) (lt_min (wp 1) (wp 2))
  have bw (i : Fin 3) : bound≤w i := by fin_cases i <;> simp [bound]
  have sites (i : Fin 3) : ∀ᶠ u in 𝓝 (0:ℝ), helix i u∈L.Γ := by
    filter_upwards [germs i] with u hu
    exact ⟨(θ i u:Angle),hu⟩
  let : ChartedSpace ℝ L.Γ := SmoothCircleChartLength.manifold L
  have exterior : ∀ x∈L.Γ, (∀ i : Fin 3, x ≠ helix i 0) → 2 < ‖x-HelicalContact.center 0‖ := by
    rw [← L.range_curve]
    exact outside
  obtain ⟨T,hT,hh⟩ := HelixGlobal.exists_charts L.compact sites exterior (min bound (1/4)) (lt_min bp (by norm_num))
  have prob (i : Fin 3) := law i T (hT.trans_le ((min_le_left ..).trans (bw i)))
  exact ⟨L, L.connected, T, HelixChartSeparation.pairwise (hT.trans_le (min_le_right ..)),
    hh, prob 0, fun p => prob (HelixGlobal.rearIndex p)⟩

theorem corollary_5_2 : ∃ L : Loop, IsConnected L.Γ ∧
    (∃ T>0, ∀ t∈Icc (0:ℝ) T, Disjoint (ball (HelicalContact.center t) 2) L.Γ ∧
      sphere (HelicalContact.center t) 2 ∩ L.Γ = range (fun i : Fin 3 => helix i t)) ∧
    ∃ u v : Space, ∃ ρ>0,
    closure (ball u ρ)⊆interior (convexHull ℝ L.Γ) ∧
    closure (ball v ρ)⊆interior (convexHull ℝ L.Γ) ∧
    Disjoint (closure (ball u ρ)) (closure (ball v ρ)) ∧ Counts L.Γ L.sampling u v ρ := by
  obtain ⟨L,conn,T,_,⟨h⟩,law⟩ := exact_loop
  obtain ⟨u,v,ρ,hr,hu,hv,disj,counts⟩ := ExactFamilyTheorem.proposition_D_2 h
    (fun p t _ => HelixGlobal.helix_regular (HelixGlobal.rearIndex p) t)
  exact ⟨L,conn,⟨T,h.Tpos,HelixSphereTrace.support h⟩,u,v,ρ,hr,hu,hv,disj,counts L.sampling L.supported L.length 1 1
    L.length_pos zero_lt_one le_rfl law⟩

end Crossings.SmoothHelixTheorem
