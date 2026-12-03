-- Uniformly pierced tetrahedra near the three contacts of the analytic curve.
import Crossings.AnalyticQuartetGuards
import Crossings.AnalyticCurveFrontPosition
import Crossings.CurveSimultaneousContactBalls

noncomputable section
namespace Crossings.AnalyticShrinkingPiercing
open Set Filter Real Metric CircleGeometry HelicalAngularCharts HelicalContact AnalyticQuartetGuards
open scoped Topology ContDiff InnerProductSpace Pointwise

private def normal : Space := WithLp.toLp 2 ![0,1,-1]
private theorem scalar (v : Space) : ⟪normal,v⟫_ℝ = v 1-v 2 := by
  simp [normal,PiLp.inner_apply,Fin.sum_univ_three,sub_eq_add_neg]

private theorem at_zero {M : ℕ} (G : Germs M) (i : Fin 3) : G.γ i 0 = helix i 0 := by
  ext a
  simpa using G.jets i 0 (Nat.zero_le _) a

private theorem both_sides {M : ℕ} (G : Germs M) (hM : 3≤M) {W : Set ℝ} (hW : W∈𝓝 0) :
    (∃ u∈W, 0 < ⟪normal,G.γ 0 u-G.γ 0 0⟫_ℝ) ∧
    (∃ u∈W, ⟪normal,G.γ 0 u-G.γ 0 0⟫_ℝ < 0) := by
  let y (i : Fin 3) (u : ℝ) := G.γ 0 u i
  have sm (i : Fin 3) : ContDiff ℝ ∞ (y i) := ((contDiff_piLp 2).1 (G.smooth 0)) i
  have coord (j : ℕ) (hj : j≤3) (i : Fin 3) : iteratedDeriv j (y i) 0 = AnalyticCurveFrontPosition.jet j i := by
    exact (G.jets 0 j (hj.trans hM) i).trans (AnalyticCurveFrontPosition.reference_jet j (by omega) i)
  have jets (j : ℕ) (hj : j≤3) : iteratedDeriv j (fun u => y 1 u-y 2 u) 0 =
      AnalyticCurveFrontPosition.jet j 1-AnalyticCurveFrontPosition.jet j 2 := by
    rw [iteratedDeriv_fun_sub ((sm 1).of_le (by simp)).contDiffAt ((sm 2).of_le (by simp)).contDiffAt,
      coord j hj,coord j hj]
  have zero (j : ℕ) (hj : j<3) : iteratedDeriv j (fun u => y 1 u-y 2 u) 0=0 := by
    rw [jets j hj.le]
    interval_cases j <;> norm_num [AnalyticCurveFrontPosition.jet]
  have third : iteratedDeriv 3 (fun u => y 1 u-y 2 u) 0≠0 := by
    rw [jets 3 le_rfl]
    norm_num [AnalyticCurveFrontPosition.jet]
  have identity (u : ℝ) : ⟪normal,G.γ 0 u-G.γ 0 0⟫_ℝ = y 1 u-y 2 u := by
    rw [inner_sub_right,scalar,scalar,at_zero]
    simp [helix,base,screw,y]
  simp_rw [identity]
  exact cubic_crosses isOpen_univ convex_univ (mem_univ (0:ℝ)) (((sm 1).sub (sm 2)).of_le (by simp)).contDiffOn zero third hW

private theorem contact_values (i : Fin 3) : power 0 (helix i 0)=0 := by
  fin_cases i
  · simpa [front] using HelixGlobal.helix_power_front 0 0
  · simpa [rear,HelixGlobal.rearIndex] using HelixGlobal.helix_power_rear true 0 0
  · simpa [rear,HelixGlobal.rearIndex] using HelixGlobal.helix_power_rear false 0 0

theorem phase_balls {M : ℕ} (G : Germs M) (hM : 3≤M) :
    CurveSimultaneousContactBalls.PhaseBalls G.Γ (G.γ 1) (G.γ 2) (G.γ 0) := by
  let F := G.γ 0 0
  let P := G.γ 1 0
  let N := G.γ 2 0
  let q := center 0-F
  have idn (i : Fin 3) : ⟪normal,G.γ i 0⟫_ℝ=0 := by
    rw [scalar,at_zero]
    fin_cases i <;> simp [helix,base,screw]
  have distEq (i : Fin 3) : ‖G.γ i 0-center 0‖=2 := by
    have z := contact_values i
    rw [←at_zero G i] at z
    unfold power at z
    nlinarith [norm_nonneg (G.γ i 0-center 0)]
  have rad (i : Fin 3) : ‖(G.γ i 0-F)-q‖=‖q‖ := by
    rw [show (G.γ i 0-F)-q=G.γ i 0-center 0 by dsimp [q]; abel,distEq,norm_sub_rev]
    exact (distEq 0).symm
  have inj : Function.Injective (fun i => G.γ i 0) := by
    intro i j h
    apply distinct_directions
    simpa only [←at_zero G i,←at_zero G j] using congrArg projected h
  have hp := inj.ne (by decide : (1:Fin 3)≠0)
  have hn := inj.ne (by decide : (2:Fin 3)≠0)
  have hpn := inj.ne (by decide : (1:Fin 3)≠2)
  obtain ⟨r,rp,charts⟩ := G.charts
  have mark (i : Fin 3) : G.γ i 0∈G.Γ := (charts i).1 (show (0:ℝ)∈Ioo (-r) r from ⟨by linarith,rp⟩)
  obtain ⟨⟨u,hu,above⟩,⟨v,hv,below⟩⟩ := both_sides G hM (Ioo_mem_nhds (neg_lt_zero.mpr rp) rp)
  have shifted (p : Space) (mem : p∈G.Γ) : p-F∈(-F)+ᵥG.Γ := ⟨p,mem,by simp [sub_eq_add_neg,add_comm]⟩
  have origin := shifted F (mark 0)
  rw [sub_self] at origin
  apply CurveSimultaneousContactBalls.balls_of_circle _ _ _ (G.smooth 1).continuous.continuousAt
    (G.smooth 2).continuous.continuousAt (G.smooth 0).continuous.continuousAt hp hn hpn (rad 1) (rad 2)
  intro x hx
  obtain ⟨a,b,ha,hb,hab,eq⟩ := triangle_positive_weights hx
  have nn : normal≠0 := by
    intro h
    have eqv := congrArg (fun z : Space => z 1) h
    norm_num [normal] at eqv
  have inHull := contact_triangle_interior (c:=q) nn (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hn)
    (sub_left_injective.ne hpn) (rad 1) (rad 2)
    (by rw [inner_sub_right,idn,idn,sub_self]) (by rw [inner_sub_right,idn,idn,sub_self])
    origin (shifted P (mark 1)) (shifted N (mark 2)) (shifted _ ((charts 0).1 hu))
    (shifted _ ((charts 0).1 hv)) above below ha hb hab
  rw [convexHull_vadd,interior_vadd] at inHull
  obtain ⟨z,hz,zeq⟩ := inHull
  change -F+z=a • (P-F)+b • (N-F) at zeq
  have xeq : x=z := by
    rw [eq]
    change F+a • (P-F)+b • (N-F)=z
    rw [add_assoc,←zeq]
    abel
  exact xeq ▸ hz

end Crossings.AnalyticShrinkingPiercing
