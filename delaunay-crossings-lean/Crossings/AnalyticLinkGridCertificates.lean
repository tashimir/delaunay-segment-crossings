-- Contact balls and exact physical phases of the sampled quartet.
import Crossings.AnalyticLinkShiftedWindows
import Crossings.AnalyticLinkContactTriangle
import Crossings.AnalyticLinkEnclosure

noncomputable section
namespace Crossings.AnalyticLinkGridCertificates
open Set Metric Filter Real CircleGeometry AnalyticLinkStereography AnalyticLinkProjection
open AnalyticLinkArcCharts AnalyticLinkExterior AnalyticLinkContactFamily AnalyticLinkTilt
open AnalyticLinkShiftedWindows CurveSimultaneousContactBalls AnalyticLinkHeights
open AnalyticLinkCircles
open scoped Topology

theorem crossing_balls :
    PhaseBalls link (shifted (1/3) 1) (shifted (1/3) 2) (shifted (1/3) 0) := by
  let a : ℝ := 1/3
  have ht : a∈phases := by norm_num [a,phases]
  have hJ : a∈window := by norm_num [a,window,left,right]
  have c (i : Fin 3) : Continuous (shifted a i) := by
    fin_cases i
    · exact continuous_beta.comp (continuous_const.add continuous_id)
    · exact continuous_rho.comp (continuous_const.add continuous_id)
    · exact continuous_rho.comp ((continuous_const.add continuous_id).add continuous_const)
  have different (i j : Fin 3) (h : i≠j) : shifted a i 0≠shifted a j 0 := by
    simp only [shifted,add_zero]
    intro eq
    exact disjoint_left.mp (disjoint_charts h) ⟨a,hJ,eq⟩ ⟨a,hJ,rfl⟩
  have eqr (i : Fin 3) : ‖arcPoint i a-ballCenter a‖=ballRadius a := by
    have z := powers_on_arcs (u:=a) ht
    simp only [sub_self,zero_pow (by decide : 4≠0),zero_pow (by decide : 2≠0),mul_zero] at z
    have eq : ballPower a (arcPoint i a)=0 := by fin_cases i <;> first | exact z.1 | exact z.2.1 | exact z.2.2
    exact (sq_eq_sq₀ (norm_nonneg _) (radius_positive ht).le).mp (sub_eq_zero.mp eq)
  let q := ballCenter a-arcPoint 0 a
  have rad : ‖q‖=ballRadius a := (norm_sub_rev ..).trans (eqr 0)
  have dist (i : Fin 3) : ‖(shifted a i 0-shifted a 0 0)-q‖=‖q‖ := by
    simp only [shifted,add_zero]
    rw [rad]
    convert eqr i using 2
    dsimp [q]
    abel
  apply balls_of_circle _ _ _ (c 1).continuousAt (c 2).continuousAt (c 0).continuousAt
    (different _ _ (by decide)) (different _ _ (by decide)) (different _ _ (by decide)) (dist 1) (dist 2)
  simpa [shifted,arcPoint] using AnalyticLinkContactTriangle.contact_triangle ht

theorem sampled_spheres :
    ∃ D₀>0, ∃ c₂ c₃ : ℝ, c₂<c₃ ∧ ∀ L : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, ∀ t∈CurvePhaseGrid.plus L n j, ∀ r∈CurvePhaseGrid.minus L n j,
      ∀ f∈CurvePhaseGrid.front c₂ c₃ L n j, ∀ g∈CurvePhaseGrid.front c₂ c₃ L n j,
      f<g → ∀ a : ℝ, a+t∈band → Marked (a+t) (a+r) (a+f) (a+g) D₀ (1/n) := by
  obtain ⟨ξ,hξ,ζ,gap,D,hD,ω,hω,cert⟩ := AnalyticLinkEnclosure.guarded_sphere
  let c₂ := (2*ξ+ζ)/3
  let c₃ := (ξ+2*ζ)/3
  refine ⟨D,hD,c₂,c₃,by dsimp [c₂,c₃]; linarith,?_⟩
  intro L
  have front := CurvePhaseGrid.front_phases (L:=L) (c₁:=ξ) (c₂:=c₂) (c₃:=c₃) (c₄:=ζ)
    (by dsimp [c₂]; linarith) (by dsimp [c₃]; linarith)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0<(1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [front,lim.eventually_lt_const hω,eventually_ge_atTop 1] with n fr small hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let w := (n:ℝ)^(-(1/3:ℝ))
  have hw : 0<w := rpow_pos_of_pos hn' _
  have h2 : w^2=(n:ℝ)^(-(2/3:ℝ)) := by
    dsimp [w]
    rw [← rpow_natCast,←rpow_mul hn'.le]; norm_num
  have h3 : w^3=1/(n:ℝ) := by
    dsimp [w]
    rw [←rpow_natCast,←rpow_mul hn'.le]; norm_num [Real.rpow_neg hn'.le]
  intro j t ht r hr f hf g hg hfg a ha
  obtain ⟨e,he,er⟩ := CurvePhaseGrid.rear_phases (by omega) ht hr
  let coeff (x : ℝ) := (x-t)/w^2
  have param (x : ℝ) (hx : x∈CurvePhaseGrid.front c₂ c₃ L n j) : coeff x∈Icc ξ ζ := by
    obtain ⟨lo,hi⟩ := fr j t ht x hx
    rw [←h2] at lo hi
    exact ⟨(le_div_iff₀ (sq_pos_of_pos hw)).mpr (by linarith),
      (div_le_iff₀ (sq_pos_of_pos hw)).mpr (by linarith)⟩
  have order : coeff f<coeff g := div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hw)
  obtain ⟨ind,k,_,R,rpos,onS,loc⟩ := cert (a+t) ha e he w ⟨hw,small⟩
    (coeff f) (param f hf) (coeff g) (param g hg) order
  have eqr : (a+t)+e*w^3=a+r := by rw [h3,er,mul_one_div]; ring
  have eqf (x : ℝ) : (a+t)+coeff x*w^2=a+x := by
    dsimp [coeff]; rw [div_mul_cancel₀ _ (sq_pos_of_pos hw).ne']; ring
  rw [eqr,eqf,eqf] at ind
  unfold Marked
  refine ⟨ind,SphereSupport.center (CurveSimultaneousIncidence.tiltedPlane H Φ (a+t) e (coeff f) w k),R,rpos,?_,?_⟩
  · rwa [eqr,eqf,eqf] at onS
  · simpa only [AnalyticLinkEnclosure.allowed,eqf,h3] using loc

end Crossings.AnalyticLinkGridCertificates
