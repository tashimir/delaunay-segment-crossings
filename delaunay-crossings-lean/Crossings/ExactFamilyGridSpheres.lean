-- From the exact family's uniform circumsphere to the intervals used for random sites.
import Crossings.ExactFamilyChartsGeometry
import Crossings.CurvePhaseGrid

noncomputable section
namespace Crossings.ExactFamilyGridSpheres
open Set Metric Filter Real Function CircleGeometry CurveSimultaneousTiltScale SupportSlopes
open CurveSimultaneousContactBalls ExactFamilyCharts
open scoped Topology

def Marked (H : Family) (Γ : Set Space) (t r f g D h : ℝ) : Prop :=
  let a := H.plus t
  let b := H.minus r
  let c := H.front f
  let z := H.front g
  AffineIndependent ℝ (![a,b,c,z] : Fin 4→Space) ∧
    ∃ o : Space, ∃ R>(0:ℝ), ({a,b,c,z}:Set Space)⊆sphere o R ∧
      Γ ∩ closedBall o R ⊆ ExactFamilyEnclosure.allowed H t D h f g

theorem shifted_balls {g : Charts} (h : Hyp g) (p : Bool) {a : ℝ} (ha : a∈g.T) :
    PhaseBalls g.Γ (fun u => g.rear p (a+u)) (fun u => g.rear (!p) (a+u)) (fun u => g.front (a+u)) := by
  have ja := h.time_chart ha
  have at0 : a+0=a := add_zero a
  have sh (f : ℝ→Space) (c : ContinuousAt f a) : ContinuousAt (fun u => f (a+u)) 0 := by
    exact c.comp_of_eq (continuousAt_const.add continuousAt_id) at0
  have same (i : Bool) :
      ‖(g.rear i a-g.front a)-(g.c a-g.front a)‖=‖g.c a-g.front a‖ := by
    have zf := h.factorF a ha a ja
    have zr := h.factorR i a ha a ja
    rw [g.poweq] at zf zr
    simp only [sub_self,zero_pow (by decide : 4≠0),zero_pow (by decide : 2≠0),mul_zero] at zf zr
    have ns := (sq_eq_sq₀ (norm_nonneg (g.rear i a-g.c a)) (norm_nonneg (g.front a-g.c a))).mp (by linarith)
    rw [show g.rear i a-g.front a-(g.c a-g.front a)=g.rear i a-g.c a by abel,ns,norm_sub_rev]
  have dd := h.distinct _ ha
  have rel := h.directions.2 a ha
  have rt : intrinsicInterior ℝ (convexHull ℝ ({g.front a,g.rear p a,g.rear (!p) a}:Set Space)) ⊆ interior (convexHull ℝ g.Γ) := by
    cases p
    · simpa only [Bool.not_false,Set.pair_comm (g.rear true a) (g.rear false a)] using rel
    · exact rel
  apply balls_of_circle _ _ _ (sh _ (h.rear_smooth _ _ ja).continuousAt)
    (sh _ (h.rear_smooth _ _ ja).continuousAt) (sh _ (h.front_smooth _ (h.chart_ext ja)).continuousAt)
    (q:=g.c a-g.front a)
  all_goals simp only [at0]
  · cases p <;> first | exact dd.1 | exact dd.2.1
  · cases p <;> first | exact dd.1 | exact dd.2.1
  · cases p <;> first | exact dd.2.2 | exact dd.2.2.symm
  · exact same _
  · exact same _
  · exact rt

theorem sampled_spheres {H : Family} {Φ : ℝ→Plane Space} {Γ : Set Space} {K : Set ℝ}
    (hyp : ExactFamilyEnclosure.Localized H Φ Γ K) :
    ∃ D₀>0, ∃ c₂ c₃ : ℝ, c₂<c₃ ∧ ∀ L : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, ∀ t∈CurvePhaseGrid.plus L n j, ∀ r∈CurvePhaseGrid.minus L n j,
      ∀ f∈CurvePhaseGrid.front c₂ c₃ L n j, ∀ g∈CurvePhaseGrid.front c₂ c₃ L n j,
      f<g → ∀ a : ℝ, a+t∈K → Marked H Γ (a+t) (a+r) (a+f) (a+g) D₀ (1/n) := by
  obtain ⟨ξ,hξ,ζ,gap,D,hD,ω,hω,cert⟩ := hyp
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
  · simpa only [eqf,h3] using loc

end Crossings.ExactFamilyGridSpheres
