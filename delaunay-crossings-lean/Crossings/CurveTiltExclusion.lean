-- Exterior and rear exclusion for the physically corrected sphere on the analytic link.
import Crossings.CurveQuartetSphere
import Crossings.AnalyticLinkExterior

noncomputable section
namespace Crossings.CurveTiltExclusion

open Set Metric SupportSlopes SphereSupport CircleGeometry CurveQuartet
open AnalyticLinkProjection AnalyticLinkContactFamily AnalyticLinkExterior AnalyticLinkHeights
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def correctedPlane (P L : Plane E) : Plane E := ⟨P.grad+L.grad,P.intercept+L.intercept⟩

theorem corrected_gap (P L : Plane E) (x : E) :
    gap height (correctedPlane P L) x = gap height P x-L.eval x := by
  simp only [gap,Plane.eval,correctedPlane,inner_add_left]
  ring

theorem inside_iff {P : Plane E} {z : E} (through : gap height P z=0) (x : E) :
    x∈closedBall (center P) (dist z (center P)) ↔ gap height P x≤0 := by
  rw [mem_closedBall,dist_eq_norm,dist_eq_norm,←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [gap_eq_power_of_plane] at through ⊢
  constructor <;> intro h <;> linarith

def rearPoint (side : Bool) (u : ℝ) : Space := if side then rho u else rho (u+phase)

def tilted (τ : ℝ) (L : Plane Space) : Plane Space :=
  correctedPlane (powerPlane (ballCenter τ) ((ballRadius τ)^2)) L

theorem tilted_gap (τ : ℝ) (L : Plane Space) (x : Space) :
    gap height (tilted τ L) x=ballPower τ x-L.eval x := by
  rw [tilted,corrected_gap,gap_eq_power]
  rfl

theorem analytic_link (C : ℝ) (hC : 0≤C) :
    ∃ D>0, ∃ η>0, ∀ t h k : ℝ, h∈Ioo 0 η → k∈Icc (0:ℝ) 2 → t+k*h∈Icc (0:ℝ) 1 →
      ∀ L : Plane Space, (∀ x∈link, L.eval x≤C*h^2) →
      ∀ z : Space, gap height (tilted (t+k*h) L) z=0 →
      let P := tilted (t+k*h) L
      let B := closedBall (center P) (dist z (center P))
      Disjoint B (link \ interiors) ∧
        ∀ side u, u∈Icc (-(1/10:ℝ)) (11/10) → rearPoint side u∈B → |u-t|≤D*h := by
  obtain ⟨p,hp,_,pu⟩ := AnalyticLinkContactFamily.uniform 1
  obtain ⟨m,hm,_,mu⟩ := AnalyticLinkContactFamily.uniform 2
  obtain ⟨b,hb,ex⟩ := uniform_margin
  let a := min p m
  have ha : 0<a := lt_min hp hm
  let R := Real.sqrt (C/a)
  have hR : 0≤R := Real.sqrt_nonneg _
  have bound : C≤a*R^2 := by
    rw [show R^2=C/a from Real.sq_sqrt (div_nonneg hC ha.le)]
    apply le_of_eq
    field_simp
  let η := min 1 (b/(C+1))
  refine ⟨R+2,by linarith,η,lt_min zero_lt_one (by positivity),?_⟩
  intro t h k hh hk ht L error z zero
  dsimp only
  have h1 : h<1 := hh.2.trans_le (min_le_left ..)
  have hsmall : C*h^2<b := by
    have x := (lt_div_iff₀ (by linarith : 0<C+1)).mp (hh.2.trans_le (min_le_right ..))
    have sq : h^2≤h := by nlinarith [mul_nonneg hh.1.le (sub_nonneg.mpr h1.le)]
    nlinarith [mul_le_mul_of_nonneg_left sq hC]
  constructor
  · apply Set.disjoint_left.mpr
    intro x inside ext
    have nonpos := (inside_iff zero x).mp inside
    rw [tilted_gap] at nonpos
    linarith [ex _ ht x ext,error x ext.1]
  · intro side u hu inside
    have inn := (inside_iff zero _).mp inside
    rw [tilted_gap] at inn
    have rIn : (t+k*h,u)∈rectangle := ⟨ht,hu⟩
    have lo : a*(u-(t+k*h))^2 ≤ ballPower (t+k*h) (rearPoint side u) := by
      obtain ⟨_,pp,mm⟩ := powers_on_arcs (t:=t+k*h) (u:=u) ht
      cases side
      · change a*_ ≤ ballPower _ (rho (u+phase))
        rw [mm]
        exact mul_le_mul_of_nonneg_right ((min_le_right p m).trans (mu _ rIn).1) (sq_nonneg _)
      · change a*_ ≤ ballPower _ (rho u)
        rw [pp]
        exact mul_le_mul_of_nonneg_right ((min_le_left p m).trans (pu _ rIn).1) (sq_nonneg _)
    have mem : rearPoint side u∈link := by
      cases side <;> exact Or.inr (mem_range_self _)
    apply rear_guard ha hR hh.1 bound (τ:=t+k*h) (q:=ballPower (t+k*h) (rearPoint side u)-L.eval (rearPoint side u))
    · rw [add_sub_cancel_left,abs_of_nonneg (mul_nonneg hk.1 hh.1.le)]
      exact mul_le_mul_of_nonneg_right hk.2 hh.1.le
    · linarith [error _ mem]
    · exact inn

end Crossings.CurveTiltExclusion
