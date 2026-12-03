-- A genuine zero of the tilted four-site power in an exact contact family.
import Crossings.CurveSimultaneousTiltScale
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace Crossings.CurveSimultaneousTiltRoot

open Set Filter Metric Topology Crossings.CircleGeometry Crossings.CurveSimultaneousTilt
open Crossings.CurveSimultaneousTiltScale Crossings.CurveQuartet Crossings.SupportSlopes
open scoped InnerProductSpace

structure PowerOn (H : Family) (P : ℝ → Space → ℝ) (J : Set ℝ) : Prop where
  time : ∀ z, ContinuousOn (fun τ => P τ z) J
  plus : ∀ u∈J, ∀ τ∈J, P τ (H.plus u)=H.ap (u,τ)*(u-τ)^2
  minus : ∀ u∈J, ∀ τ∈J, P τ (H.minus u)=H.am (u,τ)*(u-τ)^2
  front : ∀ u∈J, ∀ τ∈J, P τ (H.front u)=H.af (u,τ)*(u-τ)^4
  slope : ∀ u∈J, ∀ τ∈J, HasDerivAt (fun z => P τ (H.front z)) (H.sf (u,τ)*(u-τ)^3) u
  velocity : ∀ u∈J, HasDerivAt H.front (H.velocity u) u

def correction (H : Family) (P : ℝ → Space → ℝ) (t e F w k : ℝ) : Plane Space :=
  let τ := t+k*w^3
  let a := H.plus t
  let b := H.minus (t+e*w^3)
  let c := H.front (t+F*w^2)
  interpolant c (a-c) (b-c) (P τ a) (P τ b) (P τ c)

def corrected (H : Family) (P : ℝ → Space → ℝ) (t e F w k u : ℝ) : ℝ :=
  (P (t+k*w^3) (H.front u) - (correction H P t e F w k).eval (H.front u))/(w^3)^2

theorem value_at (F x y z : Space) (p m f : ℝ) :
    (interpolant F x y p m f).eval z =
    f + (p-f)*firstCoeff x y (z-F)+(m-f)*secondCoeff x y (z-F) := by
  have he := grad_value F x y (z-F) p m f
  rw [inner_sub_right] at he
  change ⟪(interpolant F x y p m f).grad,z⟫_ℝ + (f-⟪(interpolant F x y p m f).grad,F⟫_ℝ)=_
  linarith

private theorem parameter_continuous {H : Family} {P : ℝ → Space → ℝ} {J : Set ℝ}
    (pow : PowerOn H P J) (t e F w u : ℝ)
    (phase : ∀ k∈Icc 0 e, t+k*w^3∈J) :
    ContinuousOn (fun k => corrected H P t e F w k u) (Icc 0 e) := by
  have h (z) : ContinuousOn (fun k => P (t+k*w^3) z) (Icc 0 e) :=
    (pow.time z).comp (by fun_prop) phase
  simp only [corrected,correction,value_at]
  exact ((h _).sub (((h _).add (((h _).sub (h _)).mul continuousOn_const)).add
    (((h _).sub (h _)).mul continuousOn_const))).div_const _

theorem window_inside {I J : Set ℝ} (comp : IsCompact I) (sub : I ⊆ interior J) {ξ₂ : ℝ}
    (hξ : 0<ξ₂) : ∃ ω > (0:ℝ), ∀ t∈I, ∀ w∈Ioo (0:ℝ) ω,
      (∀ k∈Icc (0:ℝ) 2, t+k*w^3∈J) ∧ (∀ u∈Icc (0:ℝ) ξ₂, t+u*w^2∈J) := by
  obtain ⟨δ,hδ,thick⟩ := comp.exists_thickening_subset_open isOpen_interior sub
  let ω := min 1 (δ/(3+ξ₂))
  refine ⟨ω,lt_min zero_lt_one (by positivity),?_⟩
  intro t ht w hw
  have w1 := hw.2.trans_le (min_le_left ..)
  have bound := (lt_div_iff₀ (show 0<3+ξ₂ by positivity)).mp (hw.2.trans_le (min_le_right ..))
  have enter {z : ℝ} (hz : 0≤z) (small : z<δ) : t+z∈J := by
    apply interior_subset (thick (mem_thickening_iff.mpr ⟨t,ht,?_⟩))
    simpa [Real.dist_eq,abs_of_nonneg hz] using small
  have p2 : w^2≤w := by simpa using pow_le_pow_of_le_one hw.1.le w1.le (show (1:ℕ)≤2 by decide)
  have p3 : w^3≤w := by simpa using pow_le_pow_of_le_one hw.1.le w1.le (show (1:ℕ)≤3 by decide)
  constructor
  · intro k hk
    apply enter (mul_nonneg hk.1 (pow_nonneg hw.1.le _))
    have b := mul_le_mul hk.2 p3 (pow_nonneg hw.1.le 3) (by norm_num)
    nlinarith [mul_nonneg hw.1.le hξ.le]
  · intro u hu
    apply enter (mul_nonneg hu.1 (pow_nonneg hw.1.le _))
    have b := mul_le_mul hu.2 p2 (pow_nonneg hw.1.le 2) hξ.le
    linarith [hw.1]

theorem uniform_root (H : Family) (P : ℝ → Space → ℝ) {I J : Set ℝ}
    (comp : IsCompact I) (ne : I.Nonempty) (sub : I ⊆ interior J) (data : PowerOn H P J)
    (reg : ∀ t∈I, Regular H t)
    (ind : ∀ t∈I, LinearIndependent ℝ ![H.plus t-H.front t,H.minus t-H.front t])
    (sgn : ∀ t∈I, 0<Dplus (reference H t) ∧ Dminus (reference H t)<0 ∧ 0≤H.af (t,t)) :
    ∃ ξ₂ > (0:ℝ), ∃ ω > (0:ℝ), ∀ t∈I, ∀ e∈Icc (1:ℝ) 2, ∀ w∈Ioo (0:ℝ) ω,
      ∀ F∈Icc (0:ℝ) ξ₂, ∀ G∈Icc (0:ℝ) ξ₂, F<G →
        let g := t+G*w^2
        0<corrected H P t e F w 0 g ∧ corrected H P t e F w e g<0 ∧
          ∃ k∈Ioo 0 e, corrected H P t e F w k g=0 := by
  obtain ⟨ξ₂,hξ,ω₁,h₁,sg⟩ := uniform_physical_signs H comp ne reg ind sgn
  obtain ⟨ω₂,h₂,allJ⟩ := window_inside comp sub hξ
  refine ⟨ξ₂,hξ,min ω₁ ω₂,lt_min h₁ h₂,?_⟩
  intro t ht e he w hw F hF G hG fg
  let f := t+F*w^2
  let g := t+G*w^2
  have ww : 0<w^2 := sq_pos_of_pos hw.1
  have hfg : f<g := by dsimp [f,g]; linarith [mul_lt_mul_of_pos_right fg ww]
  obtain ⟨rearJ,frontJ⟩ := allJ _ ht _ ⟨hw.1,hw.2.trans_le (min_le_right ..)⟩
  have tauJ (k) (hk : k∈Icc 0 e) := rearJ k ⟨hk.1,hk.2.trans he.2⟩
  have epos : 0<e := lt_of_lt_of_le zero_lt_one he.1
  have k₀ : (0:ℝ)∈Icc 0 e := left_mem_Icc.mpr epos.le
  have ke : e∈Icc 0 e := right_mem_Icc.mpr epos.le
  have derivs (side : Bool) (u : ℝ) (hu : u∈Icc f g) :
      let k := if side then e else 0
      HasDerivAt (corrected H P t e F w k)
        (slope (normalized H side ((t,e,F,(u-t)/w^2),w))) u ∧
      (if side then slope (normalized H side ((t,e,F,(u-t)/w^2),w)) < 0
       else 0<slope (normalized H side ((t,e,F,(u-t)/w^2),w))) := by
    let U := (u-t)/w^2
    let k := if side then e else 0
    have Uin : U∈Icc (0:ℝ) ξ₂ := by
      have low := hu.1; have high := hu.2
      dsimp [f] at low; dsimp [g] at high
      exact ⟨(le_div_iff₀ ww).mpr (by nlinarith [mul_nonneg hF.1 ww.le]),
        (div_le_iff₀ ww).mpr (by nlinarith [mul_le_mul_of_nonneg_right hG.2 ww.le])⟩
    have ev : t+U*w^2=u := by dsimp [U]; rw [div_mul_cancel₀ _ ww.ne']; ring
    have hk : k∈Icc 0 e := by cases side <;> first | exact k₀ | exact ke
    have τJ := tauJ _ hk
    have atU := frontJ U Uin
    have hd := actual_derivative H (P (t+k*w^3)) t e F U w hw.1.ne' side
      (data.plus _ (interior_subset (sub ht)) _ τJ) (data.minus _ (tauJ e ke) _ τJ)
      (data.front _ (frontJ F hF) _ τJ) (data.slope _ atU _ τJ) (data.velocity _ atU)
    change HasDerivAt (corrected H P t e F w k) _ (t+U*w^2) at hd
    have both := sg t ht e he F hF U Uin w (by rw [abs_of_pos hw.1]; exact hw.2.trans_le (min_le_left ..))
    rw [ev] at hd
    refine ⟨hd,?_⟩
    cases side <;> first | exact both.1 | exact both.2
  apply tilt_root (Q:=corrected H P t e F w) (f:=f) (g:=g) epos hfg
  · intro k _
    simp [corrected,correction,interpolant,Plane.eval,f]
  · exact parameter_continuous data _ _ _ _ _ tauJ
  · exact fun u hu => (derivs false u hu).1.continuousAt.continuousWithinAt
  · exact fun u hu => (derivs true u hu).1.continuousAt.continuousWithinAt
  · intro u hu
    have ⟨d,positive⟩ := derivs false u ⟨hu.1.le,hu.2.le⟩
    exact d.deriv.symm ▸ positive
  · intro u hu
    have ⟨d,negative⟩ := derivs true u ⟨hu.1.le,hu.2.le⟩
    exact d.deriv.symm ▸ negative

end Crossings.CurveSimultaneousTiltRoot
