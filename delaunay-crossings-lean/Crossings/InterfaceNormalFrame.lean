-- The separating normal and the two affine supports of the physical sphere pencil.
import Crossings.InterfaceSecants

noncomputable section

namespace Crossings.InterfaceNormalFrame

open Set Filter Metric Crossings.Secant Crossings.BasePencil Crossings.BaseEndpoints
open Crossings.InterfaceSecants Crossings.SupportSlopes Crossings.SphereSupport
open Crossings.FiniteContacts Crossings.EndpointPower
open scoped Topology InnerProductSpace BigOperators

variable {δ r d : ℕ} {V : Set (Site d)}

def plane (c p ν : Site d) (a : ℝ) : Plane (Site d) :=
  let B := BaseEndpoints.sphere c p ν a
  powerPlane B.1 (B.2^2)

def axis (ν : Site d) (β : ℝ) : Site d →ₗ[ℝ] ℝ := β⁻¹ • (innerSL ℝ ν).toLinearMap

theorem axis_apply (ν w : Site d) (β : ℝ) : axis ν β w = ⟪ν,w⟫_ℝ / β := by
  change β⁻¹ * ⟪ν,w⟫_ℝ = _
  ring

theorem plane_grad (c p ν : Site d) (a b : ℝ) :
    (plane c p ν b).grad-(plane c p ν a).grad = (b-a) • ν := by
  change (2:ℝ) • (c+(b/2) • ν) - 2 • (c+(a/2) • ν) = _
  simp only [smul_add,smul_smul]
  module

theorem plane_difference (c p ν y : Site d) (a b : ℝ) :
    (plane c p ν b).eval y - (plane c p ν a).eval y = (b-a)*⟪ν,y-p⟫_ℝ := by
  have h (k : ℝ) : height y-(plane c p ν k).eval y = power c p ν k y :=
    gap_eq_power _ _ _
  linarith only [h a,h b,power_increment c p ν y a b]

theorem normal_of_common_sites (e : Charts δ r V) (z : Parameters δ r) (c ν : Site d)
    (a b : ℝ) (hab : a < b)
    (hl : ∀ i, power c (anchor e z.1) ν a (sites e z.1 i) = 0)
    (hr : ∀ i, power c (anchor e z.1) ν b (sites e z.1 i) = 0) :
    ⟪ν,query e z⟫_ℝ = ⟪ν,anchor e z.1⟫_ℝ ∧
    ∀ i, ⟪ν,sites e z.1 i-query e z⟫_ℝ = 0 := by
  let f := innerSL ℝ ν
  have eqn (i) : f (sites e z.1 i) = f (anchor e z.1) := by
    have h := power_increment c (anchor e z.1) ν (sites e z.1 i) a b
    rw [hl,hr,zero_sub,zero_eq_neg,mul_eq_zero] at h
    have he := h.resolve_left (sub_ne_zero.mpr hab.ne')
    change ⟪ν,sites e z.1 i⟫_ℝ = ⟪ν,anchor e z.1⟫_ℝ
    rwa [inner_sub_right,sub_eq_zero] at he
  have hquery : f (query e z) = f (anchor e z.1) := by
    change f ((∑ i : Fin r, z.2 i • sites e z.1 i.castSucc) +
      (1-∑ i, z.2 i) • sites e z.1 (Fin.last r)) = _
    rw [map_add,map_sum,map_smul]
    simp_rw [map_smul,eqn]
    simp only [smul_eq_mul,← Finset.sum_mul]
    ring
  refine ⟨hquery,?_⟩
  intro i
  rw [inner_sub_right]
  exact sub_eq_zero.mpr ((eqn i).trans hquery.symm)

structure Bounds where
  scale : ℝ
  normBound : ℝ
  mulLower : ℝ
  mulUpper : ℝ
  gradBound : ℝ
  scale_pos : 0 < scale
  norm_nonneg : 0 ≤ normBound
  mul_pos : 0 < mulLower
  grad_nonneg : 0 ≤ gradBound

structure NormalAt (e : Charts δ r V) (z : Parameters δ r) (c ν pL pR : Site d)
    (a b : ℝ) (K : Bounds) : Prop where
  supportUpper : IsSupport V height (plane c (anchor e z.1) ν b)
  supportLower : IsSupport V height (plane c (anchor e z.1) ν a)
  width_pos : a < b
  lower : K.mulLower ≤ (b-a)*K.scale
  upper : (b-a)*K.scale ≤ K.mulUpper
  lip : ∀ w, |axis ν K.scale w| ≤ K.normBound*‖w‖
  diff : ∀ w, (plane c (anchor e z.1) ν b).eval (query e z+w) -
    (plane c (anchor e z.1) ν a).eval (query e z+w) = ((b-a)*K.scale)*axis ν K.scale w
  grad : ‖(plane c (anchor e z.1) ν b).grad-(plane c (anchor e z.1) ν a).grad‖ ≤ K.gradBound
  pos_height : 2 ≤ axis ν K.scale (pR-query e z)
  neg_height : axis ν K.scale (pL-query e z) ≤ -2
  bases : ∀ i, axis ν K.scale (sites e z.1 i-query e z) = 0
  ker_eq : ∀ w, axis ν K.scale w = 0 ↔ ⟪ν,w⟫_ℝ = 0

set_option maxHeartbeats 950000 in

theorem uniform_normal_frame (e : Charts δ r V) (z₀ : Parameters δ r) (c ν : Tuple δ r → Site d)
    (hν : ContinuousAt ν z₀.1) (ha : ContinuousAt (anchor e) z₀.1)
    {a b : ℝ} {pL pR : Site d} (L : Continued e z₀.1 c ν a pL)
    (R : Continued e z₀.1 c ν b pR) (hab : a < b)
    (neg : ⟪ν z₀.1,pL-anchor e z₀.1⟫_ℝ < 0)
    (pos : 0 < ⟪ν z₀.1,pR-anchor e z₀.1⟫_ℝ) :
    ∃ K : Bounds, ∃ ρ > (0:ℝ), ∀ z ∈ closedBall z₀ ρ,
      NormalAt e z (c z.1) (ν z.1) (L.site z.1) (R.site z.1) (L.param z.1) (R.param z.1) K := by
  let H := ⟪ν z₀.1,pR-anchor e z₀.1⟫_ℝ
  let G := -⟪ν z₀.1,pL-anchor e z₀.1⟫_ℝ
  let β := min H G / 4
  have hβ : 0 < β := div_pos (lt_min pos (neg_pos.mpr neg)) (by norm_num)
  let m := b-a
  have hm : 0 < m := sub_pos.mpr hab
  let A := ‖ν z₀.1‖+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K : Bounds := ⟨β,A/β,(m/2)*β,(2*m)*β,(2*m)*A,hβ,div_nonneg hA hβ.le,
    mul_pos (half_pos hm) hβ,mul_nonneg (by positivity) hA⟩
  have width := R.param_smooth.continuousAt.sub L.param_smooth.continuousAt
  have width₀ : R.param z₀.1-L.param z₀.1 = m := by simp [m,L.param_at,R.param_at]
  have low := continuousAt_const.eventually_lt width
    (show m/2 < R.param z₀.1-L.param z₀.1 by rw [width₀]; linarith)
  have high := width.eventually_lt continuousAt_const
    (show R.param z₀.1-L.param z₀.1 < 2*m by rw [width₀]; linarith)
  have normB := hν.norm.eventually_lt continuousAt_const
    (show ‖ν z₀.1‖ < A by dsimp [A]; linarith)
  have htR := continuousAt_const.eventually_lt (hν.inner (R.site_smooth.continuousAt.sub ha))
    (show 2*β < ⟪ν z₀.1,R.site z₀.1-anchor e z₀.1⟫_ℝ by
      rw [R.site_at]; change 2*(min H G/4) < H; linarith [min_le_left H G,(show 0 < H from pos)])
  have htL := (hν.inner (L.site_smooth.continuousAt.sub ha)).eventually_lt continuousAt_const
    (show ⟪ν z₀.1,L.site z₀.1-anchor e z₀.1⟫_ℝ < -2*β by
      rw [L.site_at]; have hh := min_le_right H G; dsimp [β,G] at hh ⊢; linarith)
  have hf : Tendsto (Prod.fst : Parameters δ r → Tuple δ r) (𝓝 z₀) (𝓝 z₀.1) := continuous_fst.continuousAt
  have hnear : ∀ᶠ z in 𝓝 z₀,
      NormalAt e z (c z.1) (ν z.1) (L.site z.1) (R.site z.1) (L.param z.1) (R.param z.1) K := by
    filter_upwards [hf.eventually low,hf.eventually high,hf.eventually normB,hf.eventually htR,
      hf.eventually htL,hf.eventually L.valid,hf.eventually R.valid] with z lo hi normH hr hl lv rv
    let x := z.1
    have hlt : L.param x < R.param x := by change m/2 < R.param x-L.param x at lo; linarith
    have touch (t : ℝ) (P : Site d) (he : ballContacts V (BaseEndpoints.sphere (c x) (anchor e x) (ν x) t) =
        insert P (range (sites e x))) (i : Fin (r+1)) :
        power (c x) (anchor e x) (ν x) t (sites e x i) = 0 := by
      have mem : sites e x i ∈ ballContacts V (BaseEndpoints.sphere (c x) (anchor e x) (ν x) t) := by
        rw [he]; exact Or.inr ⟨i,rfl⟩
      exact (mem_ballContacts.mp mem).2
    obtain ⟨hq,hbase⟩ := normal_of_common_sites e z (c x) (ν x) _ _ hlt
      (touch _ _ lv.2) (touch _ _ rv.2)
    have hv (v : Site d) : ⟪ν x,v-query e z⟫_ℝ = ⟪ν x,v-anchor e x⟫_ℝ := by
      rw [inner_sub_right,inner_sub_right,hq]
    have hsup (t : ℝ) (he : let B := BaseEndpoints.sphere (c x) (anchor e x) (ν x) t; Disjoint V (ball B.1 B.2)) :
        IsSupport V height (plane (c x) (anchor e x) (ν x) t) :=
      (support_iff_empty_ball V _ (norm_nonneg _)).mpr he
    refine ⟨hsup _ rv.1,hsup _ lv.1,hlt,mul_le_mul_of_nonneg_right lo.le hβ.le,
      mul_le_mul_of_nonneg_right hi.le hβ.le,?_,?_,?_,?_,?_,?_,?_⟩
    · intro w
      rw [axis_apply,abs_div,abs_of_pos hβ]
      change _ ≤ (A/β)*‖w‖
      rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hβ]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right normH.le (norm_nonneg _))
    · intro w
      rw [plane_difference,axis_apply,inner_sub_right,inner_add_right,hq]
      change _ = _ * β * (_ / β)
      field_simp
      ring
    · rw [plane_grad,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul hi.le normH.le (norm_nonneg _) (by positivity)
    · rw [axis_apply,hv,le_div_iff₀ hβ]
      exact hr.le
    · rw [axis_apply,hv,div_le_iff₀ hβ]
      exact hl.le
    · intro i
      rw [axis_apply,hbase,zero_div]
    · intro w
      rw [axis_apply,div_eq_zero_iff]
      simp [K.scale_pos.ne']
  obtain ⟨ρ,hρ,hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  exact ⟨K,ρ,hρ,hclosed⟩

end Crossings.InterfaceNormalFrame
