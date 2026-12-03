-- The two front roots of a tilted quartic circumsphere delimit its entire intersection with the marked arc, even when the root spacing is arbitrarily small.
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

noncomputable section

namespace Crossings.CurveQuartet

open Set

private def primitive (a τ η x : ℝ) := a / 12 * (x-τ)^4 - η / 2 * x^2

private def first (a τ η x : ℝ) := a / 3 * (x-τ)^3 - η*x

private theorem primitive_deriv (a τ η x : ℝ) :
    HasDerivAt (primitive a τ η) (first a τ η x) x := by
  unfold primitive first
  convert! ((((hasDerivAt_id x).sub_const τ).pow 4).const_mul (a/12)).sub
    (((hasDerivAt_id x).pow 2).const_mul (η/2)) using 1
  simp only [id_eq]
  ring

private theorem first_deriv (a τ η x : ℝ) :
    HasDerivAt (first a τ η) (a*(x-τ)^2-η) x := by
  unfold first
  convert! ((((hasDerivAt_id x).sub_const τ).pow 3).const_mul (a/3)).sub
    ((hasDerivAt_id x).const_mul η) using 1
  simp only [id_eq]
  ring

private theorem tangent_bound {S : Set ℝ} {G : ℝ → ℝ} {d v u : ℝ}
    (conv : ConvexOn ℝ S G) (hv : v ∈ S) (hu : u ∈ S) (diff : HasDerivAt G d v) :
    G v + d*(u-v) ≤ G u := by
  rcases lt_trichotomy v u with lt | rfl | gt
  · have h := conv.le_slope_of_hasDerivAt hv hu lt diff
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr lt)] at h
    linarith
  · simp
  · have h := conv.slope_le_of_hasDerivAt hu hv gt diff
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr gt)] at h
    linarith

theorem quartic_tangent_bound {S : Set ℝ} (conv : Convex ℝ S)
    {F F' F'' : ℝ → ℝ} {a τ η : ℝ} (ha : 0 ≤ a)
    (h₁ : ∀ x ∈ S, HasDerivAt F (F' x) x)
    (h₂ : ∀ x ∈ S, HasDerivAt F' (F'' x) x)
    (lower : ∀ x ∈ S, a*(x-τ)^2-η ≤ F'' x) {v u : ℝ} (hv : v ∈ S) (hu : u ∈ S) :
    F v + F' v*(u-v) + (u-v)^2*(a*(v-τ)^2/6-η/2) ≤ F u := by
  let G := fun x => F x - primitive a τ η x
  let G' := fun x => F' x - first a τ η x
  have d₁ (x) (hx : x ∈ S) : HasDerivAt G (G' x) x :=
    (h₁ x hx).sub (primitive_deriv a τ η x)
  have d₂ (x) (hx : x ∈ S) : HasDerivAt G' (F'' x-(a*(x-τ)^2-η)) x :=
    (h₂ x hx).sub (first_deriv a τ η x)
  have hc : ConvexOn ℝ S G := convexOn_of_hasDerivWithinAt2_nonneg conv
    (fun x hx => (d₁ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d₁ x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (d₂ x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => sub_nonneg.mpr (lower x (interior_subset hx)))
  have rem := tangent_bound hc hv hu (d₁ v hv)
  dsimp [G,G',primitive,first] at rem
  have pos := mul_nonneg (mul_nonneg ha (sq_nonneg (u-v))) (sq_nonneg (u-v+2*(v-τ)))
  linarith only [rem,pos]

theorem front_exclusion {S : Set ℝ} (conv : Convex ℝ S)
    {F F' F'' : ℝ → ℝ} {a τ η f g : ℝ} (ha : 0 ≤ a)
    (h₁ : ∀ x ∈ S, HasDerivAt F (F' x) x)
    (h₂ : ∀ x ∈ S, HasDerivAt F' (F'' x) x)
    (lower : ∀ x ∈ S, a*(x-τ)^2-η ≤ F'' x)
    (hf : f ∈ S) (hg : g ∈ S) (hfg : f < g) (zf : F f = 0) (zg : F g = 0)
    (mf : 0 < a*(f-τ)^2/6-η/2) (mg : 0 < a*(g-τ)^2/6-η/2) :
    F' f < 0 ∧ 0 < F' g ∧ ∀ u ∈ S, u < f ∨ g < u → 0 < F u := by
  have bound := fun {v u} hv hu => quartic_tangent_bound (v:=v) (u:=u) conv ha h₁ h₂ lower hv hu
  have dfg : 0 < g-f := sub_pos.mpr hfg
  have dgf : f-g < 0 := sub_neg.mpr hfg
  have h₃ := bound hf hg
  have h₄ := bound hg hf
  rw [zf,zg] at h₃ h₄
  have fn : F' f < 0 := by
    by_contra! bad
    linarith [mul_nonneg bad dfg.le, mul_pos (sq_pos_of_pos dfg) mf]
  have gp : 0 < F' g := by
    by_contra! bad
    linarith [mul_nonneg_of_nonpos_of_nonpos bad dgf.le,
      mul_pos (sq_pos_of_ne_zero (ne_of_lt dgf)) mg]
  refine ⟨fn,gp,?_⟩
  intro u hu hx
  rcases hx with hx | hx
  · have h := bound hf hu
    rw [zf] at h
    linarith [mul_pos_of_neg_of_neg fn (sub_neg.mpr hx),mul_nonneg (sq_nonneg (u-f)) mf.le]
  · have h := bound hg hu
    rw [zg] at h
    linarith [mul_pos gp (sub_pos.mpr hx),mul_nonneg (sq_nonneg (u-g)) mg.le]

theorem tilt_root {Q : ℝ → ℝ → ℝ} {K f g : ℝ} (hK : 0 < K) (hfg : f < g)
    (common : ∀ k ∈ Icc 0 K, Q k f = 0)
    (family : ContinuousOn (fun k => Q k g) (Icc 0 K))
    (lo : ContinuousOn (Q 0) (Icc f g)) (hi : ContinuousOn (Q K) (Icc f g))
    (pos : ∀ u ∈ Ioo f g, 0 < deriv (Q 0) u)
    (neg : ∀ u ∈ Ioo f g, deriv (Q K) u < 0) :
    0 < Q 0 g ∧ Q K g < 0 ∧ ∃ k ∈ Ioo 0 K, Q k g = 0 := by
  have plus := strictMonoOn_of_deriv_pos (convex_Icc f g) lo (by simpa using pos)
  have minus := strictAntiOn_of_deriv_neg (convex_Icc f g) hi (by simpa using neg)
  have h₁ := plus (left_mem_Icc.mpr hfg.le) (right_mem_Icc.mpr hfg.le) hfg
  have h₂ := minus (left_mem_Icc.mpr hfg.le) (right_mem_Icc.mpr hfg.le) hfg
  rw [common 0 (left_mem_Icc.mpr hK.le)] at h₁
  rw [common K (right_mem_Icc.mpr hK.le)] at h₂
  exact ⟨h₁,h₂,intermediate_value_Ioo' hK.le family ⟨h₂,h₁⟩⟩

theorem positive_root_margin {a C s ξ τ u : ℝ} (ha : 0 < a)
    (hs : 0 < s) (hξ : 0 < ξ) (hu : ξ*s^2 ≤ u-τ)
    (small : 3*C*s^2 < a*ξ^2) : 0 < a*(u-τ)^2/6 - C*(s^3)^2/2 := by
  have hsq := (sq_le_sq₀ (mul_nonneg hξ.le (sq_nonneg s)) ((mul_nonneg hξ.le (sq_nonneg s)).trans hu)).mpr hu
  have strict := mul_lt_mul_of_pos_right small (pow_pos hs 4)
  nlinarith only [strict,mul_le_mul_of_nonneg_left hsq ha.le]

theorem rear_guard {a C D K h t τ u q : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hh : 0 < h) (hconst : C ≤ a*D^2)
    (shift : |τ-t| ≤ K*h) (minorant : a*(u-τ)^2-C*h^2 ≤ q) (inside : q ≤ 0) :
    |u-t| ≤ (D+K)*h := by
  have hs : (u-τ)^2 ≤ (D*h)^2 := by
    apply le_of_not_gt
    intro bad
    have hp := mul_lt_mul_of_pos_left bad ha
    nlinarith only [hp,mul_le_mul_of_nonneg_right hconst (sq_nonneg h),minorant,inside]
  have hs' : |u-τ| ≤ D*h :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hD hh.le)).mp (by simpa using hs)
  calc
    |u-t| = |(u-τ)+(τ-t)| := by ring_nf
    _ ≤ |u-τ|+|τ-t| := abs_add_le ..
    _ ≤ (D+K)*h := by linarith [hs',shift]

theorem helical_slope_signs {ξ e left right : ℝ} (hξ : ξ ∈ Icc (1:ℝ) 2)
    (he : e ∈ Icc (1:ℝ) 2)
    (leftError : |left-(ξ^3/3+e^2/Real.sqrt 2)| ≤ 1/6)
    (rightError : |right-(ξ^3/3-(8*e-e^2)/Real.sqrt 2)| ≤ 1/6) :
    0 < left ∧ right < 0 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs₂ : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have he₂ : 6 ≤ 8*e-e^2 := by
    nlinarith [mul_nonneg (show 0 ≤ e by linarith [he.1]) (sub_nonneg.mpr he.2),he.1]
  have hfrac : 3 ≤ (8*e-e^2)/Real.sqrt 2 := (le_div_iff₀ hs).mpr (by linarith)
  have hpos : 0 ≤ e^2/Real.sqrt 2 := by positivity
  have hx1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hξ.1 3
  have hx2 := pow_le_pow_left₀ (by linarith [hξ.1] : 0 ≤ ξ) hξ.2 3
  obtain ⟨ll,_⟩ := abs_le.mp leftError
  obtain ⟨_,rr⟩ := abs_le.mp rightError
  constructor <;> linarith

end Crossings.CurveQuartet
