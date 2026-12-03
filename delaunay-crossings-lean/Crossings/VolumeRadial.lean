-- Integration over the diameter of a candidate volume simplex.
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Crossings.VolumeVoid

noncomputable section

namespace Crossings.VolumeRadial

open Set MeasureTheory Real

private theorem integrable_exp_density (p : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t^p * exp (-(a*t))) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => exp (-t) * t^p) (Ioi 0) := by
    simpa using (GammaIntegral_convergent (s:=(p:ℝ)+1) (by positivity))
  have scaled := (integrableOn_Ioi_comp_mul_left_iff _ 0 ha).2 (by simpa using h)
  apply (scaled.const_mul (a^p)⁻¹).congr
  apply Filter.Eventually.of_forall
  intro t
  symm
  change t^p * exp (-(a*t)) = (a^p)⁻¹ * (exp (-(a*t)) * (a*t)^p)
  rw [mul_pow]
  field_simp

def constant (p k : ℕ) (c A : ℝ) : ℝ :=
  exp (c*A^(k+1)) * ((1/(c*A^k))^(p+1) * Gamma (p+1))

theorem constant_pos (p k : ℕ) {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    0 < constant p k c A := by unfold constant; positivity

theorem exp_majorant (k : ℕ) {c A L b r : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hL : 0 < L) (hb : A ≤ L*b) (hr : 0 ≤ r) :
    exp (-(c*L^(k+1)*r*(min r b)^k)) ≤ exp (c*A^(k+1)) * exp (-((c*A^k*L)*r)) := by
  rw [← exp_add,exp_le_exp]
  have hb' : 0 < b := pos_of_mul_pos_right (hA.trans_le hb) hL.le
  by_cases hsmall : L*r ≤ A
  · have h₀ : 0 ≤ c*L^(k+1)*r*(min r b)^k := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ c*A^k by positivity)
    rw [pow_succ A]; nlinarith only [h₀,h₁]
  · have hcmp : A ≤ L*(min r b) := by rw [mul_min_of_nonneg _ _ hL.le]; exact le_min (le_of_not_ge hsmall) hb
    have hpow := pow_le_pow_left₀ hA.le hcmp k
    rw [mul_pow] at hpow
    have hprod := mul_le_mul_of_nonneg_left hpow (show 0 ≤ c*L*r by positivity)
    rw [pow_succ L]; nlinarith only [hprod,show 0 ≤ c*A^(k+1) by positivity]

theorem integrable_profile (p k : ℕ) {c n b : ℝ} (hc : 0 < c) (hn : 0 < n) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r^p*exp (-(c*n*r*(min r b)^k))) (Ioi 0) := by
  have ha : 0 < c*n*b^k := by positivity
  have g := (integrable_exp_density p ha).const_mul (exp ((c*n)*b^(k+1)))
  apply g.mono' (show Continuous (fun r : ℝ => r^p*exp (-(c*n*r*(min r b)^k))) by fun_prop).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  have upper := exp_majorant k (mul_pos hc hn) hb zero_lt_one (by simp : b ≤ 1*b) hr.le
  simp only [one_pow,mul_one] at upper
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left upper (pow_nonneg hr.le p)).trans_eq (by ring)

theorem integral_on_scales (p k : ℕ) (degree : p+2=(k+1)*(k+2)) {n A b c : ℝ}
    (hn : 0 < n) (hA : 0 < A) (hc : 0 < c)
    (margin : A ≤ n^(1/((k+1:ℕ):ℝ))*b) {S : Set ℝ} (hs : MeasurableSet S) (hrange : S ⊆ Ioi 0) :
    n^(k+2) * (∫ r : ℝ in S, r^p*exp (-(c*n*r*(min r b)^k))) ≤
      constant p k c A * n^(1/((k+1:ℕ):ℝ)) := by
  let L := n^(1/((k+1:ℕ):ℝ))
  have hL : 0 < L := rpow_pos_of_pos hn _
  have hnL : L^(k+1) = n := by
    dsimp [L]; rw [one_div]; exact rpow_inv_natCast_pow hn.le (Nat.succ_ne_zero k)
  let a := c*A^k*L
  have ha : 0 < a := by dsimp [a]; positivity
  let W := exp (c*A^(k+1))
  have hw : 0 < W := exp_pos _
  let f := fun r : ℝ => r^p*exp (-(c*n*r*(min r b)^k))
  let g := fun r : ℝ => r^p*exp (-(a*r))
  have hg : IntegrableOn g (Ioi 0) := integrable_exp_density p ha
  have major (x : ℝ) (hx : 0 ≤ x) : f x ≤ W*g x := by
    have h := exp_majorant k hc hA hL margin hx
    rw [hnL] at h
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hx p)).trans_eq (by dsimp [W,g,a]; ring)
  have hWS : IntegrableOn (fun x => W*g x) S := IntegrableOn.mono_set (hg.const_mul W) hrange
  have hf : IntegrableOn f S := by
    apply hWS.mono' (show Continuous f by dsimp [f]; fun_prop).aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict hs] with x hx
    have h₀ : 0 ≤ f x := mul_nonneg (pow_nonneg (hrange hx).le _) (exp_pos _).le
    rw [Real.norm_eq_abs,abs_of_nonneg h₀]
    exact major x (hrange hx).le
  have bound : (∫ r in S, f r) ≤ W * (∫ r in Ioi 0, g r) := by
    calc
      _ ≤ ∫ r in S, W * g r := setIntegral_mono_on hf hWS hs (fun x hx => major x (hrange hx).le)
      _ ≤ ∫ r in Ioi 0, W * g r := by
        apply setIntegral_mono_set (hg.const_mul W) _ (Filter.Eventually.of_forall hrange)
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        exact mul_nonneg hw.le (mul_nonneg (pow_nonneg hx.le _) (exp_pos _).le)
      _ = _ := integral_const_mul _ _
  have ig : (∫ r in Ioi 0, g r) = (1/a)^(p+1)*Gamma (p+1) := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a:=(p:ℝ)+1) (by positivity) ha
    simp only [add_sub_cancel_right,Real.rpow_natCast] at h
    rw [show (p:ℝ)+1 = ((p+1:ℕ):ℝ) by simp,Real.rpow_natCast] at h
    simpa only [g,Nat.cast_add,Nat.cast_one] using h
  rw [ig] at bound
  change n^(k+2) * (∫ r in S, f r) ≤ constant p k c A * L
  apply (mul_le_mul_of_nonneg_left bound (pow_nonneg hn.le _)).trans
  have hp : n^(k+2)=L^(p+2) := by rw [degree,pow_mul,hnL]
  rw [hp]; apply le_of_eq
  dsimp [constant,W,a]
  rw [show L^(p+2)=L^(p+1)*L by ring]
  simp only [div_pow,one_pow,mul_pow]
  field_simp

end Crossings.VolumeRadial
