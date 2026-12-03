-- Axial localization of lower faces from a full transverse window.
import Crossings.SupportSlopes
import Mathlib.Tactic.Positivity

noncomputable section

namespace Crossings.SliceWindow

open Set Crossings.SupportSlopes
open scoped InnerProductSpace

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def box (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] W) (q : E) (ρ t : ℝ) : Set E :=
  {p | |x p - x q| ≤ ρ*t ∧ ‖y p-y q‖ ≤ ρ}

theorem on_witness_hull {S T : Set E} {H : E → ℝ} {u φ : Plane E} {K : ℝ}
    (hφ : IsSupport S H φ) (sub : T ⊆ S) (cost : ∀ p ∈ T, gap H u p ≤ K) :
    ∀ z ∈ convexHull ℝ T, φ.eval z ≤ u.eval z + K := by
  apply convexHull_min (t := {p | φ.eval p ≤ u.eval p+K})
  · intro p hp
    have hc := cost p hp
    change H p - u.eval p ≤ K at hc
    exact (hφ p (sub hp)).trans (sub_le_iff_le_add'.mp hc)
  · intro a ha b hb l r hl hr hs
    change φ.eval a ≤ u.eval a + K at ha
    change φ.eval b ≤ u.eval b + K at hb
    change φ.eval _ ≤ u.eval _ + K
    rw [eval_at_mix _ _ _ hs, eval_at_mix _ _ _ hs]
    calc
      _ ≤ l*(u.eval a+K)+r*(u.eval b+K) :=
        add_le_add (mul_le_mul_of_nonneg_left ha hl) (mul_le_mul_of_nonneg_left hb hr)
      _ = _ := by linear_combination K*hs

private theorem mix_map {F : Type*} [AddCommGroup F] [Module ℝ F]
    (π : E →ₗ[ℝ] F) (q z p : E) (l : ℝ) :
    π ((1-l) • z + l • p) - π q = (1-l) • (π z-π q) + l • (π p-π q) := by
  rw [map_add, map_smul, map_smul]
  simp only [smul_sub,sub_smul,one_smul]
  abel

private theorem mix_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (π : E →ₗ[ℝ] F) (q z p : E) (l : ℝ) (hl : 0 ≤ l) (hh : l ≤ 1) :
    ‖π ((1-l) • z + l • p) - π q‖ ≤ ‖π z-π q‖ + l*‖π p-π q‖ := by
  rw [mix_map π]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonneg hl]
  nlinarith [mul_nonneg hl (norm_nonneg (π z-π q))]

theorem axial_localization (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] W)
    {ρ B c K : ℝ} (hr : 0<ρ) (hB : 0≤B) (hc : 0<c) :
    ∃ D > (0:ℝ), ∀ q : E, ∀ {t : ℝ}, 0<t → ∀ {S T : Set E} {H : E → ℝ} {u φ : Plane E},
      IsSupport S H u → IsSupport S H φ → T ⊆ S →
      (∀ p ∈ S, c*(x p-x q)^2 ≤ gap H u p) →
      (∀ p ∈ S, ‖y p-y q‖ ≤ B) →
      (∀ p ∈ T, gap H u p ≤ K*t^2) →
      box x y q (2*ρ) t ⊆ convexHull ℝ T →
      (cell S H φ ∩ box x y q ρ t).Nonempty →
      ∀ p ∈ contacts S H φ, |x p-x q| ≤ D*t := by
  let α := min 1 (min ρ (ρ/(B+1)))
  have hα : 0<α := lt_min zero_lt_one (lt_min hr (div_pos hr (by linarith)))
  have hα₁ : α ≤ 1 := min_le_left ..
  have hαρ : α ≤ ρ := (min_le_right ..).trans (min_le_left ..)
  have hαB : α*B ≤ ρ := by
    have hh : α ≤ ρ/(B+1) := (min_le_right ..).trans (min_le_right ..)
    have := (le_div_iff₀ (show 0<B+1 by linarith)).mp hh
    nlinarith
  let D := max 1 (K/(α*c))
  refine ⟨D, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro q t ht S T H u φ hu hφ sub quad diam costs cover meeting p hp
  obtain ⟨z,hz,hzbox⟩ := meeting
  let a := |x p-x q|
  by_cases ha : a ≤ t
  · exact ha.trans (le_mul_of_one_le_left ht.le (le_max_left ..))
  have hat : t < a := lt_of_not_ge ha
  have hap : 0<a := ht.trans hat
  let l := α*t/a
  have hl : 0<l := div_pos (mul_pos hα ht) hap
  have hla : l*a=α*t := div_mul_cancel₀ _ hap.ne'
  have hlα : l ≤ α := (div_le_iff₀ hap).2 (mul_le_mul_of_nonneg_left hat.le hα.le)
  have hl₁ : l≤1 := hlα.trans hα₁
  have hz' : |x z-x q|≤ρ*t ∧ ‖y z-y q‖≤ρ := hzbox
  let z' := (1-l) • z + l • p
  have inside : z' ∈ box x y q (2*ρ) t := by
    constructor
    · have e := mix_norm x q z p l hl.le hl₁
      simp only [Real.norm_eq_abs] at e
      have h : l * |x p-x q| = α*t := hla
      change |x ((1-l) • z+l • p)-x q| ≤ 2*ρ*t
      nlinarith [mul_le_mul_of_nonneg_right hαρ ht.le, hz'.1]
    · have h' : l*‖y p-y q‖ ≤ α*B := mul_le_mul hlα (diam p hp.1) (norm_nonneg _) hα.le
      exact (mix_norm y q z p l hl.le hl₁).trans (by linarith [hz'.2])
  have bound := on_witness_hull hφ sub costs z' (cover inside)
  have hcenter : u.eval z ≤ φ.eval z := support_le_lift hu (face_lift hz)
  have hm : 1-l+l=1 := sub_add_cancel _ _
  change φ.eval ((1-l) • z+l • p) ≤ u.eval ((1-l) • z+l • p)+K*t^2 at bound
  rw [eval_at_mix _ _ _ hm, eval_at_mix _ _ _ hm, hp.2] at bound
  have hgap : l*gap H u p ≤ K*t^2 := by
    unfold gap
    nlinarith [mul_le_mul_of_nonneg_left hcenter (sub_nonneg.mpr hl₁)]
  have hqa : c*a^2 ≤ gap H u p := by simpa only [a,sq_abs] using quad p hp.1
  have main := (mul_le_mul_of_nonneg_left hqa hl.le).trans hgap
  have heq : l*(c*a^2)=(α*c*a)*t := by
    calc
      _ = (l*a)*(c*a) := by ring
      _ = _ := by rw [hla]; ring
  rw [heq, pow_two] at main
  have hpos : 0<α*c := mul_pos hα hc
  have hbound : α*c*a ≤ K*t := le_of_mul_le_mul_right (by simpa only [mul_assoc] using main) ht
  have ha' : a ≤ (K/(α*c))*t := by
    calc
      a = (α*c*a)/(α*c) := by field_simp
      _ ≤ (K*t)/(α*c) := by gcongr
      _ = _ := by ring
  exact ha'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le)

end Crossings.SliceWindow
