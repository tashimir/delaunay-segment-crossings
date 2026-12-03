-- The affine support comparison for the projected lower hull of lifted sites.
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace Crossings.SupportSlopes

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Plane (E : Type*) where
  grad : E
  intercept : ℝ

def Plane.eval (f : Plane E) (x : E) : ℝ := ⟪f.grad, x⟫_ℝ + f.intercept

def IsSupport (S : Set E) (H : E → ℝ) (f : Plane E) : Prop :=
  ∀ x ∈ S, f.eval x ≤ H x

def contacts (S : Set E) (H : E → ℝ) (f : Plane E) : Set E :=
  {x ∈ S | f.eval x = H x}

def cell (S : Set E) (H : E → ℝ) (f : Plane E) : Set E :=
  convexHull ℝ (contacts S H f)

def liftedHull (S : Set E) (H : E → ℝ) : Set (E × ℝ) :=
  convexHull ℝ ((fun x => (x, H x)) '' S)

def lowerHeight (S : Set E) (H : E → ℝ) (x : E) : ℝ :=
  sInf {z | (x, z) ∈ liftedHull S H}

def gap (H : E → ℝ) (f : Plane E) (x : E) : ℝ := H x - f.eval x

def combination (a b : ℝ) (u v : Plane E) : Plane E :=
  ⟨a • u.grad + b • v.grad, a * u.intercept + b * v.intercept⟩

variable {S : Set E} {H : E → ℝ} {φ u v : Plane E}

theorem vertex_is_contact : (cell S H φ).extremePoints ℝ ⊆ contacts S H φ :=
  extremePoints_convexHull_subset

theorem eval_at_mix (f : Plane E) (x y : E) {a b : ℝ} (hab : a + b = 1) :
    f.eval (a • x + b • y) = a * f.eval x + b * f.eval y := by
  simp only [Plane.eval, inner_add_right, real_inner_smul_right]
  linear_combination -(f.intercept) * hab

private theorem eval_at_step (f : Plane E) (x e : E) (r : ℝ) :
    f.eval (x + r • e) = f.eval x + r * ⟪f.grad, e⟫_ℝ := by
  simp only [Plane.eval, inner_add_right, real_inner_smul_right]
  ring

private theorem lift_mem {x : E} (hx : x ∈ S) : (x, H x) ∈ liftedHull S H :=
  subset_convexHull ℝ _ ⟨x, hx, rfl⟩

theorem support_le_lift (hφ : IsSupport S H φ) :
    liftedHull S H ⊆ {q | φ.eval q.1 ≤ q.2} := by
  apply convexHull_min
  · rintro q ⟨x, hx, rfl⟩
    exact hφ x hx
  · intro x hx y hy a b ha hb hab
    change φ.eval x.1 ≤ x.2 at hx
    change φ.eval y.1 ≤ y.2 at hy
    change φ.eval (a • x.1 + b • y.1) ≤ a * x.2 + b * y.2
    rw [eval_at_mix _ _ _ hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem fiber_nonempty {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ z, (x, z) ∈ liftedHull S H := by
  apply convexHull_min (t := {y | ∃ z, (y, z) ∈ liftedHull S H}) _ _ hx
  · exact fun y hy => ⟨H y, lift_mem hy⟩
  · rintro y ⟨z, hz⟩ y' ⟨z', hz'⟩ a b ha hb hab
    exact ⟨a * z + b * z', (convex_convexHull ℝ _) hz hz' ha hb hab⟩

theorem face_lift {x : E} (hx : x ∈ cell S H φ) :
    (x, φ.eval x) ∈ liftedHull S H := by
  apply convexHull_min (t := {y | (y, φ.eval y) ∈ liftedHull S H}) _ _ hx
  · rintro y ⟨hy, h⟩
    change (y, φ.eval y) ∈ liftedHull S H
    rw [h]
    exact lift_mem hy
  · intro y hy y' hy' a b ha hb hab
    change (a • y + b • y', φ.eval (a • y + b • y')) ∈ liftedHull S H
    rw [eval_at_mix _ _ _ hab]
    exact (convex_convexHull ℝ _) hy hy' ha hb hab

theorem support_le_lowerHeight (hφ : IsSupport S H φ) {x : E} (hx : x ∈ convexHull ℝ S) :
    φ.eval x ≤ lowerHeight S H x :=
  le_csInf (fiber_nonempty hx) (fun _ hz => support_le_lift hφ hz)

theorem lowerHeight_eq_on_cell (hφ : IsSupport S H φ) {x : E} (hx : x ∈ cell S H φ) :
    lowerHeight S H x = φ.eval x := by
  have h := face_lift hx
  exact le_antisymm (csInf_le ⟨φ.eval x, fun _ hz => support_le_lift hφ hz⟩ h)
    (le_csInf ⟨φ.eval x, h⟩ fun _ hz => support_le_lift hφ hz)

theorem gap_at_fraction (hφ : IsSupport S H φ) (hu : IsSupport S H u)
    {x₀ p : E} (hx : x₀ ∈ cell S H φ) (hp : p ∈ contacts S H φ)
    {M t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hupper : lowerHeight S H ((1 - t) • x₀ + t • p) ≤ u.eval ((1 - t) • x₀ + t • p) + M) :
    gap H u p ≤ M / t := by
  have hsum : 1 - t + t = 1 := sub_add_cancel _ _
  have hy : (1 - t) • x₀ + t • p ∈ cell S H φ :=
    (convex_convexHull ℝ _) hx (subset_convexHull ℝ _ hp) (sub_nonneg.mpr ht₁) ht.le hsum
  rw [lowerHeight_eq_on_cell hφ hy, eval_at_mix _ _ _ hsum, eval_at_mix _ _ _ hsum] at hupper
  have hcenter : u.eval x₀ ≤ φ.eval x₀ := support_le_lift hu (face_lift hx)
  have hp' : φ.eval p = H p := hp.2
  rw [hp'] at hupper
  apply (le_div_iff₀ ht).2
  unfold gap
  nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hcenter)]

private theorem combination_eval (a b : ℝ) (u v : Plane E) (x : E) :
    (combination a b u v).eval x = a * u.eval x + b * v.eval x := by
  simp only [combination, Plane.eval, inner_add_left, real_inner_smul_left]
  ring

private theorem combination_support (hu : IsSupport S H u) (hv : IsSupport S H v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsSupport S H (combination a b u v) := by
  intro x hx
  rw [combination_eval]
  calc
    _ ≤ a * H x + b * H x :=
      add_le_add (mul_le_mul_of_nonneg_left (hu x hx) ha) (mul_le_mul_of_nonneg_left (hv x hx) hb)
    _ = H x := by rw [← add_mul, hab, one_mul]

private theorem gap_from_slope (hφ : IsSupport S H φ) {l : Plane E} {K : ℝ}
    (hslope : ‖φ.grad - l.grad‖ ≤ K) {p x : E} (hp : p ∈ contacts S H φ) (hx : x ∈ S) :
    gap H l p ≤ gap H l x + K * ‖p - x‖ := by
  have hinner := (real_inner_le_norm (φ.grad - l.grad) (p - x)).trans
    (mul_le_mul_of_nonneg_right hslope (norm_nonneg _))
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at hinner
  have hp' := hp.2
  have hx' := hφ x hx
  unfold gap Plane.eval at *
  linarith

private theorem directional_bound (hφ : IsSupport S H φ)
    (hu : IsSupport S H u) (hv : IsSupport S H v)
    {x₀ : E} (hx : x₀ ∈ cell S H φ) {r M : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ convexHull ℝ S)
    (hupper : ∀ x ∈ Metric.closedBall x₀ r,
      lowerHeight S H x ≤ max (u.eval x) (v.eval x) + M)
    (e : E) (he : ‖e‖ = 1) :
    ⟪φ.grad, e⟫_ℝ ≤ max ⟪u.grad, e⟫_ℝ ⟪v.grad, e⟫_ℝ + M / r := by
  have hmem : x₀ + r • e ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, he, mul_one]
  have h := (support_le_lowerHeight hφ (hball hmem)).trans (hupper _ hmem)
  have hu₀ : u.eval x₀ ≤ φ.eval x₀ := support_le_lift hu (face_lift hx)
  have hv₀ : v.eval x₀ ≤ φ.eval x₀ := support_le_lift hv (face_lift hx)
  rw [eval_at_step, eval_at_step, eval_at_step] at h
  apply (sub_le_iff_le_add').1
  apply (le_div_iff₀ hr).2
  rcases le_total (u.eval x₀ + r * ⟪u.grad, e⟫_ℝ) (v.eval x₀ + r * ⟪v.grad, e⟫_ℝ) with hle | hle
  · rw [max_eq_right hle] at h
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right ⟪u.grad, e⟫_ℝ ⟪v.grad, e⟫_ℝ) hr.le]
  · rw [max_eq_left hle] at h
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left ⟪u.grad, e⟫_ℝ ⟪v.grad, e⟫_ℝ) hr.le]

private theorem near_segment {w A B : E} {K : ℝ} (hK : 0 ≤ K)
    (hdir : ∀ e : E, ‖e‖ = 1 → ⟪w, e⟫_ℝ ≤ max ⟪A, e⟫_ℝ ⟪B, e⟫_ℝ + K) :
    ∃ γ ∈ segment ℝ A B, ‖w - γ‖ ≤ K := by
  have hcompact : IsCompact (segment ℝ A B) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨γ, hγ, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨A, left_mem_segment ℝ A B⟩ hcompact.isComplete (convex_segment A B) w
  refine ⟨γ, hγ, ?_⟩
  by_cases hz : w - γ = 0
  · simpa [hz] using hK
  have hpos : 0 < ‖w - γ‖ := norm_pos_iff.mpr hz
  let e : E := ‖w - γ‖⁻¹ • (w - γ)
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, hpos.ne']
  have hn := (norm_eq_iInf_iff_real_inner_le_zero (convex_segment A B) hγ).mp hmin
  have hend (z : E) (hz : z ∈ segment ℝ A B) : ⟪z, e⟫_ℝ ≤ ⟪γ, e⟫_ℝ := by
    have hz' := hn z hz
    rw [real_inner_comm, inner_sub_left] at hz'
    simp only [e, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (sub_nonpos.mp hz') (inv_nonneg.mpr hpos.le)
  have H := (hdir e he).trans
    (add_le_add_left (max_le (hend A (left_mem_segment ℝ A B))
      (hend B (right_mem_segment ℝ A B))) K)
  have hh : ⟪w - γ, e⟫_ℝ ≤ K := by rw [inner_sub_left]; linarith
  change ⟪w - γ, ‖w - γ‖⁻¹ • (w - γ)⟫_ℝ ≤ K at hh
  rwa [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul] at hh

theorem two_supports (hφ : IsSupport S H φ) (hu : IsSupport S H u) (hv : IsSupport S H v)
    {x₀ : E} (hx : x₀ ∈ cell S H φ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hball : Metric.closedBall x₀ r ⊆ convexHull ℝ S)
    (hupper : ∀ x ∈ Metric.closedBall x₀ r,
      lowerHeight S H x ≤ max (u.eval x) (v.eval x) + M) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ IsSupport S H (combination a b u v) ∧
      ‖φ.grad - (combination a b u v).grad‖ ≤ M / r ∧
      ∀ p ∈ contacts S H φ, ∀ x ∈ S,
        gap H (combination a b u v) p ≤ gap H (combination a b u v) x + (M / r) * ‖p - x‖ := by
  obtain ⟨γ, ⟨a, b, ha, hb, hab, hγ⟩, hnorm⟩ :=
    near_segment (div_nonneg hM hr.le) (directional_bound hφ hu hv hx hr hball hupper)
  have hslope : ‖φ.grad - (combination a b u v).grad‖ ≤ M / r := by
    change ‖φ.grad - (a • u.grad + b • v.grad)‖ ≤ M / r
    rwa [hγ]
  exact ⟨a, b, ha, hb, hab, combination_support hu hv ha hb hab, hslope,
    fun _ hp _ hx' => gap_from_slope hφ hslope hp hx'⟩

theorem one_support (hφ : IsSupport S H φ) (hu : IsSupport S H u)
    {x₀ : E} (hx : x₀ ∈ cell S H φ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hball : Metric.closedBall x₀ r ⊆ convexHull ℝ S)
    (hupper : ∀ x ∈ Metric.closedBall x₀ r, lowerHeight S H x ≤ u.eval x + M) :
    ‖φ.grad - u.grad‖ ≤ M / r ∧
      ∀ p ∈ contacts S H φ, ∀ x ∈ S, gap H u p ≤ gap H u x + (M / r) * ‖p - x‖ := by
  have hdir := directional_bound hφ hu hu hx hr hball (by simpa using hupper)
  obtain ⟨γ, hγ, hslope⟩ := near_segment (div_nonneg hM hr.le) hdir
  have hγ' : γ = u.grad := by simpa using hγ
  subst γ
  exact ⟨hslope, fun _ hp _ hx' => gap_from_slope hφ hslope hp hx'⟩

end Crossings.SupportSlopes
