-- The deterministic conclusion of the slice-window lemma for a curved axial height.
import Crossings.SliceEnclosure
import Mathlib.Analysis.Calculus.Taylor

noncomputable section

namespace Crossings.SliceLocalization

open Set Metric Crossings.SupportSlopes Crossings.SliceWindow Crossings.SliceEnclosure
open scoped InnerProductSpace Topology

theorem quadratic_tangent (h : ℝ → ℝ) {l r v w c C : ℝ}
    (hs : ContDiffOn ℝ 2 h (Icc l r)) (hv : v ∈ Ioo l r) (hw : w ∈ Icc l r)
    (bounds : ∀ z ∈ Ioo l r, c ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ C) :
    c/2*(w-v)^2 ≤ h w-h v-deriv h v*(w-v) ∧ h w-h v-deriv h v*(w-v) ≤ C/2*(w-v)^2 := by
  by_cases he : v=w
  · simp [he]
  have vi : v ∈ Icc l r := ⟨hv.1.le,hv.2.le⟩
  have sub : uIcc v w ⊆ Icc l r := uIcc_subset_Icc vi hw
  have ds : DifferentiableAt ℝ h v :=
    (hs.contDiffAt (Icc_mem_nhds hv.1 hv.2)).differentiableAt (by norm_num)
  have dd := ds.derivWithin (uniqueDiffOn_uIcc he v left_mem_uIcc)
  obtain ⟨z,hz,ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) he (hs.mono sub)
  have hlow : l < z ∧ z < r := by
    rcases lt_or_gt_of_ne he with hh | hh
    · rw [uIoo_of_lt hh] at hz
      exact ⟨lt_trans hv.1 hz.1, lt_of_lt_of_le hz.2 hw.2⟩
    · rw [uIoo_of_gt hh] at hz
      exact ⟨lt_of_le_of_lt hw.1 hz.1,lt_trans hz.2 hv.2⟩
  have hh := bounds z hlow
  have poly : taylorWithinEval h 1 (uIcc v w) v w = h v+(w-v)*deriv h v := by
    rw [show (1:ℕ) = 0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval]
    simp [iteratedDerivWithin_one,dd]
  rw [poly] at ht
  norm_num [Nat.factorial] at ht
  constructor
  · nlinarith only [ht,mul_le_mul_of_nonneg_right hh.1 (sq_nonneg (w-v))]
  · nlinarith only [ht,mul_le_mul_of_nonneg_right hh.2 (sq_nonneg (w-v))]

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def tangent (e : E) (h : ℝ → ℝ) (v : ℝ) : Plane E :=
  ⟨deriv h v • e,h v-deriv h v*v⟩

theorem tangent_gap (e : E) (h : ℝ → ℝ) (v : ℝ) (p : E) :
    gap (fun p => h ⟪e,p⟫_ℝ) (tangent e h v) p =
      h ⟪e,p⟫_ℝ-h v-deriv h v*(⟪e,p⟫_ℝ-v) := by
  simp only [gap,tangent,Plane.eval,real_inner_smul_left]
  ring

theorem occupied_rows_uniform (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] W) (e : E)
    (hx : ∀ p, x p=⟪e,p⟫_ℝ) (hinj : Function.Injective (x.prod y))
    (cx : Continuous x) (cy : Continuous y) {l r m M R B : ℝ}
    (hm : 0<m)
    (hR : 0<R) (hR₁ : R≤1) (hB : 0≤B) :
    ∃ D > (0:ℝ), ∀ h : ℝ→ℝ, ContDiffOn ℝ 2 h (Icc l r) →
      (∀ z ∈ Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M) → ∀ (q : E), x q ∈ Ioo l r → ∀ {t : ℝ}, 0<t →
      ∀ (S : Set E), S.Finite → (∀ p ∈ S, x p ∈ Icc l r ∧ ‖y p-y q‖ ≤ B) →
      ∀ (F : Set W), closedBall 0 R ⊆ convexHull ℝ F →
      (∀ a ∈ ({-1,1} : Set ℝ), ∀ w ∈ F, ∃ p ∈ S, ‖(a,w)-scaled x y q t p‖ ≤ R/4) →
      box x y q (R/4) t ⊆ interior (convexHull ℝ S) ∧
      ∀ φ : Plane E, IsSupport S (fun p => h (x p)) φ →
        (cell S (fun p => h (x p)) φ ∩ box x y q (R/4) t).Nonempty →
        ∀ p ∈ contacts S (fun p => h (x p)) φ, |x p-x q| ≤ D*t := by
  let ρ := R/4
  have hr : 0<ρ := by dsimp [ρ]; positivity
  have hm' : 0<m/2 := by positivity
  obtain ⟨D,hD,localize⟩ := axial_localization x y (K:=2*M) hr hB hm'
  refine ⟨D,hD,?_⟩
  intro h hs bounds q hq t ht S hS within F fiber reps
  let T := {p ∈ S | |x p-x q| ≤ 2*t}
  have tsub : T ⊆ S := fun _ hp => hp.1
  have reps' : ∀ a ∈ ({-1,1} : Set ℝ), ∀ w ∈ F,
      ∃ p ∈ T, ‖(a,w)-scaled x y q t p‖ ≤ R/4 := by
    intro a ha w hw
    obtain ⟨p,hp,near⟩ := reps a ha w hw
    have co : |a-(x p-x q)/t| ≤ R/4 := (le_max_left ..).trans near
    have absa : |a| = 1 := by rcases ha with ha|ha <;> simp_all
    have val : |(x p-x q)/t| ≤ 2 := by
      have := abs_sub_le ((x p-x q)/t) a 0
      rw [sub_zero,sub_zero,abs_sub_comm ((x p-x q)/t),absa] at this
      linarith
    refine ⟨p,⟨hp,?_⟩,near⟩
    simpa [abs_div,abs_of_pos ht,div_le_iff₀ ht] using val
  have enc := enclosure x y hinj q ht hR hR₁ F T (hS.subset tsub) fiber reps'
  have cover : box x y q (2*ρ) t ⊆ convexHull ℝ T := by
    intro p hp
    apply enc
    have hle : 2*ρ ≤ R-R/4 := by dsimp [ρ]; linarith
    exact ⟨hp.1.trans (mul_le_mul_of_nonneg_right hle ht.le),hp.2.trans hle⟩
  refine ⟨interior_enclosure cx cy q ht hr (cover.trans (convexHull_mono tsub)),?_⟩
  intro φ hφ meeting
  let u := tangent e h (x q)
  have qs (p : E) (hp : p ∈ S) :
      m/2*(x p-x q)^2 ≤ gap (fun p => h (x p)) u p ∧
      gap (fun p => h (x p)) u p ≤ M/2*(x p-x q)^2 := by
    have eq : gap (fun p => h (x p)) u p = h (x p)-h (x q)-deriv h (x q)*(x p-x q) := by
      rw [show (fun p => h (x p)) = (fun p => h ⟪e,p⟫_ℝ) by funext w;rw [hx]]
      rw [tangent_gap,← hx]
    rw [eq]
    exact quadratic_tangent h hs hq (within p hp).1 bounds
  have hu : IsSupport S (fun p => h (x p)) u := by
    intro p hp
    exact sub_nonneg.mp ((mul_nonneg hm'.le (sq_nonneg _)).trans (qs p hp).1)
  have hM : 0≤M := hm.le.trans ((bounds _ hq).1.trans (bounds _ hq).2)
  have costs (p : E) (hp : p ∈ T) : gap (fun p => h (x p)) u p ≤ (2*M)*t^2 := by
    refine (qs p hp.1).2.trans ?_
    have hh : (x p-x q)^2 ≤ (2*t)^2 := by
      rw [← sq_abs (x p-x q)]
      exact pow_le_pow_left₀ (abs_nonneg _) hp.2 2
    nlinarith only [mul_le_mul_of_nonneg_left hh hM]
  exact localize q ht hu hφ tsub (fun p hp => (qs p hp).1)
    (fun p hp => (within p hp).2) costs cover meeting

theorem occupied_rows (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] W) (e : E)
    (hx : ∀ p, x p=⟪e,p⟫_ℝ) (hinj : Function.Injective (x.prod y))
    (cx : Continuous x) (cy : Continuous y) (h : ℝ → ℝ) {l r m M R B : ℝ}
    (hs : ContDiffOn ℝ 2 h (Icc l r)) (hm : 0<m)
    (bounds : ∀ z ∈ Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M)
    (hR : 0<R) (hR₁ : R≤1) (hB : 0≤B) :
    ∃ D > (0:ℝ), ∀ (q : E), x q ∈ Ioo l r → ∀ {t : ℝ}, 0<t →
      ∀ (S : Set E), S.Finite → (∀ p ∈ S, x p ∈ Icc l r ∧ ‖y p-y q‖ ≤ B) →
      ∀ (F : Set W), closedBall 0 R ⊆ convexHull ℝ F →
      (∀ a ∈ ({-1,1} : Set ℝ), ∀ w ∈ F, ∃ p ∈ S, ‖(a,w)-scaled x y q t p‖ ≤ R/4) →
      box x y q (R/4) t ⊆ interior (convexHull ℝ S) ∧
      ∀ φ : Plane E, IsSupport S (fun p => h (x p)) φ →
        (cell S (fun p => h (x p)) φ ∩ box x y q (R/4) t).Nonempty →
        ∀ p ∈ contacts S (fun p => h (x p)) φ, |x p-x q| ≤ D*t := by
  obtain ⟨D,hD,work⟩ := occupied_rows_uniform x y e hx hinj cx cy (l:=l) (r:=r) (M:=M) hm hR hR₁ hB
  exact ⟨D,hD,work h hs bounds⟩

end Crossings.SliceLocalization
