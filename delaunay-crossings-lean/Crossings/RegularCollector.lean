-- Localization of all the vertices of an occupied regular window.
import Crossings.InterfaceCollector

noncomputable section

namespace Crossings.RegularCollector

open Set Metric Crossings.SupportSlopes Crossings.SphereSupport Crossings.InterfaceCollector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem witness_interpolation {S : Set E} (hS : S.Finite) {H : E → ℝ}
    {u : Plane E} (hu : IsSupport S H u) {M : ℝ} {x : E}
    (hx : x ∈ convexHull ℝ {w ∈ S | gap H u w ≤ M}) :
    x ∈ convexHull ℝ S ∧ lowerHeight S H x ≤ u.eval x + M := by
  have hcv := lowerHeight_convexOn hu (finite_liftedHull_closed hS H)
  apply convexHull_min (t := {y | y ∈ convexHull ℝ S ∧ lowerHeight S H y ≤ u.eval y + M}) _ _ hx
  · intro w hw
    refine ⟨subset_convexHull ℝ S hw.1, (lowerHeight_le_site hu hw.1).trans ?_⟩
    have h := hw.2
    change H w - u.eval w ≤ M at h
    linarith
  · rintro v ⟨hv,hv'⟩ w ⟨hw,hw'⟩ a b ha hb hab
    refine ⟨hcv.1 hv hw ha hb hab, (hcv.2 hv hw ha hb hab).trans ?_⟩
    rw [eval_at_mix _ _ _ hab]
    change a * _ + b * _ ≤ _
    calc
      _ ≤ a*(u.eval v+M)+b*(u.eval w+M) :=
        add_le_add (mul_le_mul_of_nonneg_left hv' ha) (mul_le_mul_of_nonneg_left hw' hb)
      _ = _ := by linear_combination M * hab

theorem exists_gap_scale (A L D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t₀ > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) t₀, A*t^2 + L*t*D < η := by
  have hc : Continuous (fun t : ℝ => A*t^2 + L*t*D) := by fun_prop
  have hopen := (isOpen_Iio (a:=η)).preimage hc
  have h0 : (0:ℝ) ∈ (fun t : ℝ => A*t^2 + L*t*D) ⁻¹' Iio η := by simpa using hη
  obtain ⟨ρ,hρ,hin⟩ := Metric.isOpen_iff.mp hopen 0 h0
  exact ⟨ρ/2, by positivity, fun t ht => hin (by simpa [Real.dist_eq, abs_of_pos ht.1] using
    (lt_of_le_of_lt ht.2 (half_lt_self hρ)))⟩

theorem regular_cell_localization {ι : Type*} {S : Set E} (hS : S.Finite)
    {H : E → ℝ} {u φ : Plane E} (hu : IsSupport S H u) (hφ : IsSupport S H φ)
    {q x : E} {γ t A c H₀ D η : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hA : 0 ≤ A) (hc : 0 < c) (hH : 0 ≤ H₀)
    (hx : x ∈ cell S H φ) (hd : dist x q ≤ γ*t/2)
    (enc : closedBall q (γ*t) ⊆ convexHull ℝ {w ∈ S | gap H u w ≤ A*t^2})
    (diam : ∀ p ∈ S, ∀ w ∈ S, dist p w ≤ D)
    (small : A*t^2 + (2*A/γ)*t*D < η)
    (z : ι → E) (level : ι → ℝ)
    (cover : ∀ p ∈ S, gap H u p < η → ∃ i, level i + c*(dist p (z i))^2 ≤ gap H u p)
    (witness : ∀ i, ∃ w ∈ S, dist w (z i) ≤ t ∧ gap H u w ≤ level i + H₀*t^2) :
    ∀ p ∈ contacts S H φ, ∃ i, dist p (z i) ≤ (1+(H₀+(2*A/γ)*2)/c)*t := by
  have hscale : 0 < γ*t/2 := by positivity
  have hinner := closedBall_subset_closedBall' (x:=x) (y:=q)
    (show γ*t/2 + dist x q ≤ γ*t by linarith)
  have interp := fun y (hy : y ∈ closedBall x (γ*t/2)) =>
    witness_interpolation hS hu (enc (hinner hy))
  have hcmp := (one_support hφ hu hx hscale (mul_nonneg hA (sq_nonneg t))
    (fun y hy => (interp y hy).1) (fun y hy => (interp y hy).2)).2
  have hid : A*t^2/(γ*t/2) = (2*A/γ)*t := by field_simp
  rw [hid] at hcmp
  have hL : 0 ≤ 2*A/γ := by positivity
  obtain ⟨w, hw⟩ := convexHull_nonempty_iff.mp
    (show (convexHull ℝ {w ∈ S | gap H u w ≤ A*t^2}).Nonempty from
      ⟨q,enc (mem_closedBall_self (mul_nonneg hγ.le ht.le))⟩)
  intro p hp
  have gp : gap H u p < η := lt_of_le_of_lt
    ((hcmp p hp w hw.1).trans (by
      rw [← dist_eq_norm]
      exact add_le_add hw.2 (mul_le_mul_of_nonneg_left (diam p hp.1 w hw.1) (mul_nonneg hL ht.le)))) small
  obtain ⟨i, hi⟩ := cover p hp.1 gp
  obtain ⟨y, hy, hyd, hyp⟩ := witness i
  have hab := hcmp p hp y hy
  rw [← dist_eq_norm] at hab
  refine ⟨i, ?_⟩
  have hbound := base_vertex_localization (g:=fun v => gap H u v - level i) (D:=1)
    hc hH hL zero_le_one ht.le (by linarith : c*(dist p (z i))^2 ≤ gap H u p - level i)
    (by simpa using hyd : dist y (z i) ≤ 1*t)
    (by linarith : gap H u y - level i ≤ H₀*t^2)
    (by linarith)
  norm_num at hbound
  exact hbound

theorem common_segment_enclosure {S : Set E} {a b : E} {r : ℝ}
    (ha : closedBall a r ⊆ convexHull ℝ S) (hb : closedBall b r ⊆ convexHull ℝ S) :
    ∀ q ∈ segment ℝ a b, closedBall q r ⊆ convexHull ℝ S := by
  rintro q ⟨u,v,hu,hv,hs,rfl⟩ x hx
  let e := x - (u • a + v • b)
  have he : ‖e‖ ≤ r := by simpa [e, mem_closedBall, dist_eq_norm] using hx
  have hxa := ha (show a+e ∈ closedBall a r by simpa [mem_closedBall,dist_eq_norm] using he)
  have hxb := hb (show b+e ∈ closedBall b r by simpa [mem_closedBall,dist_eq_norm] using he)
  have h := (convex_convexHull ℝ S) hxa hxb hu hv hs
  rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hs, one_smul, show
    u • a + v • b + e = x by dsimp [e]; abel] at h

end Crossings.RegularCollector
