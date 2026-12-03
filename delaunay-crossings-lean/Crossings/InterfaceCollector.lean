-- Used in tetrahedra at fourth-order contacts on smooth curves and analytic links.
import Crossings.WindowSites
import Crossings.InterfaceCone
import Crossings.SphereSupport
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Metric

namespace Crossings.InterfaceCollector

theorem uniform_exclusion {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {g : X → ℝ} (hg : ContinuousOn g K) (hp : ∀ x ∈ K, 0 < g x)
    {B : ℝ} (hB : 0 < B) :
    ∃ t₀ > (0 : ℝ), ∀ t < t₀, ∀ x ∈ K, B*t < g x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨p, hmem, hmin⟩ := hK.exists_isMinOn h hg
  refine ⟨g p/B, div_pos (hp p hmem) hB, ?_⟩
  intro t ht x hx
  exact (mul_comm B t ▸ (lt_div_iff₀ hB).mp ht).trans_le (hmin hx)

theorem quadratic_localization {c H L D t x : ℝ} (hc : 0 < c) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (ineq : c*x^2 ≤ H*t^2 + L*t*(x+D*t)) :
    x ≤ (1 + (H + L*(1+D))/c)*t := by
  have hA : 0 ≤ H + L*(1+D) := by positivity
  by_cases hx : x ≤ t
  · exact hx.trans (by nlinarith [mul_nonneg (div_nonneg hA hc.le) ht])
  · have hxt : t ≤ x := le_of_not_ge hx
    have hxpos : 0 < x := ht.trans_lt (lt_of_not_ge hx)
    have bound : c*x^2 ≤ (H+L*(1+D))*t*x := by
      nlinarith [mul_nonneg (mul_nonneg hH ht) (sub_nonneg.mpr hxt),
        mul_nonneg (mul_nonneg (mul_nonneg hL hD) ht) (sub_nonneg.mpr hxt)]
    have hcx : c*x ≤ (H+L*(1+D))*t :=
      (mul_le_mul_iff_left₀ hxpos).mp (by nlinarith [bound] :
        (c*x)*x ≤ ((H+L*(1+D))*t)*x)
    have h' : x ≤ ((H+L*(1+D))/c)*t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith
    nlinarith

variable {E : Type*} [PseudoMetricSpace E]

theorem base_vertex_localization {p w o : E} {g : E → ℝ} {c H L D t : ℝ}
    (hc : 0 < c) (hH : 0 ≤ H) (hL : 0 ≤ L) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hquad : c*(dist p o)^2 ≤ g p) (hw : dist w o ≤ D*t)
    (hgw : g w ≤ H*t^2) (hcmp : g p ≤ g w + L*t*dist p w) :
    dist p o ≤ (1 + (H + L*(1+D))/c)*t := by
  apply quadratic_localization hc hH hL hD ht
  have hd : dist p w ≤ dist p o + D*t := (dist_triangle p o w).trans
    (add_le_add le_rfl (by simpa [dist_comm] using hw : dist o w ≤ D*t))
  exact hquad.trans (hcmp.trans (add_le_add hgw (mul_le_mul_of_nonneg_left hd (mul_nonneg hL ht))))

theorem endpoint_gap_transfer {p w : E} {g G z : E → ℝ} {α b B L Z t : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hZ : 0 ≤ Z)
    (hz : b ≤ z p) (hnonneg : 0 ≤ g p) (hupper : G p ≤ B*t)
    (hidP : G p = g p + α*z p) (hidW : G w = g w + α*z w)
    (hheight : z w - z p ≤ Z*dist p w) (hcmp : G p ≤ G w + L*t*dist p w) :
    α ≤ (B/b)*t ∧ g p ≤ g w + (L + (B/b)*Z)*t*dist p w := by
  have hweight : α ≤ (B/b)*t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left hz hα]
  refine ⟨hweight, ?_⟩
  have hshift := (mul_le_mul_of_nonneg_left hheight hα).trans
    (mul_le_mul_of_nonneg_right hweight (mul_nonneg hZ dist_nonneg))
  nlinarith

theorem endpoint_vertex_localization {p w o : E} {g G z : E → ℝ} {α b B L Z c H D t : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hB : 0 ≤ B) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hc : 0 < c) (hH : 0 ≤ H) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hz : b ≤ z p) (hupper : G p ≤ B*t)
    (hidP : G p = g p + α*z p) (hidW : G w = g w + α*z w)
    (hheight : z w - z p ≤ Z*dist p w) (hcmp : G p ≤ G w + L*t*dist p w)
    (hquad : c*(dist p o)^2 ≤ g p) (hw : dist w o ≤ D*t) (hgw : g w ≤ H*t^2) :
    dist p o ≤ (1 + (H + (L+(B/b)*Z)*(1+D))/c)*t := by
  have hgp : 0 ≤ g p := (mul_nonneg hc.le (sq_nonneg _)).trans hquad
  have ht' := endpoint_gap_transfer hb hα hZ hz hgp hupper hidP hidW hheight hcmp
  exact base_vertex_localization hc hH (by positivity) hD ht hquad hw hgw ht'.2

structure WindowConstants where
  curvature : ℝ
  witnessGap : ℝ
  slope : ℝ
  witnessDistance : ℝ
  curvature_pos : 0 < curvature
  witnessGap_nonneg : 0 ≤ witnessGap
  slope_nonneg : 0 ≤ slope
  witnessDistance_nonneg : 0 ≤ witnessDistance

noncomputable def WindowConstants.radiusFactor (u : WindowConstants) : ℝ :=
  1 + (u.witnessGap + u.slope*(1+u.witnessDistance))/u.curvature

def HasComparison (u : WindowConstants) {n : ℕ} (ω : Fin n → E) (o p : E) (t : ℝ) : Prop :=
  ∃ w ∈ range ω, ∃ g : E → ℝ,
    u.curvature*(dist p o)^2 ≤ g p ∧ dist w o ≤ u.witnessDistance*t ∧
    g w ≤ u.witnessGap*t^2 ∧ g p ≤ g w + u.slope*t*dist p w

theorem comparison_mem_collector (u : WindowConstants) {n : ℕ} {ω : Fin n → E} {o p : E} {t : ℝ}
    (ht : 0 ≤ t) (h : HasComparison u ω o p t) : p ∈ closedBall o (u.radiusFactor*t) := by
  obtain ⟨w, _, g, hquad, hw, hgap, hcmp⟩ := h
  exact base_vertex_localization u.curvature_pos u.witnessGap_nonneg u.slope_nonneg
    u.witnessDistance_nonneg ht hquad hw hgap hcmp

open MeasureTheory Crossings.Occupancy

theorem patches_of_contact_comparisons [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (cells : (Fin n → E) → Finset (Finset E))
    (u : WindowConstants) (δ J k : ℕ) (a A v₀ : ℝ)
    (charts : ∀ v : ℝ, 1/(n : ℝ) ≤ v → v ≤ v₀ →
      ∃ j ≤ J, ∃ (P : Fin j → Set E) (o : Fin k → E),
        (∀ i, MeasurableSet (P i) ∧ a*v ≤ μ.real (P i)) ∧
        (∀ i, μ.real (closedBall (o i) (u.radiusFactor*v^(1/(δ : ℝ)))) ≤ A*v) ∧
        ∀ ω, (∀ i, ω ∉ missed n (P i)) → ∀ s ∈ cells ω, ∀ p ∈ s,
          ∃ i, HasComparison u ω (o i) p (v^(1/(δ : ℝ)))) :
    SitePatches μ cells a ((k : ℝ)*A) v₀ J := by
  intro v hv hv₀
  obtain ⟨j, hj, P, o, hw, hm, hcmp⟩ := charts v hv hv₀
  let R := fun i => closedBall (o i) (u.radiusFactor*v^(1/(δ : ℝ)))
  refine ⟨j, hj, P, ⋃ i, R i, hw, MeasurableSet.iUnion (fun _ => isClosed_closedBall.measurableSet), ?_, ?_⟩
  · calc
      _ ≤ ∑ i, μ.real (R i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin k, A*v := Finset.sum_le_sum (fun i _ => hm i)
      _ = _ := by simp [mul_assoc]
  · intro ω hω s hs p hp
    obtain ⟨i, hi⟩ := hcmp ω hω s hs p hp
    exact mem_iUnion.mpr ⟨i, comparison_mem_collector u
      (Real.rpow_nonneg ((by positivity : 0 ≤ 1/(n : ℝ)).trans hv) _) hi⟩

open Crossings.SupportSlopes Crossings.SphereSupport

theorem two_cones_control_cell {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S D : Set F} (hS : S.Finite) {H : F → ℝ} {φ u v : Plane F}
    (hφ : IsSupport S H φ) (hu : IsSupport S H u) (hv : IsSupport S H v)
    {pos neg x₀ : F} (hp : pos ∈ S) (hn : neg ∈ S) (hx : x₀ ∈ cell S H φ)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r)
    (hbase : ∀ x ∈ D, x ∈ convexHull ℝ S ∧ u.eval x = v.eval x ∧
      lowerHeight S H x ≤ u.eval x + ε)
    (hpos : H pos ≤ u.eval pos + ε) (hneg : H neg ≤ v.eval neg + ε)
    (hcover : closedBall x₀ r ⊆ convexHull ℝ (insert pos D) ∪ convexHull ℝ (insert neg D)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ IsSupport S H (combination a b u v) ∧
      ‖φ.grad - (combination a b u v).grad‖ ≤ ε/r ∧
      ∀ p ∈ contacts S H φ, ∀ w ∈ S,
        gap H (combination a b u v) p ≤ gap H (combination a b u v) w + (ε/r)*‖p-w‖ := by
  have hsub (z : F) (hz : z ∈ S) : convexHull ℝ (insert z D) ⊆ convexHull ℝ S :=
    convexHull_min (insert_subset (subset_convexHull ℝ S hz) (fun x hx => (hbase x hx).1))
      (convex_convexHull ℝ S)
  apply two_supports hφ hu hv hx hr hε (hcover.trans (union_subset (hsub pos hp) (hsub neg hn)))
  intro x hxb
  exact (Crossings.crease_sandwich_on_interfaceCones (affineHeight u) (affineHeight v)
    (lowerHeight_convexOn hu (finite_liftedHull_closed hS H))
    (fun y hy => max_le (support_le_lowerHeight hu hy) (support_le_lowerHeight hv hy))
    hbase ⟨subset_convexHull ℝ S hp, (lowerHeight_le_site hu hp).trans hpos⟩
    ⟨subset_convexHull ℝ S hn, (lowerHeight_le_site hv hn).trans hneg⟩ (hcover hxb)).2

end Crossings.InterfaceCollector
