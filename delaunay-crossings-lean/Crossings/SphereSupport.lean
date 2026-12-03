-- Completing the square identifies affine lower supports of the paraboloid with empty balls.
import Crossings.SupportSlopes
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Monotone

noncomputable section

namespace Crossings.SphereSupport

open Set Crossings.SupportSlopes
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def height (x : E) : ℝ := ‖x‖ ^ 2

def powerPlane (c : E) (s : ℝ) : Plane E := ⟨(2 : ℝ) • c, s - ‖c‖ ^ 2⟩

def center (f : Plane E) : E := (2 : ℝ)⁻¹ • f.grad

def radiusSq (f : Plane E) : ℝ := ‖center f‖ ^ 2 + f.intercept

theorem recover_plane (f : Plane E) : powerPlane (center f) (radiusSq f) = f := by
  cases f
  simp [powerPlane, center, radiusSq, smul_smul]

theorem gap_eq_power (c x : E) (s : ℝ) :
    gap height (powerPlane c s) x = ‖x - c‖ ^ 2 - s := by
  simp only [gap, height, Plane.eval, powerPlane, real_inner_smul_left, norm_sub_sq_real,
    real_inner_comm x c]
  ring

theorem gap_eq_power_of_plane (f : Plane E) (x : E) :
    gap height f x = ‖x - center f‖ ^ 2 - radiusSq f := by
  simpa only [recover_plane] using gap_eq_power (center f) x (radiusSq f)

theorem support_iff_empty_ball (S : Set E) (c : E) {r : ℝ} (hr : 0 ≤ r) :
    IsSupport S height (powerPlane c (r ^ 2)) ↔ Disjoint S (Metric.ball c r) := by
  rw [Set.disjoint_left]
  constructor
  · intro h x hx hball
    have hn : 0 ≤ gap height (powerPlane c (r ^ 2)) x := sub_nonneg.mpr (h x hx)
    rw [gap_eq_power] at hn
    exact (not_lt.mpr ((sq_le_sq₀ hr (norm_nonneg _)).mp (sub_nonneg.mp hn)))
      (by simpa [Metric.mem_ball, dist_eq_norm] using hball)
  · intro h x hx
    have hn : r ≤ ‖x - c‖ := le_of_not_gt (fun hlt => h hx (by
      simpa [Metric.mem_ball, dist_eq_norm] using hlt))
    apply sub_nonneg.mp
    change 0 ≤ gap height (powerPlane c (r ^ 2)) x
    rw [gap_eq_power]
    exact sub_nonneg.mpr ((sq_le_sq₀ hr (norm_nonneg _)).mpr hn)

theorem contacts_eq_sphere (S : Set E) (c : E) {r : ℝ} (hr : 0 ≤ r) :
    contacts S height (powerPlane c (r ^ 2)) = S ∩ Metric.sphere c r := by
  ext x
  change (x ∈ S ∧ (powerPlane c (r ^ 2)).eval x = height x) ↔ x ∈ S ∧ dist x c = r
  rw [dist_eq_norm]
  apply and_congr_right
  intro _
  have H := gap_eq_power c x (r ^ 2)
  unfold gap at H
  rw [← sq_eq_sq₀ (norm_nonneg _) hr]
  constructor <;> intro heq <;> linarith

theorem radiusSq_nonneg_of_cell {S : Set E} {f : Plane E} {q : E}
    (hq : q ∈ cell S height f) : 0 ≤ radiusSq f := by
  obtain ⟨x, hx⟩ := (convexHull_nonempty_iff.mp ⟨q, hq⟩ : (contacts S height f).Nonempty)
  have hzero : gap height f x = 0 := sub_eq_zero.mpr hx.2.symm
  rw [gap_eq_power_of_plane] at hzero
  linarith [sq_nonneg ‖x - center f‖]

theorem mem_cell_iff_graph_mem {S : Set E} {H : E → ℝ} {f : Plane E}
    (hs : IsSupport S H f) (q : E) : q ∈ cell S H f ↔ (q, f.eval q) ∈ liftedHull S H := by
  refine ⟨face_lift, fun hq => ?_⟩
  let T : Set (E × ℝ) :=
    {z | f.eval z.1 ≤ z.2 ∧ (f.eval z.1 = z.2 → z.1 ∈ cell S H f)}
  have incl : (fun x => (x, H x)) '' S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hs x hx, fun heq => subset_convexHull ℝ _ ⟨hx, heq⟩⟩
  have conv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    by_cases ha₀ : a = 0
    · have hb₁ : b = 1 := by linarith
      simpa [ha₀, hb₁] using hy
    by_cases hb₀ : b = 0
    · have ha₁ : a = 1 := by linarith
      simpa [hb₀, ha₁] using hx
    have ha' := lt_of_le_of_ne ha (Ne.symm ha₀)
    have hb' := lt_of_le_of_ne hb (Ne.symm hb₀)
    change f.eval (a • x.1 + b • y.1) ≤ a * x.2 + b * y.2 ∧
      (f.eval (a • x.1 + b • y.1) = a * x.2 + b * y.2 → a • x.1 + b • y.1 ∈ cell S H f)
    rw [eval_at_mix _ _ _ hab]
    have hxa := mul_le_mul_of_nonneg_left hx.1 ha
    have hyb := mul_le_mul_of_nonneg_left hy.1 hb
    refine ⟨add_le_add hxa hyb, fun heq => ?_⟩
    apply (convex_convexHull ℝ _) _ _ ha hb hab
    · apply hx.2
      by_contra! hne
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx.1 hne) ha'
      linarith
    · apply hy.2
      by_contra! hne
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hy.1 hne) hb'
      linarith
  exact ((convexHull_min incl conv) hq).2 rfl

theorem lowerHeight_attained {S : Set E} {H : E → ℝ} {f : Plane E}
    (hs : IsSupport S H f) (hclosed : IsClosed (liftedHull S H)) {q : E}
    (hq : q ∈ convexHull ℝ S) : (q, lowerHeight S H q) ∈ liftedHull S H := by
  have hc : IsClosed {z : ℝ | (q, z) ∈ liftedHull S H} :=
    hclosed.preimage (continuous_const.prodMk continuous_id)
  exact hc.csInf_mem (fiber_nonempty hq) ⟨f.eval q, fun _ hz => support_le_lift hs hz⟩

theorem mem_cell_iff_support_attains {S : Set E} {H : E → ℝ} {f : Plane E}
    (hs : IsSupport S H f) (hclosed : IsClosed (liftedHull S H)) {q : E}
    (hq : q ∈ convexHull ℝ S) : q ∈ cell S H f ↔ f.eval q = lowerHeight S H q := by
  refine ⟨fun h => (lowerHeight_eq_on_cell hs h).symm, fun heq => ?_⟩
  apply (mem_cell_iff_graph_mem hs q).mpr
  rw [heq]
  exact lowerHeight_attained hs hclosed hq

theorem finite_liftedHull_closed {S : Set E} (hS : S.Finite) (H : E → ℝ) :
    IsClosed (liftedHull S H) :=
  (hS.image (fun p => (p, H p))).isClosed_convexHull ℝ

theorem compact_convexHull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {A : Set X} (hA : IsCompact A) : IsCompact (convexHull ℝ A) := by
  classical
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let P (k : ℕ) := (Fin k → Set.Icc (0 : ℝ) 1) × (Fin k → A)
  let B (k : ℕ) (z : P k) : X := ∑ i, (z.1 i : ℝ) • (z.2 i : X)
  let D (k : ℕ) : Set (P k) := {z | ∑ i, (z.1 i : ℝ) = 1}
  have hcompact (k : ℕ) : IsCompact (B k '' D k) := by
    have hc : IsClosed (D k) := isClosed_eq (by unfold P; fun_prop) continuous_const
    exact hc.isCompact.image (by unfold B P; fun_prop)
  let n := Module.finrank ℝ X + 1
  have hhull : convexHull ℝ A = ⋃ k : Fin (n + 1), B k.val '' D k.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, inst, z, w, hz, hind, hwpos, hw, hxw⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let _ := inst
      have hcard : Fintype.card ι ≤ n := hind.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le _))
      let e := Fintype.equivFin ι
      have hwle (i : ι) : w i ≤ 1 := by
        rw [← hw]
        exact Finset.single_le_sum (fun j _ => (hwpos j).le) (Finset.mem_univ i)
      let t : P (Fintype.card ι) :=
        (fun j => ⟨w (e.symm j), (hwpos _).le, hwle _⟩,
         fun j => ⟨z (e.symm j), hz ⟨_, rfl⟩⟩)
      apply Set.mem_iUnion.mpr
      refine ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hcard⟩, t, ?_, ?_⟩
      · change ∑ j, w (e.symm j) = 1
        exact (e.symm.sum_comp _).trans hw
      · change ∑ j, w (e.symm j) • z (e.symm j) = x
        exact (e.symm.sum_comp (fun i => w i • z i)).trans hxw
    · intro hx
      obtain ⟨k, t, ht, rfl⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype (fun i => (t.1 i : ℝ)) (fun i => (t.2 i : X))
        (fun i => (t.1 i).property.1) ht (fun i => (t.2 i).property) rfl
  rw [hhull]
  exact isCompact_iUnion (fun k => hcompact k.val)

theorem compact_liftedHull_closed [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsClosed (liftedHull S height) :=
  (compact_convexHull (hS.image (by unfold height; fun_prop))).isClosed

theorem lowerHeight_is_min_of_compact [FiniteDimensional ℝ E] {S : Set E}
    (hS : IsCompact S) {q : E} (hq : q ∈ convexHull ℝ S) :
    IsLeast {z : ℝ | (q, z) ∈ liftedHull S height} (lowerHeight S height q) := by
  let f : Plane E := ⟨0, 0⟩
  have hs : IsSupport S height f := by
    intro x _
    simp [f, Plane.eval, height]
  have hclosed := compact_liftedHull_closed hS
  have hc : IsClosed {z : ℝ | (q, z) ∈ liftedHull S height} :=
    hclosed.preimage (continuous_const.prodMk continuous_id)
  exact hc.isLeast_csInf (fiber_nonempty hq) ⟨f.eval q, fun _ hz => support_le_lift hs hz⟩

theorem supporting_ball_at_iff {S : Set E} {c q : E} {r : ℝ} (hr : 0 ≤ r)
    (hclosed : IsClosed (liftedHull S height)) (hq : q ∈ convexHull ℝ S) :
    (Disjoint S (Metric.ball c r) ∧ q ∈ convexHull ℝ (S ∩ Metric.sphere c r)) ↔
      IsSupport S height (powerPlane c (r ^ 2)) ∧
        (powerPlane c (r ^ 2)).eval q = lowerHeight S height q := by
  rw [← support_iff_empty_ball S c hr, ← contacts_eq_sphere S c hr]
  exact and_congr_right (fun hs => mem_cell_iff_support_attains hs hclosed hq)

theorem supporting_ball_of_plane {S : Set E} {f : Plane E} {q : E}
    (hs : IsSupport S height f) (hclosed : IsClosed (liftedHull S height))
    (hq : q ∈ convexHull ℝ S) (heq : f.eval q = lowerHeight S height q) :
    0 ≤ radiusSq f ∧ Disjoint S (Metric.ball (center f) (Real.sqrt (radiusSq f))) ∧
      q ∈ convexHull ℝ (S ∩ Metric.sphere (center f) (Real.sqrt (radiusSq f))) := by
  have hp := (mem_cell_iff_support_attains hs hclosed hq).mpr heq
  have hr := radiusSq_nonneg_of_cell hp
  refine ⟨hr, (supporting_ball_at_iff (Real.sqrt_nonneg _) hclosed hq).mpr ?_⟩
  simpa only [Real.sq_sqrt hr, recover_plane] using And.intro hs heq

theorem lowerHeight_convexOn {S : Set E} {H : E → ℝ} {f : Plane E}
    (hf : IsSupport S H f) (hclosed : IsClosed (liftedHull S H)) :
    ConvexOn ℝ (convexHull ℝ S) (lowerHeight S H) := by
  refine ⟨convex_convexHull ℝ S, ?_⟩
  intro x hx y hy a b ha hb hab
  have hlift := (convex_convexHull ℝ ((fun p => (p, H p)) '' S))
    (lowerHeight_attained hf hclosed hx) (lowerHeight_attained hf hclosed hy) ha hb hab
  apply csInf_le (show BddBelow {z : ℝ | (a • x + b • y, z) ∈ liftedHull S H} from
    ⟨f.eval _, fun _ hz => support_le_lift hf hz⟩)
  exact hlift

theorem lowerHeight_le_site {S : Set E} {H : E → ℝ} {f : Plane E}
    (hf : IsSupport S H f) {x : E} (hx : x ∈ S) : lowerHeight S H x ≤ H x := by
  exact csInf_le ⟨f.eval x, fun _ hz => support_le_lift hf hz⟩ (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)

def affineHeight (f : Plane E) : E →ᵃ[ℝ] ℝ :=
  (innerₛₗ ℝ f.grad).toAffineMap + AffineMap.const ℝ E f.intercept

theorem affineHeight_apply (f : Plane E) (x : E) : affineHeight f x = f.eval x := rfl

end Crossings.SphereSupport
