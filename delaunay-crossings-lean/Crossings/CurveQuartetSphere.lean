-- A slope change selects a physical circumsphere through two rear sites and two front sites.
import Crossings.CurveQuartet
import Crossings.SphereSupport
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section

namespace Crossings.CurveQuartetSphere

open Set Metric Crossings.SupportSlopes Crossings.SphereSupport Crossings.CurveQuartet
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def affineHeight (p : Plane E) : E →ᵃ[ℝ] ℝ :=
  (innerSL ℝ p.grad).toLinearMap.toAffineMap + AffineMap.const ℝ E p.intercept

theorem fourth_off_plane {A B : Plane E} {S : Set E} {x : E}
    (za : ∀ y ∈ S, gap height A y = 0) (zb : ∀ y ∈ S, gap height B y = 0)
    (different : gap height A x ≠ gap height B x) : x ∉ affineSpan ℝ S := by
  have eqS : S.EqOn (affineHeight A) (affineHeight B) := by
    intro y hy
    change A.eval y = B.eval y
    simp only [gap, sub_eq_zero] at za zb
    exact (za y hy).symm.trans (zb y hy)
  intro hx
  have eqx := AffineMap.eqOn_affineSpan eqS hx
  change A.eval x = B.eval x at eqx
  exact different (by unfold gap; rw [eqx])

private theorem on_sphere {A : Plane E} {x z : E} (hz : gap height A z = 0)
    (hx : gap height A x = 0) : x ∈ Metric.sphere (center A) (dist z (center A)) := by
  rw [mem_sphere, dist_eq_norm, dist_eq_norm]
  rw [gap_eq_power_of_plane] at hz hx
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private theorem nonpos_of_closed {A : Plane E} {x z : E} (hz : gap height A z = 0)
    (hx : x ∈ closedBall (center A) (dist z (center A))) : gap height A x ≤ 0 := by
  rw [mem_closedBall, dist_eq_norm, dist_eq_norm] at hx
  rw [gap_eq_power_of_plane] at hz ⊢
  linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx]

theorem localized_circumsphere
    {V : Set E} {J : Set ℝ} (conv : Convex ℝ J)
    (front plus minus : ℝ → E) (A : ℝ → Plane E) (τ : ℝ → ℝ)
    (d₁ d₂ : ℝ → ℝ → ℝ) {K f g l r a aR η C D B h : ℝ}
    (hK : 0 < K) (hf : f ∈ J) (hg : g ∈ J) (hfg : f < g)
    (ha : 0 ≤ a) (haR : 0 < aR) (hh : 0 < h) (hD : 0 ≤ D)
    (rearConst : C ≤ aR*D^2) (differentSites : plus l ≠ minus r)
    (three : ∀ k ∈ Icc 0 K, ∀ z ∈ ({plus l,minus r,front f} : Set E),
      gap height (A k) z = 0)
    (family : ContinuousOn (fun k => gap height (A k) (front g)) (Icc 0 K))
    (first : ∀ k ∈ Icc 0 K, ∀ u ∈ J, HasDerivAt
      (fun x => gap height (A k) (front x)) (d₁ k u) u)
    (second : ∀ k ∈ Icc 0 K, ∀ u ∈ J, HasDerivAt (d₁ k) (d₂ k u) u)
    (lo : ∀ u ∈ Ioo f g, 0 < d₁ 0 u) (hi : ∀ u ∈ Ioo f g, d₁ K u < 0)
    (lower : ∀ k ∈ Icc 0 K, ∀ u ∈ J, a*(u-τ k)^2-η ≤ d₂ k u)
    (margin : ∀ k ∈ Icc 0 K, ∀ v ∈ ({f,g} : Set ℝ), 0 < a*(v-τ k)^2/6-η/2)
    (shift : ∀ k ∈ Icc 0 K, |τ k-l| ≤ B*h ∧ |τ k-r| ≤ B*h)
    (rear : ∀ k ∈ Icc 0 K, ∀ u ∈ J, aR*(u-τ k)^2-C*h^2 ≤ gap height (A k) (plus u)
      ∧ aR*(u-τ k)^2-C*h^2 ≤ gap height (A k) (minus u))
    (outside : ∀ k ∈ Icc 0 K, ∀ x ∈ V, x ∉ front '' J ∪ plus '' J ∪ minus '' J →
      0 < gap height (A k) x) :
    front g ∉ affineSpan ℝ ({plus l,minus r,front f} : Set E) ∧
    ∃ k ∈ Ioo 0 K, ∃ ρ > (0:ℝ),
      ({plus l,minus r,front f,front g} : Set E) ⊆ Metric.sphere (center (A k)) ρ ∧
      V ∩ closedBall (center (A k)) ρ ⊆
        front '' (J ∩ Icc f g) ∪ plus '' {u ∈ J | |u-l| ≤ (D+B)*h} ∪
        minus '' {u ∈ J | |u-r| ≤ (D+B)*h} := by
  let F := fun k x => gap height (A k) (front x)
  have hj : Icc f g ⊆ J := conv.ordConnected.out hf hg
  have hk₀ : (0:ℝ) ∈ Icc 0 K := left_mem_Icc.mpr hK.le
  have hkK : K ∈ Icc 0 K := right_mem_Icc.mpr hK.le
  have zf (k) (hk : k ∈ Icc 0 K) : F k f = 0 := three k hk _ (by simp)
  have hf₁ (k) (hk : k ∈ Icc 0 K) : ContinuousOn (F k) (Icc f g) :=
    fun u hu => (first k hk u (hj hu)).continuousAt.continuousWithinAt
  have sl₀ (u) (hu : u ∈ Ioo f g) : 0 < deriv (F 0) u := by
    rw [(first 0 hk₀ _ (hj ⟨hu.1.le,hu.2.le⟩)).deriv]
    exact lo u hu
  have slK (u) (hu : u ∈ Ioo f g) : deriv (F K) u < 0 := by
    rw [(first K hkK _ (hj ⟨hu.1.le,hu.2.le⟩)).deriv]
    exact hi u hu
  obtain ⟨hlo,hhi,k,hk,zg⟩ := tilt_root hK hfg zf family (hf₁ 0 hk₀) (hf₁ K hkK) sl₀ slK
  refine ⟨fourth_off_plane (three 0 hk₀) (three K hkK) (ne_of_gt (lt_trans hhi hlo)),?_⟩
  have hkc : k ∈ Icc 0 K := ⟨hk.1.le,hk.2.le⟩
  let z := front f
  let ρ := dist z (center (A k))
  have hz : gap height (A k) z = 0 := zf k hkc
  have all : ({plus l,minus r,front f,front g} : Set E) ⊆ Metric.sphere (center (A k)) ρ := by
    intro x hx
    apply on_sphere hz
    rcases hx with hx | hx | hx | hx
    · exact hx ▸ three k hkc _ (by simp)
    · exact hx ▸ three k hkc _ (by simp)
    · exact hx ▸ hz
    · exact (mem_singleton_iff.mp hx) ▸ zg
  have hρ : 0 < ρ := by
    by_contra! hn
    have he : ρ = 0 := le_antisymm hn dist_nonneg
    have hplus := all (show plus l ∈ ({plus l,minus r,front f,front g}:Set E) by simp)
    have hminus := all (show minus r ∈ ({plus l,minus r,front f,front g}:Set E) by simp)
    rw [he,Metric.sphere_zero] at hplus hminus
    exact differentSites ((mem_singleton_iff.mp hplus).trans (mem_singleton_iff.mp hminus).symm)
  refine ⟨k,hk,ρ,hρ,all,?_⟩
  intro x hx
  have hp : gap height (A k) x ≤ 0 := nonpos_of_closed hz hx.2
  have inArc : x ∈ front '' J ∪ plus '' J ∪ minus '' J := by
    by_contra hno
    exact (not_lt.mpr hp) (outside k hkc x hx.1 hno)
  rcases inArc with (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩) | ⟨u,hu,rfl⟩
  · apply Or.inl ∘ Or.inl
    refine ⟨u,⟨hu,?_⟩,rfl⟩
    obtain ⟨_,_,ex⟩ := front_exclusion conv ha (first k hkc) (second k hkc) (lower k hkc)
      hf hg hfg (zf k hkc) zg (margin k hkc _ (by simp)) (margin k hkc _ (by simp))
    exact ⟨le_of_not_gt (fun ht => (not_lt.mpr hp) (ex u hu (Or.inl ht))),
      le_of_not_gt (fun ht => (not_lt.mpr hp) (ex u hu (Or.inr ht)))⟩
  · exact Or.inl (Or.inr ⟨u,⟨hu,rear_guard haR hD hh rearConst (shift k hkc).1 (rear k hkc u hu).1 hp⟩,rfl⟩)
  · exact Or.inr ⟨u,⟨hu,rear_guard haR hD hh rearConst (shift k hkc).2 (rear k hkc u hu).2 hp⟩,rfl⟩

theorem isolated_quartet_cell {V S F W : Set E} {c : E} {r : ℝ} (hr : 0 ≤ r)
    (sample : S ⊆ V) (marked : F ⊆ S) (through : F ⊆ Metric.sphere c r)
    (localized : V ∩ closedBall c r ⊆ W) (isolated : S ∩ W ⊆ F) :
    S ∩ closedBall c r = F ∧ Disjoint S (ball c r) ∧
    ∀ y, y ∈ convexHull ℝ F ↔ (y,(powerPlane c (r^2)).eval y) ∈ liftedHull S height := by
  have clip : S ∩ closedBall c r = F := Set.Subset.antisymm
    (fun x hx => isolated ⟨hx.1,localized ⟨sample hx.1,hx.2⟩⟩)
    (fun x hx => ⟨marked hx,sphere_subset_closedBall (through hx)⟩)
  have disj : Disjoint S (ball c r) := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    have hF : x ∈ F := clip ▸ (show x ∈ S ∩ closedBall c r from ⟨hx,ball_subset_closedBall hb⟩)
    exact (ne_of_lt (mem_ball.mp hb)) (mem_sphere.mp (through hF))
  have sphereEq : S ∩ Metric.sphere c r = F := Set.Subset.antisymm
    (fun x hx => clip ▸ (show x ∈ S ∩ closedBall c r from ⟨hx.1,sphere_subset_closedBall hx.2⟩))
    (fun x hx => ⟨marked hx,through hx⟩)
  have cellEq : cell S height (powerPlane c (r^2)) = convexHull ℝ F := by
    rw [cell,contacts_eq_sphere S c hr,sphereEq]
  refine ⟨clip,disj,fun y => ?_⟩
  simpa only [cellEq] using mem_cell_iff_graph_mem ((support_iff_empty_ball S c hr).mpr disj) y

omit [InnerProductSpace ℝ E] in

theorem open_front {V W : Set E} {front : ℝ → E} {J : Set ℝ} {c : E} {r f g : ℝ}
    (touchedF : front f ∈ Metric.sphere c r) (touchedG : front g ∈ Metric.sphere c r)
    (closed : V ∩ closedBall c r ⊆ front '' (J ∩ Icc f g) ∪ W) :
    V ∩ ball c r ⊆ front '' (J ∩ Ioo f g) ∪ W := by
  intro x hx
  rcases closed ⟨hx.1,ball_subset_closedBall hx.2⟩ with ⟨u,hu,rfl⟩ | rest
  · apply Or.inl
    have notAt (v) (touched : front v ∈ Metric.sphere c r) : u ≠ v := by
      rintro rfl
      exact (ne_of_lt (mem_ball.mp hx.2)) (mem_sphere.mp touched)
    exact ⟨u,⟨hu.1,lt_of_le_of_ne hu.2.1 (notAt f touchedF).symm,
      lt_of_le_of_ne hu.2.2 (notAt g touchedG)⟩,rfl⟩
  · exact Or.inr rest

end Crossings.CurveQuartetSphere
