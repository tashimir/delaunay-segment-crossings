-- Used in window estimates for regular contacts.
import Crossings.InterfaceCollector
import Crossings.UniformFrame

namespace Crossings.InterfaceDisk

open Set Metric Crossings.SupportSlopes Crossings.SphereSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem cut_gap (z : E →ₗ[ℝ] ℝ) {S : Set E} {H : E → ℝ} {u : Plane E}
    (hS : S.Finite) (hu : IsSupport S H u) {X Y : E} (hX : X ∈ S) (hY : Y ∈ S)
    (hx : 0 ≤ z X) (hy : z Y ≤ -1) {ε B G M : ℝ}
    (he : 0 ≤ ε) (hG : 0 ≤ G) (hB : z X ≤ B) (hM : ‖Y-X‖ ≤ M)
    (hgX : gap H u X ≤ ε) (hgY : gap H u Y ≤ G) :
    ∃ w, z w = 0 ∧ ‖w-X‖ ≤ B*M ∧ w ∈ convexHull ℝ S ∧
      lowerHeight S H w ≤ u.eval w + (ε+B*G) := by
  obtain ⟨a, ha, w, rfl, hzero, _, hdist, hbudget⟩ := exists_cut_at_interface z hx hy
  have hxK := subset_convexHull ℝ S hX
  have hyK := subset_convexHull ℝ S hY
  have h₁ : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hs : 1-a+a = 1 := by ring
  have hheight := (lowerHeight_convexOn hu (finite_liftedHull_closed hS H)).2
    hxK hyK h₁ ha.1 hs
  have hcost := hbudget (gap H u X) (gap H u Y) ε G he hG hgX hgY
  refine ⟨_, hzero, hdist.trans (mul_le_mul hB hM (norm_nonneg _) (hx.trans hB)),
    convex_convexHull ℝ S hxK hyK h₁ ha.1 hs, ?_⟩
  rw [eval_at_mix u _ _ hs]
  simp only [smul_eq_mul] at hheight
  unfold gap at hcost
  linarith [mul_le_mul_of_nonneg_right hB hG, mul_le_mul_of_nonneg_left (lowerHeight_le_site hu hX) h₁,
    mul_le_mul_of_nonneg_left (lowerHeight_le_site hu hY) ha.1]

theorem sampled_disk (z : E →ₗ[ℝ] ℝ) {S : Set E} {H : E → ℝ} {u v : Plane E}
    (hS : S.Finite) (hu : IsSupport S H u)
    (heq : ∀ w, z w = 0 → u.eval w = v.eval w)
    {pos neg : E} (hp : pos ∈ S) (hn : neg ∈ S) (hzp : 1 ≤ z pos) (hzn : z neg ≤ -1)
    {ι : Type*} [Finite ι] (frame : ι → z.ker) (site : ι → E)
    {r η B M ε G : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hframe : closedBall 0 r ⊆ convexHull ℝ (range frame))
    (hsite : ∀ i, site i ∈ S ∧ ‖site i - (frame i : E)‖ ≤ η ∧
      |z (site i)| ≤ B ∧ gap H u (site i) ≤ ε ∧
      ‖pos - site i‖ ≤ M ∧ ‖neg - site i‖ ≤ M)
    (hcross : gap H u pos ≤ G ∧ gap H u neg ≤ G) :
    ∀ w ∈ interfaceDisk z (r - (η+B*M)), w ∈ convexHull ℝ S ∧
      u.eval w = v.eval w ∧ lowerHeight S H w ≤ u.eval w + (ε+B*G) := by
  classical
  have cuts (i : ι) : ∃ w : z.ker, ‖frame i-w‖ ≤ η+B*M ∧ (w : E) ∈ convexHull ℝ S ∧
      lowerHeight S H w ≤ u.eval w + (ε+B*G) := by
    obtain ⟨hX, hnear, habs, hgap, hMp, hMn⟩ := hsite i
    have pick : ∃ w, z w = 0 ∧ ‖w-site i‖ ≤ B*M ∧ w ∈ convexHull ℝ S ∧
        lowerHeight S H w ≤ u.eval w + (ε+B*G) := by
      by_cases hside : 0 ≤ z (site i)
      · exact cut_gap z hS hu hX hn hside hzn hε hG (abs_le.mp habs).2 hMn hgap hcross.2
      · obtain ⟨w, hw, rest⟩ := cut_gap (-z) hS hu hX hp
          (by change 0 ≤ -z (site i); linarith) (by change -z pos ≤ -1; linarith) hε hG
          (by change -z (site i) ≤ B; linarith [(abs_le.mp habs).1]) hMp hgap hcross.1
        exact ⟨w, by simpa using hw, rest⟩
    obtain ⟨w, hw, hd, hm, hU⟩ := pick
    refine ⟨⟨w, hw⟩, ?_, hm, hU⟩
    change ‖(frame i : E) - w‖ ≤ _
    exact (norm_sub_le_norm_sub_add_norm_sub _ (site i) _).trans
      (add_le_add (by simpa only [norm_sub_rev (frame i : E) (site i)] using hnear) (by simpa only [norm_sub_rev (site i) w] using hd))
  choose cut hdist hmem hupper using cuts
  have hball := closedBall_subset_convexHull_of_perturbation hr (finite_range cut) hframe
    (by rintro _ ⟨i,rfl⟩; exact ⟨cut i, mem_range_self i, hdist i⟩)
  let F := lowerHeight S H
  have hconv := lowerHeight_convexOn hu (finite_liftedHull_closed hS H)
  have haff : ConcaveOn ℝ (convexHull ℝ S) (affineHeight u : E → ℝ) :=
    ⟨hconv.1, fun _ _ _ _ _ _ _ _ hab => (Convex.combo_affine_apply hab).ge⟩
  let good := {y ∈ convexHull ℝ S | (F - (affineHeight u : E → ℝ)) y ≤ ε+B*G}
  have hgood : Convex ℝ good := (hconv.sub haff).convex_le _
  have hcuts : range cut ⊆ z.ker.subtype ⁻¹' good := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hmem i, sub_le_iff_le_add'.2 (hupper i)⟩
  intro w hw
  let k : z.ker := ⟨w, hw.1⟩
  have hk : k ∈ closedBall 0 (r - (η+B*M)) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw.2
  have hm := convexHull_min hcuts (hgood.linear_preimage z.ker.subtype) (hball hk)
  exact ⟨hm.1, heq _ hw.1, sub_le_iff_le_add'.1 hm.2⟩

structure PhysicalFrame (z : E →ₗ[ℝ] ℝ) (S : Set E) (H : E → ℝ) (u v : Plane E)
    (R B D G K M t : ℝ) where
  pos : E
  neg : E
  pos_mem : pos ∈ S
  neg_mem : neg ∈ S
  height_pos : 1 ≤ z pos
  height_neg : z neg ≤ -1
  norm_pos : ‖pos‖ ≤ M
  norm_neg : ‖neg‖ ≤ M
  count : ℕ
  frame : Fin count → z.ker
  site : Fin count → E
  encloses : closedBall 0 (R*t) ⊆ convexHull ℝ (range frame)
  base : ∀ i, site i ∈ S ∧ ‖site i - (frame i : E)‖ ≤ (R / 4)*t ∧
    |z (site i)| ≤ B*t^2 ∧ gap H u (site i) ≤ K*t^2 ∧
    ‖pos - site i‖ ≤ D ∧ ‖neg - site i‖ ≤ D
  tip_gap : gap H u pos ≤ K*t^2 ∧ gap H v neg ≤ K*t^2
  cross_gap : gap H u pos ≤ G ∧ gap H u neg ≤ G

theorem sampled_cones {R A B D G K M C : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ∃ b > (0:ℝ), ∃ μ₀ > (0:ℝ), ∃ t₀ > (0:ℝ),
    ∀ (z : E →ₗ[ℝ] ℝ), (∀ w, |z w| ≤ A*‖w‖) →
    ∀ {t μ : ℝ}, t ∈ Ioc 0 t₀ → μ ∈ Icc 0 μ₀ →
    ∀ {S : Set E} {H : E → ℝ} {u v : Plane E}, S.Finite →
      IsSupport S H u →
      (∀ w, z w = 0 → u.eval w = v.eval w) →
      ∀ (W : PhysicalFrame z S H u v R B D G K M t) (p : E),
      (‖p - W.pos‖ ≤ C*t ∨ ‖p - W.neg‖ ≤ C*t) →
      (∀ x ∈ interfaceDisk z ((R/2)*t), x ∈ convexHull ℝ S ∧
        u.eval x = v.eval x ∧ lowerHeight S H x ≤ u.eval x + (K+B*G)*t^2) ∧
      H W.pos ≤ u.eval W.pos + (K+B*G)*t^2 ∧
      H W.neg ≤ v.eval W.neg + (K+B*G)*t^2 ∧
      closedBall (μ • p) (b*t) ⊆ convexHull ℝ (insert W.pos (interfaceDisk z ((R/2)*t))) ∪
        convexHull ℝ (insert W.neg (interfaceDisk z ((R/2)*t))) := by
  obtain ⟨b,hb,μ₀,hμ₀,hcover⟩ := exists_uniform_closedBall_subset_interfaceCones
    (E := E) hA hM hC (half_pos hR)
  have hd : 0 < 4*(1+B*D) := by positivity
  refine ⟨b,hb,μ₀,hμ₀,min 1 (R/(4*(1+B*D))),lt_min zero_lt_one (div_pos hR hd),?_⟩
  intro z hz t μ ht hμ S H u v hS hu heq W p hp
  have ht₁ := ht.2.trans (min_le_left _ _)
  have hsmall := (le_div_iff₀ hd).mp (ht.2.trans (min_le_right _ _))
  have hquad : (R/2)*t ≤ R*t - ((R/4)*t + (B*t^2)*D) := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall ht.1.le, sq_nonneg t]
  have hdisk := sampled_disk z hS hu heq W.pos_mem W.neg_mem W.height_pos W.height_neg
    W.frame W.site (mul_pos hR ht.1) (mul_nonneg hK (sq_nonneg t)) hG W.encloses W.base W.cross_gap
  have hbase : ∀ x ∈ interfaceDisk z ((R/2)*t), x ∈ convexHull ℝ S ∧
      u.eval x = v.eval x ∧ lowerHeight S H x ≤ u.eval x+(K+B*G)*t^2 := by
    intro x h
    obtain ⟨hm,he,hU⟩ := hdisk x ⟨h.1,h.2.trans hquad⟩
    exact ⟨hm,he,by linarith only [hU]⟩
  have htip (x : E) (L : Plane E) (hg : gap H L x ≤ K*t^2) :
      H x ≤ L.eval x + (K+B*G)*t^2 := by
    unfold gap at hg
    nlinarith [mul_nonneg (mul_nonneg hB hG) (sq_nonneg t)]
  refine ⟨hbase, htip _ _ W.tip_gap.1, htip _ _ W.tip_gap.2, ?_⟩
  rcases hp with hp | hn
  · exact hcover z hz W.height_pos W.height_neg W.norm_pos W.norm_neg hp hμ.1 hμ.2 ht.1.le ht₁
  · have hz' : ∀ w, |(-z) w| ≤ A*‖w‖ := by simpa using hz
    have hpos : 1 ≤ (-z) W.neg := by change 1 ≤ -z W.neg; linarith [W.height_neg]
    have hneg : (-z) W.pos ≤ -1 := by change -z W.pos ≤ -1; linarith [W.height_pos]
    have hc := hcover (-z) hz' hpos hneg W.norm_neg W.norm_pos hn hμ.1 hμ.2 ht.1.le ht₁
    simpa only [interfaceDisk_neg, union_comm] using hc

theorem sampled_cones_control_cell {R A B D G K M C : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ∃ b > (0:ℝ), ∃ μ₀ > (0:ℝ), ∃ t₀ > (0:ℝ),
    ∀ (z : E →ₗ[ℝ] ℝ), (∀ w, |z w| ≤ A*‖w‖) →
    ∀ {t μ : ℝ}, t ∈ Ioc 0 t₀ → μ ∈ Icc 0 μ₀ →
    ∀ {S : Set E} {H : E → ℝ} {u v φ : Plane E}, S.Finite →
      IsSupport S H u → IsSupport S H v → IsSupport S H φ →
      (∀ w, z w = 0 → u.eval w = v.eval w) →
      ∀ (W : PhysicalFrame z S H u v R B D G K M t) (p : E),
      ‖p - W.pos‖ ≤ C*t → μ • p ∈ cell S H φ →
      ∃ a b' : ℝ, 0 ≤ a ∧ 0 ≤ b' ∧ a+b'=1 ∧ IsSupport S H (combination a b' u v) ∧
        ‖φ.grad - (combination a b' u v).grad‖ ≤ ((K+B*G)/b)*t ∧
        ∀ x ∈ contacts S H φ, ∀ w ∈ S,
          gap H (combination a b' u v) x ≤ gap H (combination a b' u v) w +
            (((K+B*G)/b)*t)*‖x-w‖ := by
  obtain ⟨b,hb,μ₀,hμ₀,t₀,ht₀,henclose⟩ := sampled_cones (E:=E) hR hA hB hD hG hK hM hC
  refine ⟨b,hb,μ₀,hμ₀,t₀,ht₀,?_⟩
  intro z hz t μ ht hμ S H u v φ hS hu hv hφ heq W p hp hx
  obtain ⟨hbase,hp',hn',hc⟩ := henclose z hz ht hμ hS hu heq W p (Or.inl hp)
  have hout := InterfaceCollector.two_cones_control_cell hS hφ hu hv W.pos_mem W.neg_mem hx
    (mul_nonneg (add_nonneg hK (mul_nonneg hB hG)) (sq_nonneg t)) (mul_pos hb ht.1)
    hbase hp' hn' hc
  have hs : (K+B*G)*t^2/(b*t) = ((K+B*G)/b)*t := by
    field_simp [hb.ne', ht.1.ne']
  simpa only [hs] using hout

end Crossings.InterfaceDisk
