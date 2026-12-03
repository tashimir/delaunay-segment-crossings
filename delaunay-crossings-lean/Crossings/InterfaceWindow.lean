-- From two-sided geometric witnesses to the random Delaunay count in one ball.
import Crossings.InterfaceLocalization
import Crossings.RegularTheorem

noncomputable section

namespace Crossings.InterfaceWindow

open Set Metric MeasureTheory Crossings.Occupancy Crossings.SupportSlopes Crossings.SphereSupport
open Crossings.SegmentCount Crossings.WindowWalk Crossings.RegularPatches Crossings.InterfaceLocalization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Bounds where
  γ : ℝ
  error : ℝ
  curvature : ℝ
  gapUpper : ℝ
  distance : ℝ
  diameter : ℝ
  separation : ℝ
  slopeDiff : ℝ
  exclusion : ℝ
  scale : ℝ
  radius_pos : 0 < γ
  error_nonneg : 0 ≤ error
  curvature_pos : 0 < curvature
  gap_nonneg : 0 ≤ gapUpper
  distance_nonneg : 0 ≤ distance
  diameter_nonneg : 0 ≤ diameter
  separation_pos : 0 < separation
  exclusion_pos : 0 < exclusion
  scale_pos : 0 < scale

def Bounds.slope (b : Bounds) := 2*b.error/b.γ
def Bounds.coarse (b : Bounds) := b.gapUpper+b.slope*b.diameter
def Bounds.factor (b : Bounds) :=
  radiusFactor b.curvature b.gapUpper b.slope b.distance b.coarse b.separation b.slopeDiff

structure Envelope (S : Set E) (u v : Plane E) (q : E) (t : ℝ) (b : Bounds) where
  disk : Set E
  pos : E
  neg : E
  pos_mem : pos ∈ S
  neg_mem : neg ∈ S
  base : ∀ x ∈ disk, x ∈ convexHull ℝ S ∧ u.eval x = v.eval x ∧
    lowerHeight S height x ≤ u.eval x+b.error*t^2
  left : height pos ≤ u.eval pos+b.error*t^2
  right : height neg ≤ v.eval neg+b.error*t^2
  cover : closedBall q (b.γ*t) ⊆ convexHull ℝ (insert pos disk) ∪ convexHull ℝ (insert neg disk)

structure Data (V : Set E) (q : E) (t : ℝ) (b : Bounds) (j k : ℕ) where
  u : Plane E
  v : Plane E
  leftSupport : IsSupport V height u
  rightSupport : IsSupport V height v
  slopes : ‖u.grad-v.grad‖ ≤ b.slopeDiff
  centre : Fin k → E
  kind : Fin k → Kind
  patch : Fin j → Set E
  chart : ∀ p ∈ V, min (gap height u p) (gap height v p) < b.exclusion → ∃ i,
    BothOrOwn (kind i) (b.curvature*(dist p (centre i))^2 ≤ gap height u p)
                       (b.curvature*(dist p (centre i))^2 ≤ gap height v p) ∧
    (kind i = .extraLeft → b.separation ≤ gap height v p-gap height u p) ∧
    (kind i = .extraRight → b.separation ≤ gap height u p-gap height v p)
  occupied : ∀ {S : Set E}, S.Finite → S ⊆ V → (∀ i, (S ∩ patch i).Nonempty) →
    Nonempty (Envelope S u v q t b) ∧
    (∃ w ∈ S, gap height u w ≤ b.gapUpper*t^2 ∧ gap height v w ≤ b.gapUpper*t^2) ∧
    ∀ i, ∃ w ∈ S, dist w (centre i) ≤ b.distance*t ∧
      BothOrOwn (kind i) (gap height u w ≤ b.gapUpper*t^2) (gap height v w ≤ b.gapUpper*t^2)

theorem vertices_in_collector {V : Set E} {q : E} {t : ℝ} {b : Bounds} {j k n : ℕ}
    (g : Data V q t b j k) (ht : 0 < t) (ht₁ : t ≤ 1) (small : b.coarse*t < b.exclusion)
    (diam : ∀ p ∈ V, ∀ w ∈ V, dist p w ≤ b.diameter)
    {cells : (Fin n → E) → Finset (Finset E)} (spheres : EmptySpheres V cells)
    (ω : Fin n → E) (hω : ω ∈ samplesIn V n) (occ : ∀ l, ω ∉ missed n (g.patch l))
    {s : Finset E} (hs : s ∈ cells ω) {x : E} (hx : x ∈ simplex s) (hd : dist x q ≤ b.γ*t/2) :
    ∀ p ∈ s, p ∈ ⋃ i, closedBall (g.centre i) (b.factor*t) := by
  classical
  have sub : range ω ⊆ V := by rintro _ ⟨i,rfl⟩; exact hω i
  have hit (i) : ((range ω) ∩ g.patch i).Nonempty := by
    by_contra! hm
    apply occ i
    intro f hf h
    have hex : ((range ω) ∩ g.patch i).Nonempty := ⟨ω f, mem_range_self _, h⟩
    exact hex.ne_empty hm
  obtain ⟨⟨e⟩,common,witness⟩ := g.occupied (finite_range ω) sub hit
  obtain ⟨o,r,hr,he,htouch⟩ := spheres ω hω s hs
  let φ := powerPlane o (r^2)
  have hφ : IsSupport (range ω) height φ := (support_iff_empty_ball _ _ hr).2 he
  have contacts' : (s : Set E) ⊆ contacts (range ω) height φ := by
    simpa only [φ,contacts_eq_sphere _ _ hr] using htouch
  have hr' : 0 < b.γ*t/2 := half_pos (mul_pos b.radius_pos ht)
  have hε : 0 ≤ b.error*t^2 := mul_nonneg b.error_nonneg (sq_nonneg _)
  have cover := (closedBall_subset_closedBall' (x:=x) (y:=q)
    (show b.γ*t/2+dist x q ≤ b.γ*t by linarith)).trans e.cover
  obtain ⟨a,c,ha,hc,hsum,_,_,cmp⟩ := InterfaceCollector.two_cones_control_cell (finite_range ω) hφ
    (fun p hp => g.leftSupport p (sub hp)) (fun p hp => g.rightSupport p (sub hp))
    e.pos_mem e.neg_mem (convexHull_mono contacts' hx) hε hr' e.base e.left e.right cover
  have scale : b.error*t^2/(b.γ*t/2) = b.slope*t := by
    have hγ := b.radius_pos.ne'
    have ht' := ht.ne'
    unfold Bounds.slope
    field_simp
  have hL : 0 ≤ b.slope := div_nonneg (mul_nonneg (by norm_num) b.error_nonneg) b.radius_pos.le
  have loc := localizes sub ha hc hsum b.curvature_pos b.gap_nonneg hL b.distance_nonneg
    b.diameter_nonneg b.separation_pos g.slopes ht ht₁ small diam g.centre g.kind g.chart
    common witness (by simpa only [scale,dist_eq_norm] using cmp)
  intro p hp
  obtain ⟨i,hi⟩ := loc p (contacts' hp)
  exact mem_iUnion.mpr ⟨i,hi⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem expected_count {V U : Set E} (hV : MeasurableSet V) (d δ J : ℕ)
    (hδ : 0 < δ) (hJ : 0 < J) (b : Bounds) (diam : ∀ p ∈ V, ∀ w ∈ V, dist p w ≤ b.diameter)
    (laws : Set (Measure E)) (support : ∀ μ ∈ laws, μ Vᶜ = 0)
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (charts : ∀ q ∈ U, ∀ t ∈ Ioc 0 b.scale, ∃ j k, j ≤ J ∧ k ≤ J ∧ ∃ g : Data V q t b j k,
      ∀ μ ∈ laws, (∀ i, MeasurableSet (g.patch i) ∧ a*t^δ ≤ μ.real (g.patch i)) ∧
        ∀ i, μ.real (closedBall (g.centre i) (b.factor*t)) ≤ A*t^δ) :
    ∃ C > (0:ℝ), ∀ (rule : RegularTheorem.Selection V d) (μ : Measure E) [IsProbabilityMeasure μ],
      μ ∈ laws → ∀ n : ℕ, 0 < n → ∀ q ∈ U,
      let count := fun ω => ((hits (rule.cells n ω) simplex
        (ball q ((b.γ/2)/(n:ℝ)^(1/(δ:ℝ))))).card : ℝ)
      Integrable count (sampleLaw μ n) ∧ (∫ ω, count ω ∂sampleLaw μ n) ≤ C := by
  classical
  have hB : 0 ≤ b.coarse := add_nonneg b.gap_nonneg (mul_nonneg
    (div_nonneg (mul_nonneg (by norm_num) b.error_nonneg) b.radius_pos.le) b.diameter_nonneg)
  let τ := min (min b.scale 1) (b.exclusion/(2*(1+b.coarse)))
  have hden : 0 < 2*(1+b.coarse) := by linarith
  have hτ : 0 < τ := lt_min (lt_min b.scale_pos zero_lt_one) (div_pos b.exclusion_pos hden)
  obtain ⟨C,hC,moment⟩ := UniformWalk.window_count_on_support d J ha
    (mul_pos (Nat.cast_pos.mpr hJ) hA) (pow_pos hτ δ)
  refine ⟨C,hC,?_⟩
  intro rule μ prob hμ n hn q hq
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨mb,_⟩ := MeasurableSimplices.measurable_ball_and_segment_counts
    (fun I : Finset (Fin n) => I) (rule.index n) (rule.cells n)
    (rule.decision n) (rule.encodes n) (rule.distinct n)
  refine moment μ hV (support μ hμ) n hn _ ?_ (mb q _) ?_
  · intro ω hω s hs
    have hcell := (Finset.mem_filter.mp hs).1
    obtain ⟨_,_,_,_,hsub⟩ := rule.emptySpheres n ω hω s hcell
    exact ⟨rule.size n ω hω s hcell,fun p hp => (hsub hp).1⟩
  · intro v hv hv₀
    let t := v^(1/(δ:ℝ))
    have hv' : 0 < v := (one_div_pos.mpr hn').trans_le hv
    have ht : 0 < t := Real.rpow_pos_of_pos hv' _
    have htδ : t^δ = v := by simpa [t,one_div] using Real.rpow_inv_natCast_pow hv'.le hδ.ne'
    have htτ : t ≤ τ := by
      have h := Real.rpow_le_rpow hv'.le hv₀ (by positivity : 0 ≤ 1/(δ:ℝ))
      simpa only [t,one_div,Real.pow_rpow_inv_natCast hτ.le hδ.ne'] using h
    have htlo := htτ.trans (min_le_left ..)
    have small : b.coarse*t < b.exclusion := by
      have h := (le_div_iff₀ hden).mp (htτ.trans (min_le_right ..))
      nlinarith [mul_nonneg hB ht.le]
    obtain ⟨j,k,hj,hk,g,hm⟩ := charts q hq t ⟨ht,htlo.trans (min_le_left ..)⟩
    let R := fun i => closedBall (g.centre i) (b.factor*t)
    refine ⟨j,hj,g.patch,⋃ i, R i,?_,MeasurableSet.iUnion (fun _ => isClosed_closedBall.measurableSet),?_,?_⟩
    · simpa only [htδ] using (hm μ hμ).1
    · calc
        _ ≤ ∑ i, μ.real (R i) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : Fin k, A*t^δ := Finset.sum_le_sum (fun i _ => (hm μ hμ).2 i)
        _ = (k:ℝ)*(A*v) := by simp [htδ]
        _ ≤ (J:ℝ)*(A*v) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (mul_nonneg hA.le hv'.le)
        _ = _ := by ring
    · intro ω hω occ s hs
      obtain ⟨hc,x,hx,hball⟩ := Finset.mem_filter.mp hs
      have hscale : 1/(n:ℝ)^(1/(δ:ℝ)) ≤ t := by
        have h := Real.rpow_le_rpow (by positivity : 0 ≤ 1/(n:ℝ)) hv (by positivity : 0 ≤ 1/(δ:ℝ))
        rwa [Real.div_rpow zero_le_one hn'.le,Real.one_rpow] at h
      have hd : dist x q ≤ b.γ*t/2 := by
        calc _ ≤ (b.γ/2)/(n:ℝ)^(1/(δ:ℝ)) := (mem_ball.mp hball).le
             _ = b.γ/2*(1/(n:ℝ)^(1/(δ:ℝ))) := by ring
             _ ≤ b.γ/2*t := mul_le_mul_of_nonneg_left hscale (half_pos b.radius_pos).le
             _ = _ := by ring
      exact vertices_in_collector g ht (htlo.trans (min_le_right ..)) small diam
        (rule.emptySpheres n) ω hω occ hc hx hd

end Crossings.InterfaceWindow
