-- From deterministic regular-contact geometry to occupied windows in a possibly subdivided Delaunay triangulation.
import Crossings.RegularCollector
import Crossings.UniformWalk

noncomputable section

namespace Crossings.RegularPatches

open Set Metric MeasureTheory Crossings.Occupancy Crossings.SupportSlopes Crossings.SphereSupport
open Crossings.RegularCollector Crossings.SegmentCount Crossings.WindowWalk Crossings.UniformWalk
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def EmptySpheres (V : Set E) {n : ℕ} (cells : (Fin n → E) → Finset (Finset E)) : Prop :=
  ∀ ω ∈ samplesIn V n, ∀ s ∈ cells ω, ∃ c r, 0 ≤ r ∧ Disjoint (range ω) (ball c r) ∧
    (s : Set E) ⊆ range ω ∩ sphere c r

structure WindowData (V : Set E) (q : E) (t γ A c H η : ℝ) (j k : ℕ) where
  plane : Plane E
  support : IsSupport V height plane
  enclosing : Fin j → Set E
  minimumPatch : Fin k → Set E
  centre : Fin k → E
  level : Fin k → ℝ
  enclosure : ∀ f : Fin j → E, (∀ i, f i ∈ V ∩ enclosing i) →
    closedBall q (γ*t) ⊆ convexHull ℝ (range f)
  low : ∀ i x, x ∈ V ∩ enclosing i → gap height plane x ≤ A*t^2
  minimumWitness : ∀ i x, x ∈ V ∩ minimumPatch i →
    dist x (centre i) ≤ t ∧ gap height plane x ≤ level i + H*t^2
  belowGap : ∀ x ∈ V, gap height plane x < η →
    ∃ i, level i + c*(dist x (centre i))^2 ≤ gap height plane x

def collectorFactor (γ A c H : ℝ) : ℝ := 1 + (H + (2*A/γ)*2)/c

def WindowData.patches {V : Set E} {q : E} {t γ A c H η : ℝ} {j k : ℕ}
    (g : WindowData V q t γ A c H η j k) (l : Fin (j+k)) : Set E :=
  Sum.elim g.enclosing g.minimumPatch (finSumFinEquiv.symm l)

def WindowData.MassBounds [MeasurableSpace E] {V : Set E} {q : E} {t γ A c H η : ℝ}
    {j k : ℕ} (g : WindowData V q t γ A c H η j k) (μ : Measure E) (a B : ℝ) (δ : ℕ) : Prop :=
  (∀ l, MeasurableSet (g.patches l) ∧ a*t^δ ≤ μ.real (g.patches l)) ∧
  ∀ i, μ.real (closedBall (g.centre i) (collectorFactor γ A c H*t)) ≤ B*t^δ

theorem occupied_localizes {V : Set E} {q : E} {t γ A c H η D : ℝ} {j k n : ℕ}
    (g : WindowData V q t γ A c H η j k) (hγ : 0 < γ) (ht : 0 < t)
    (hA : 0 ≤ A) (hc : 0 < c) (hH : 0 ≤ H)
    (diam : ∀ p ∈ V, ∀ w ∈ V, dist p w ≤ D)
    (small : A*t^2 + (2*A/γ)*t*D < η)
    {cells : (Fin n → E) → Finset (Finset E)} (spheres : EmptySpheres V cells)
    (ω : Fin n → E) (hω : ω ∈ samplesIn V n) (occ : ∀ l, ω ∉ missed n (g.patches l))
    {s : Finset E} (hs : s ∈ cells ω) {x : E} (hx : x ∈ simplex s) (hd : dist x q ≤ γ*t/2) :
    ∀ p ∈ s, p ∈ ⋃ i, closedBall (g.centre i) (collectorFactor γ A c H*t) := by
  classical
  have hit (l) : ∃ a, ω a ∈ g.patches l := by
    by_contra! h
    exact occ l (fun i _ => h i)
  have encHit (i : Fin j) : ∃ a, ω a ∈ g.enclosing i := by
    simpa [WindowData.patches] using hit (finSumFinEquiv (.inl i))
  choose sel hsel using encHit
  have hin (i) : ω (sel i) ∈ V ∩ g.enclosing i := ⟨hω _, hsel i⟩
  have henc := (g.enclosure (fun i => ω (sel i)) hin).trans (convexHull_mono (t :=
    {w ∈ range ω | gap height g.plane w ≤ A*t^2}) (by
      rintro _ ⟨i,rfl⟩
      exact ⟨mem_range_self _,g.low i _ (hin i)⟩))
  have hmin (i : Fin k) : ∃ a ∈ range ω, dist a (g.centre i) ≤ t ∧
      gap height g.plane a ≤ g.level i + H*t^2 := by
    obtain ⟨u,hu⟩ := hit (finSumFinEquiv (.inr i))
    exact ⟨ω u, mem_range_self u, g.minimumWitness i _ ⟨hω _, by simpa [WindowData.patches] using hu⟩⟩
  obtain ⟨o,r,hr,hem,htouch⟩ := spheres ω hω s hs
  let φ := powerPlane o (r^2)
  have hφ : IsSupport (range ω) height φ := (support_iff_empty_ball _ _ hr).2 hem
  have hcontacts : (s : Set E) ⊆ contacts (range ω) height φ := by
    simpa only [φ,contacts_eq_sphere _ _ hr] using htouch
  have sub : range ω ⊆ V := by rintro _ ⟨i,rfl⟩; exact hω i
  have loc := regular_cell_localization (finite_range ω) (fun x h => g.support x (sub h)) hφ
    hγ ht hA hc hH (convexHull_mono hcontacts hx) hd henc
    (fun p hp w hw => diam p (sub hp) w (sub hw)) small g.centre g.level
    (fun p hp => g.belowGap p (sub hp)) hmin
  intro p hp
  obtain ⟨i,hi⟩ := loc p (hcontacts hp)
  exact mem_iUnion.mpr ⟨i,hi⟩

variable [MeasurableSpace E] [OpensMeasurableSpace E]

theorem exists_regular_site_patches {V : Set E} {γ A c H η D ρ B : ℝ}
    (hγ : 0 < γ) (hA : 0 ≤ A) (hc : 0 < c) (hH : 0 ≤ H) (hη : 0 < η)
    (hρ : 0 < ρ) (hB : 0 ≤ B) (diam : ∀ p ∈ V, ∀ w ∈ V, dist p w ≤ D)
    (δ J : ℕ) (hδ : 0 < δ) (a : ℝ) :
    ∃ v₀ > (0:ℝ), ∀ (q : E) (μ : Measure E) [IsProbabilityMeasure μ],
    (∀ t ∈ Ioc (0:ℝ) ρ, ∃ j k, j+k ≤ J ∧ ∃ g : WindowData V q t γ A c H η j k,
      g.MassBounds μ a B δ) →
    ∀ (n : ℕ), 0 < n → ∀ cells : (Fin n → E) → Finset (Finset E), EmptySpheres V cells →
      SitePatchesOn μ V (fun ω => hits (cells ω) simplex (ball q ((γ/2)/(n:ℝ)^(1/(δ:ℝ)))))
        a ((J:ℝ)*B) v₀ J := by
  classical
  obtain ⟨τ, hτ, gapBound⟩ := exists_gap_scale A (2*A/γ) D hη
  let σ := min ρ τ
  have hσ : 0 < σ := lt_min hρ hτ
  refine ⟨σ^δ, pow_pos hσ _, ?_⟩
  intro q μ prob charts n hn cells spheres v hv hv₀
  let t := v^(1/(δ:ℝ))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv' : 0 < v := (one_div_pos.mpr hn').trans_le hv
  have ht : 0 < t := Real.rpow_pos_of_pos hv' _
  have htδ : t^δ = v := by simpa [t,one_div] using Real.rpow_inv_natCast_pow hv'.le hδ.ne'
  have hts : t ≤ σ := by
    have h := Real.rpow_le_rpow hv'.le hv₀ (by positivity : 0 ≤ 1/(δ:ℝ))
    simpa only [t,one_div,Real.pow_rpow_inv_natCast hσ.le hδ.ne'] using h
  obtain ⟨j,k,hjk,g,hm⟩ := charts t ⟨ht,hts.trans (min_le_left ..)⟩
  let R := fun i => closedBall (g.centre i) (collectorFactor γ A c H*t)
  refine ⟨j+k,hjk,g.patches,⋃ i, R i, ?_, MeasurableSet.iUnion (fun _ => isClosed_closedBall.measurableSet), ?_, ?_⟩
  · simpa only [← htδ] using hm.1
  · calc
      _ ≤ ∑ i, μ.real (R i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin k, B*t^δ := Finset.sum_le_sum fun i _ => hm.2 i
      _ = (k:ℝ)*(B*v) := by simp [htδ]
      _ ≤ (J:ℝ)*(B*v) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (mul_nonneg hB hv'.le)
      _ = _ := by ring
  · intro ω hω occ s hs p hp
    obtain ⟨hcell,x,hx,hball⟩ := Finset.mem_filter.mp hs
    have hscale : 1/(n:ℝ)^(1/(δ:ℝ)) ≤ t := by
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ 1/(n:ℝ)) hv (by positivity : 0 ≤ 1/(δ:ℝ))
      rwa [Real.div_rpow zero_le_one hn'.le, Real.one_rpow] at h
    have hdist : dist x q ≤ γ*t/2 := by
      calc
        _ ≤ (γ/2)/(n:ℝ)^(1/(δ:ℝ)) := (mem_ball.mp hball).le
        _ = γ/2 * (1/(n:ℝ)^(1/(δ:ℝ))) := by ring
        _ ≤ γ/2*t := mul_le_mul_of_nonneg_left hscale (half_pos hγ).le
        _ = _ := by ring
    exact occupied_localizes g hγ ht hA hc hH diam
      (gapBound t ⟨ht,hts.trans (min_le_right ..)⟩) spheres ω hω occ hcell hx hdist p hp

structure ChartBounds where
  radius : ℝ
  gapCoefficient : ℝ
  curvature : ℝ
  minCoefficient : ℝ
  exclusion : ℝ
  scale : ℝ
  massLower : ℝ
  massUpper : ℝ
  count : ℕ
  radius_pos : 0 < radius
  gapCoefficient_nonneg : 0 ≤ gapCoefficient
  curvature_pos : 0 < curvature
  minCoefficient_nonneg : 0 ≤ minCoefficient
  exclusion_pos : 0 < exclusion
  scale_pos : 0 < scale
  massLower_pos : 0 < massLower
  massUpper_pos : 0 < massUpper
  count_pos : 0 < count

theorem compact_walk_from_regular_windows (laws : Set (Measure E)) {V Q : Set E}
    (hV : IsCompact V) (hQ : IsCompact Q) (support : ∀ μ ∈ laws, μ Vᶜ = 0)
    (d δ : ℕ) (hδ : 0 < δ) (cells : (n : ℕ) → (Fin n → E) → Finset (Finset E))
    (spheres : ∀ n, EmptySpheres V (cells n))
    (sizes : ∀ n ω, ω ∈ samplesIn V n → ∀ s ∈ cells n ω, s.card = d+1)
    (ballMeas : ∀ n y r, Measurable (fun ω : samplesIn V n =>
      ((hits (cells n ω.1) simplex (ball y r)).card : ℝ)))
    (segMeas : ∀ n a b, Measurable (fun ω : samplesIn V n =>
      ((hits (cells n ω.1) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ)))
    (loc : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ b : ChartBounds, ∀ y ∈ U, ∀ t ∈ Ioc (0:ℝ) b.scale,
      ∃ j k, j+k ≤ b.count ∧ ∃ g : WindowData V y t b.radius b.gapCoefficient b.curvature
        b.minCoefficient b.exclusion j k, ∀ μ ∈ laws, g.MassBounds μ b.massLower b.massUpper δ) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (μ : Measure E) [IsProbabilityMeasure μ], μ ∈ laws →
      ∀ n ≥ N, ∀ a b : E, segment ℝ a b ⊆ Q →
      (∫ ω, ((hits (cells n ω) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ)
        ∂sampleLaw μ n) ≤ C * (1 + dist a b * (n:ℝ)^(1/(δ:ℝ))) := by
  refine compact_walk_from_patches_on_support_uniform laws hV.isClosed.measurableSet support
    d δ cells ?_ hQ ballMeas segMeas ?_
  · intro n ω hω s hs
    obtain ⟨_,_,_,_,ht⟩ := spheres n ω hω s hs
    exact ⟨sizes n ω hω s hs, fun p hp => (ht hp).1⟩
  · obtain ⟨D,hD⟩ := hV.isBounded.exists_norm_le
    have diam (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) : dist x y ≤ D+D :=
      (dist_le_norm_add_norm x y).trans (add_le_add (hD x hx) (hD y hy))
    intro x hx
    obtain ⟨U,hU,b,h⟩ := loc x hx
    obtain ⟨v₀,hv₀,hpatch⟩ := exists_regular_site_patches b.radius_pos b.gapCoefficient_nonneg
      b.curvature_pos b.minCoefficient_nonneg b.exclusion_pos b.scale_pos b.massUpper_pos.le
      diam δ b.count hδ b.massLower
    refine ⟨U,hU,b.radius/2,half_pos b.radius_pos,b.massLower,b.massLower_pos,
      (b.count:ℝ)*b.massUpper,mul_pos (Nat.cast_pos.mpr b.count_pos) b.massUpper_pos,
      v₀,hv₀,b.count,1,?_⟩
    intro y hy n hn μ prob hμ
    apply hpatch y μ _ n hn (cells n) (spheres n)
    intro t ht
    obtain ⟨j,k,hc,g,hm⟩ := h y hy t ht
    exact ⟨j,k,hc,g,hm μ hμ⟩

end Crossings.RegularPatches
