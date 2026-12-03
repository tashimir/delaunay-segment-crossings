-- Segment estimates from regular windows, both for Lebesgue-almost every pair of endpoints and for a single family of witnesses serving both endpoints.
import Crossings.RegularPatches
import Crossings.SegmentAvoidance

noncomputable section

namespace Crossings.RegularSegments

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.Occupancy Crossings.SupportSlopes
open Crossings.SphereSupport Crossings.RegularCollector Crossings.SegmentCount
open Crossings.WindowWalk Crossings.UniformWalk Crossings.RegularPatches
open scoped Topology

theorem ae_segment_walk_from_regular_windows {k : ℕ} {U G V : Set (AvoidanceSpace k)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hG : IsOpen G)
    (hzero : μH[(k : ℝ)] (U \ G) = 0) (hV : IsCompact V)
    (laws : Set (Measure (AvoidanceSpace k))) (support : ∀ μ ∈ laws, μ Vᶜ = 0)
    (δ : ℕ) (hδ : 0 < δ)
    (cells : (n : ℕ) → (Fin n → AvoidanceSpace k) → Finset (Finset (AvoidanceSpace k)))
    (spheres : ∀ n, EmptySpheres V (cells n))
    (sizes : ∀ n ω, ω ∈ samplesIn V n → ∀ s ∈ cells n ω, s.card = (k+1)+1)
    (ballMeas : ∀ n y r, Measurable (fun ω : samplesIn V n =>
      ((hits (cells n ω.1) simplex (ball y r)).card : ℝ)))
    (segMeas : ∀ n a b, Measurable (fun ω : samplesIn V n =>
      ((hits (cells n ω.1) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ)))
    (loc : ∀ x ∈ G, ∃ O ∈ 𝓝 x, ∃ b : ChartBounds, ∀ y ∈ O, ∀ t ∈ Ioc (0:ℝ) b.scale,
      ∃ j m, j+m ≤ b.count ∧ ∃ g : WindowData V y t b.radius b.gapCoefficient b.curvature
        b.minCoefficient b.exclusion j m, ∀ μ ∈ laws, g.MassBounds μ b.massLower b.massUpper δ) :
    ∀ᵐ p : AvoidanceSpace k × AvoidanceSpace k ∂(volume.prod volume),
      p.1 ∈ U → p.2 ∈ U → ∃ C > (0:ℝ), ∃ N : ℕ,
      ∀ (μ : Measure (AvoidanceSpace k)) [IsProbabilityMeasure μ], μ ∈ laws → ∀ n ≥ N,
      (∫ ω, ((hits (cells n ω) (fun s => interior (simplex s)) (segment ℝ p.1 p.2)).card : ℝ)
        ∂sampleLaw μ n) ≤ C * (1 + dist p.1 p.2 * (n:ℝ)^(1/(δ:ℝ))) := by
  filter_upwards [ae_segment_subset_of_hausdorff_null hU hconv hG hzero] with p hp
  intro ha hb
  have hs := hp ha hb
  have hcompact : IsCompact (segment ℝ p.1 p.2) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨C,hC,N,h⟩ := compact_walk_from_regular_windows laws hV hcompact support
    (k+1) δ hδ cells spheres sizes ballMeas segMeas (fun y hy => loc y (hs hy))
  exact ⟨C,hC,N,fun μ _ hμ n hn => h μ hμ n hn p.1 p.2 Subset.rfl⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [OpensMeasurableSpace E]

theorem common_sphere_segment_walk {V : Set E} (hV : IsCompact V) (d δ : ℕ) (hδ : 0 < δ)
    (b : ChartBounds) :
    ∃ D > (0:ℝ), ∀ (μ : Measure E) [IsProbabilityMeasure μ], μ Vᶜ = 0 →
    ∀ (u v o : E) (r : ℝ), 0 ≤ r → Disjoint V (ball o r) →
    (∀ t ∈ Ioc (0:ℝ) b.scale, ∃ j k, j+k ≤ b.count ∧
      ∃ g : WindowData V u t b.radius b.gapCoefficient b.curvature b.minCoefficient b.exclusion j k,
        g.plane = powerPlane o (r^2) ∧ g.MassBounds μ b.massLower b.massUpper δ ∧
        ∀ f : Fin j → E, (∀ i, f i ∈ V ∩ g.enclosing i) →
          closedBall v (b.radius*t) ⊆ convexHull ℝ (range f)) →
    ∀ n : ℕ, 0 < n → ∀ cells : (Fin n → E) → Finset (Finset E),
      EmptySpheres V cells →
      (∀ ω ∈ samplesIn V n, ∀ s ∈ cells ω, s.card = d+1) →
      Measurable (fun ω : samplesIn V n =>
        ((hits (cells ω.1) (fun s => interior (simplex s)) (segment ℝ u v)).card : ℝ)) →
      (∫ ω, ((hits (cells ω) (fun s => interior (simplex s)) (segment ℝ u v)).card : ℝ)
        ∂sampleLaw μ n) ≤ D := by
  classical
  obtain ⟨R,hR⟩ := hV.isBounded.exists_norm_le
  have diam (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) : dist x y ≤ R+R :=
    (dist_le_norm_add_norm x y).trans (add_le_add (hR x hx) (hR y hy))
  obtain ⟨τ,hτ,hgap⟩ := exists_gap_scale b.gapCoefficient (2*b.gapCoefficient/b.radius) (R+R)
    b.exclusion_pos
  let σ := min b.scale τ
  have hσ : 0 < σ := lt_min b.scale_pos hτ
  obtain ⟨D,hD,walk⟩ := whole_segment_walk_from_patches (E:=E) d b.count b.massLower_pos
    (mul_pos (Nat.cast_pos.mpr b.count_pos) b.massUpper_pos) (pow_pos hσ δ)
  refine ⟨D,hD,?_⟩
  intro μ prob hμ u v o r hr hem geom n hn cells spheres sizes hm
  refine walk μ hV.isClosed.measurableSet hμ n hn cells u v ?_ hm ?_
  · intro ω hω s hs
    obtain ⟨_,_,_,_,hsite⟩ := spheres ω hω s hs
    exact ⟨sizes ω hω s hs, fun x hx => (hsite hx).1⟩
  · intro w hw hw₀
    have hw' : 0 < w := (one_div_pos.mpr (Nat.cast_pos.mpr hn)).trans_le hw
    let t := w^(1/(δ:ℝ))
    have ht : 0 < t := Real.rpow_pos_of_pos hw' _
    have htδ : t^δ = w := by simpa [t,one_div] using Real.rpow_inv_natCast_pow hw'.le hδ.ne'
    have hts : t ≤ σ := by
      simpa only [t,one_div,Real.pow_rpow_inv_natCast hσ.le hδ.ne'] using
        Real.rpow_le_rpow hw'.le hw₀ (by positivity : 0 ≤ 1/(δ:ℝ))
    obtain ⟨j,k,hjk,g,hplane,mass,hencl⟩ := geom t ⟨ht,hts.trans (min_le_left ..)⟩
    let B := fun i => closedBall (g.centre i) (collectorFactor b.radius b.gapCoefficient
      b.curvature b.minCoefficient*t)
    refine ⟨j+k,hjk,g.patches,⋃ i, B i,?_,MeasurableSet.iUnion (fun _ => isClosed_closedBall.measurableSet),?_,?_⟩
    · simpa only [← htδ] using mass.1
    · calc
        _ ≤ ∑ i, μ.real (B i) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : Fin k, b.massUpper*t^δ := Finset.sum_le_sum fun i _ => mass.2 i
        _ = (k:ℝ)*(b.massUpper*w) := by simp [htδ]
        _ ≤ (b.count:ℝ)*(b.massUpper*w) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (by omega)) (mul_nonneg b.massUpper_pos.le hw'.le)
        _ = _ := by ring
    · intro ω hω occ s hs p hp
      obtain ⟨hcell,x,hxs,hxseg⟩ := Finset.mem_filter.mp hs
      let gx : WindowData V x t b.radius b.gapCoefficient b.curvature b.minCoefficient
          b.exclusion j k := {g with
        plane := powerPlane o (r^2)
        support := (support_iff_empty_ball _ _ hr).2 hem
        enclosure := fun f hf => common_segment_enclosure (g.enclosure f hf) (hencl f hf) x hxseg
        low := hplane ▸ g.low
        minimumWitness := hplane ▸ g.minimumWitness
        belowGap := hplane ▸ g.belowGap}
      exact occupied_localizes gx b.radius_pos ht b.gapCoefficient_nonneg b.curvature_pos
        b.minCoefficient_nonneg diam (hgap t ⟨ht,hts.trans (min_le_right ..)⟩) spheres
        ω hω occ hcell hxs (by rw [dist_self]; exact (half_pos (mul_pos b.radius_pos ht)).le) p hp

end Crossings.RegularSegments
