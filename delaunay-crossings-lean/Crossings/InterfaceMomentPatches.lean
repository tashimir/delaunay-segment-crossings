-- Uniform finite moments in the two-sided witness and collector windows.
import Crossings.RegularWindowMoments
import Crossings.InterfaceCount

noncomputable section

namespace Crossings.InterfaceMomentPatches
open Set Metric MeasureTheory Crossings.Occupancy Crossings.SupportSlopes Crossings.SphereSupport
open Crossings.SegmentCount Crossings.WindowWalk Crossings.RegularPatches Crossings.InterfaceLocalization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open InterfaceWindow
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem of_windows {V U : Set E} (hV : MeasurableSet V) (d δ J : ℕ)
    (hδ : 0 < δ) (hJ : 0 < J) (b : Bounds) (diam : ∀ p ∈ V, ∀ w ∈ V, dist p w ≤ b.diameter)
    (laws : Set (Measure E)) (support : ∀ μ ∈ laws, μ Vᶜ = 0)
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A) {p : ℝ} (hp : 1≤p)
    (charts : ∀ q ∈ U, ∀ t ∈ Ioc 0 b.scale, ∃ j k, j ≤ J ∧ k ≤ J ∧ ∃ g : Data V q t b j k,
      ∀ μ ∈ laws, (∀ i, MeasurableSet (g.patch i) ∧ a*t^δ ≤ μ.real (g.patch i)) ∧
        ∀ i, μ.real (closedBall (g.centre i) (b.factor*t)) ≤ A*t^δ) :
    ∃ C > (0:ℝ), ∀ (rule : RegularTheorem.Selection V d) (μ : Measure E) [IsProbabilityMeasure μ],
      μ ∈ laws → ∀ n : ℕ, 0 < n → ∀ q ∈ U,
      let count := fun ω => ((hits (rule.cells n ω) simplex
        (ball q ((b.γ/2)/(n:ℝ)^(1/(δ:ℝ))))).card : ℝ)
      AEStronglyMeasurable count (sampleLaw μ n) ∧ eLpNorm count (ENNReal.ofReal p) (sampleLaw μ n) ≤ ENNReal.ofReal C := by
  classical
  have hB : 0 ≤ b.coarse := add_nonneg b.gap_nonneg (mul_nonneg
    (div_nonneg (mul_nonneg (by norm_num) b.error_nonneg) b.radius_pos.le) b.diameter_nonneg)
  let τ := min (min b.scale 1) (b.exclusion/(2*(1+b.coarse)))
  have hden : 0 < 2*(1+b.coarse) := by linarith
  have hτ : 0 < τ := lt_min (lt_min b.scale_pos zero_lt_one) (div_pos b.exclusion_pos hden)
  obtain ⟨C,hC,moment⟩ := RegularWindowMoments.window_count_on_support d J ha
    (mul_pos (Nat.cast_pos.mpr hJ) hA) (pow_pos hτ δ) hp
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

end Crossings.InterfaceMomentPatches
