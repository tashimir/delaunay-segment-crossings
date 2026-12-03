-- Phase recovery and quartet localization in the shrinking positive band.
import Crossings.AnalyticQuartetTheorem
import Crossings.CurveMeasuredGrid
import Crossings.CurvePhaseGridFit

noncomputable section
namespace Crossings.AnalyticShrinkingGrid
open Set Filter Metric Real CircleGeometry HelicalAngularCharts HelixGlobal CurveMeasuredGrid
open AnalyticQuartetGuards PerturbedEmpty CurveQuartetGuards CurveSimultaneousQuartets
open scoped Topology ContDiff

theorem chart_separation {M : ℕ} (G : Germs M) :
    ∃ b>0, (∀ i, (Icc (-b) b).InjOn (G.γ i)) ∧
      ∀ i j, i≠j → Disjoint (G.γ i '' Icc (-b) b) (G.γ j '' Icc (-b) b) := by
  obtain ⟨R,Rpos,hR⟩ := G.charts
  have near (i : Fin 3) : ∀ᶠ u in 𝓝 (0:ℝ), |G.γ i u 2-(base i).2|<1/4 := by
    have val : G.γ i 0 2 = (base i).2 := by simpa [helix,HelicalContact.screw] using G.jets i 0 (Nat.zero_le _) 2
    have ct : Continuous (fun u => G.γ i u 2) := (continuous_apply 2).comp
      ((PiLp.continuous_ofLp 2 _).comp (G.smooth i).continuous)
    have h : ContinuousAt (fun u => |G.γ i u 2-(base i).2|) 0 := (ct.sub continuous_const).abs.continuousAt
    apply h.eventually_lt continuousAt_const
    norm_num [val]
  obtain ⟨r,rp,h⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr near)
  let b := min r R / 2
  have bp : 0<b := by dsimp [b]; positivity
  have br : b<r := by dsimp [b]; linarith [min_le_left r R]
  have bR : b<R := by dsimp [b]; linarith [min_le_right r R]
  have coord (i : Fin 3) (u : ℝ) (hu : u∈Icc (-b) b) := h (show u∈ball (0:ℝ) r by
    rw [mem_ball,Real.dist_eq,sub_zero]; exact (abs_le.mpr hu).trans_lt br) i
  refine ⟨b,bp,fun i => (hR i).2.mono (Icc_subset_Ioo (by linarith) bR),?_⟩
  intro i j ne
  apply disjoint_left.mpr
  rintro x ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  have hi := abs_lt.mp (coord i u hu)
  have hj := abs_lt.mp (coord j v hv)
  rw [eq] at hj
  have one : 1<√2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  fin_cases i <;> fin_cases j <;> first | exact ne rfl | (norm_num [base] at hi hj; linarith)

theorem sampled_phase {T L ε : ℝ} {n : ℕ} (hT : 0<T) (small : T≤1/2)
    (hL : 0<L) (eps : ε≤1) (hn : 1≤n) (i : Fin (CurvePhaseGrid.count (T/(3*L)) ε n))
    {t : ℝ} (ht : t∈CurvePhaseGrid.plus L n i.val) :
    t∈Icc 0 ((n:ℝ)^(-ε)/2) := by
  have realOne : (1:ℝ)≤n := by exact_mod_cast hn
  have pos : (0:ℝ)<n := by linarith
  have scale := Real.rpow_pos_of_pos pos (-ε)
  have inv : (1:ℝ)/(n:ℝ) ≤ (n:ℝ)^(-ε) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le realOne (by linarith)
  have phase := CurvePhaseGrid.center_in_range hT hL (by omega : 0<n) i
  refine ⟨phase.1.trans ht.1,?_⟩
  have off := ht.2
  have frac : (1/4:ℝ)/n = (1/4:ℝ)*(1/(n:ℝ)) := by ring
  rw [frac] at off
  nlinarith [mul_le_mul_of_nonneg_right small scale.le,phase.2]

theorem targets_in_guard {n j : ℕ} {D L : ℝ} (hn : 0<n) (hd : 2≤D) :
    CurvePhaseGrid.plus L n j ⊆ CurvePhaseGrid.guard D L n j ∧
    CurvePhaseGrid.minus L n j ⊆ CurvePhaseGrid.guard D L n j := by
  have pos : 0≤(n:ℝ) := by exact_mod_cast hn.le
  have ine : 0≤D := by linarith
  constructor
  · apply Icc_subset_Icc
    · linarith [div_nonneg ine pos]
    · exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) pos) _
  · apply Icc_subset_Icc
    · exact (sub_le_self _ (div_nonneg ine pos)).trans (le_add_of_nonneg_right (div_nonneg (by norm_num) pos))
    · exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) pos) _

theorem guarded_phase {n j : ℕ} {L C D t z : ℝ} (hn : 0<n) (hD : C+2≤D)
    (ht : t∈CurvePhaseGrid.plus L n j ∨ t∈CurvePhaseGrid.minus L n j)
    (hz : |z-t| ≤ C*(1/(n:ℝ))) : z∈CurvePhaseGrid.guard D L n j := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have offset : 0≤(3/2:ℝ)/n := by positivity
  have rear : CurvePhaseGrid.center L n j≤t ∧ t≤CurvePhaseGrid.center L n j + 2/(n:ℝ) := by
    rcases ht with h|h
    · exact ⟨h.1,h.2.trans (add_le_add_right (div_le_div_of_nonneg_right (by norm_num : (1/4:ℝ)≤2) pos.le) _)⟩
    · exact ⟨(le_add_of_nonneg_right offset).trans h.1,h.2.trans (add_le_add_right (div_le_div_of_nonneg_right (by norm_num : (7/4:ℝ)≤2) pos.le) _)⟩
  have guard := div_le_div_of_nonneg_right hD pos.le
  rw [add_div] at guard
  rw [mul_one_div] at hz
  obtain ⟨lo,hi⟩ := abs_le.mp hz
  exact ⟨by linarith [rear.1,show (0:ℝ)≤2/n by positivity],by linarith [rear.2]⟩

end Crossings.AnalyticShrinkingGrid
