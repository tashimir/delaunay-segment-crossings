-- Hausdorff-null sets admit inexpensive countable open-ball covers.
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section
namespace Crossings.HausdorffBallCover

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]

theorem closed_balls {k : ℕ} (hk : 0<k) {S : Set X} (null : μH[(k:ℝ)] S=0)
    {ε : ℝ} (pos : 0<ε) :
    ∃ c : ℕ→X, ∃ r : ℕ→ℝ, (∀ i, 0≤r i) ∧ S⊆⋃ i, closedBall (c i) (r i) ∧
      Summable (fun i => (r i)^k) ∧ (∑' i, (r i)^k)<ε := by
  classical
  have small : μH[(k:ℝ)] S < ENNReal.ofReal ε := by simpa [null] using pos
  rw [hausdorffMeasure_apply] at small
  obtain ⟨T,hS,hdiam,hcost⟩ := by simpa only [iInf_lt_iff] using
    (le_iSup₂ (1:ℝ≥0∞) one_pos).trans_lt small
  have finite (i : ℕ) : ediam (T i)≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hdiam i)
  let c (i : ℕ) : X := if h : (T i).Nonempty then h.some else Classical.ofNonempty
  have cover : S⊆⋃ i, closedBall (c i) (diam (T i)) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hS hx)
    let h : (T i).Nonempty := ⟨x,hi⟩
    exact mem_iUnion.mpr ⟨i,dist_le_diam_of_mem' (finite i) hi (by simpa [c,h] using h.some_mem)⟩
  have power (i : ℕ) : (⨆ _ : (T i).Nonempty, ediam (T i) ^ (k:ℝ))=ediam (T i)^k := by
    by_cases h : (T i).Nonempty
    · simp [h]
    · simp [Set.not_nonempty_iff_eq_empty.mp h,hk.ne']
  simp_rw [power] at hcost
  have sumfinite : (∑' i, ediam (T i)^k)≠⊤ := hcost.ne_top
  have pfinite (i : ℕ) : ediam (T i)^k≠⊤ := ENNReal.pow_ne_top (finite i)
  have summable : Summable (fun i => diam (T i)^k) := by
    simpa [Metric.diam,ENNReal.toReal_pow] using ENNReal.summable_toReal sumfinite
  have cost := (ENNReal.toReal_lt_toReal sumfinite ENNReal.ofReal_ne_top).mpr hcost
  rw [ENNReal.toReal_ofReal pos.le,ENNReal.tsum_toReal_eq pfinite] at cost
  exact ⟨c,fun i => diam (T i),fun _ => diam_nonneg,cover,summable,
    by simpa [Metric.diam,ENNReal.toReal_pow] using cost⟩

theorem open_balls {k : ℕ} (hk : 0<k) {S : Set X} (null : μH[(k:ℝ)] S=0)
    {ε : ℝ} (pos : 0<ε) :
    ∃ c : ℕ→X, ∃ r : ℕ→ℝ, (∀ i, 0<r i) ∧ S⊆⋃ i, ball (c i) (r i) ∧
      Summable (fun i => (r i)^k) ∧ (∑' i, (r i)^k)<ε := by
  obtain ⟨c,r,nn,cover,sm,cost⟩ := closed_balls hk null (half_pos pos)
  let bound : ℝ≥0 := ⟨ε/2,(half_pos pos).le⟩
  obtain ⟨a,ha,w,hw,small⟩ := NNReal.exists_pos_sum_of_countable
    (show bound≠0 from ne_of_gt (show 0<bound from half_pos pos)) ℕ
  have sum : HasSum (fun i => (a i:ℝ)) (w:ℝ) := NNReal.hasSum_coe.mpr hw
  have gain (i : ℕ) : ∃ s : ℝ, r i<s ∧ s^k<r i^k+(a i:ℝ) := by
    have cost' : r i^k<r i^k+(a i:ℝ) := lt_add_of_pos_right _ (by exact_mod_cast ha i)
    have near : ∀ᶠ s : ℝ in 𝓝 (r i), s^k<r i^k+(a i:ℝ) :=
      ((continuous_id.pow k).continuousAt).eventually_lt continuousAt_const cost'
    obtain ⟨s,hs⟩ := (near.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (r i)≤𝓝 (r i)) |>.and
      (self_mem_nhdsWithin : Set.Ioi (r i)∈𝓝[>] (r i))).exists
    exact ⟨s,hs.2,hs.1⟩
  choose s strict cheap using gain
  have pos' i := (nn i).trans_lt (strict i)
  have major := sm.add sum.summable
  have su : Summable (fun i => s i^k) :=
    Summable.of_nonneg_of_le (fun i => pow_nonneg (pos' i).le _) (fun i => (cheap i).le) major
  refine ⟨c,s,pos',cover.trans (iUnion_mono fun i => closedBall_subset_ball (strict i)),su,?_⟩
  have le := su.tsum_le_tsum (fun i => (cheap i).le) major
  rw [sm.tsum_add sum.summable,sum.tsum_eq] at le
  have small' : (w:ℝ)<ε/2 := small
  linarith

end Crossings.HausdorffBallCover
