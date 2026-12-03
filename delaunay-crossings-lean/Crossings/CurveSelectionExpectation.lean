-- Expected physical simplex visits from the joint lower bound for the two query balls.
import Crossings.StrictDelaunaySelection
import Crossings.CurveSampleDistinct

noncomputable section
namespace Crossings.CurveSelectionExpectation

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open CircleGeometry CurveSimultaneousRates RegularTheorem Occupancy WindowWalk SegmentCount
open MeasurableSimplices StrictDelaunaySelection

theorem injective_sample (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (n : ℕ) : ∀ᵐ x ∂sampleLaw μ n, Function.Injective x :=
  CurveSampleDistinct.sample_injective μ n

theorem fixed_segment_eventually {Γ : Set Space} (rule : Selection Γ 3) (μ : Measure Space)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hΓ : MeasurableSet Γ) (supp : μ Γᶜ=0)
    (cover : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂sampleLaw μ n,
      (interior (convexHull ℝ (range x))).Nonempty → ∀ y∈convexHull ℝ (range x),
      ∃ s∈rule.cells n x, y∈simplex s)
    {u v : Space} {ρ p L c : ℝ} (hr : 0<ρ) (hL : 0<L) (hc : 0<c)
    (tail : ∀ᶠ n : ℕ in atTop, (sampleLaw μ n).real
        {x | ((CurveSimultaneousPhysical.commonCells x u v ρ).card:ℝ) < L*(n:ℝ)^p} ≤
      Real.exp (-c*(n:ℝ)^(1/3:ℝ))) :
    ∀ a∈ball u ρ, ∀ b∈ball v ρ, ∀ η : ℝ, 0<η → ∀ᶠ n : ℕ in atTop,
      (L-η)*(n:ℝ)^p ≤ expected rule μ n a b := by
  classical
  intro a ha b hb
  let N := fun (n : ℕ) (x : Fin n → Space) =>
    ((hits (rule.cells n x) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ)
  have m (n : ℕ) : AEMeasurable (N n) (sampleLaw μ n) := by
    obtain ⟨_,ms⟩ := measurable_ball_and_segment_counts (fun I : Finset (Fin n) => I)
      (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)
    have M := aemeasurable_restrict_of_measurable_subtype (f:=N n) (μ:=sampleLaw μ n)
      (measurableSet_samplesIn hΓ n) (ms a b)
    rwa [restrict_eq_self_of_ae_mem (ae_samplesIn μ supp n)] at M
  have it (n : ℕ) : Integrable (N n) (sampleLaw μ n) := by
    apply (integrable_const (c:=(Fintype.card (Finset (Fin n)):ℝ))).mono' (m n).aestronglyMeasurable
    filter_upwards [ae_samplesIn μ supp n] with x sample
    have eq := visited_card rule x sample (a,b)
    dsimp [N]
    rw [abs_of_nonneg (Nat.cast_nonneg _),← eq]
    exact_mod_cast Finset.card_le_univ _
  have estimate := expectation_from_cells μ (fun _ x => CurveSimultaneousPhysical.commonCells x u v ρ)
    (fun n => (m n).mk (N n)) hL hc (fun n => (m n).measurable_mk)
    (fun n => (it n).congr (m n).ae_eq_mk) (by
      filter_upwards [cover] with n cn
      filter_upwards [ae_samplesIn μ supp n,injective_sample μ n,cn,(m n).ae_eq_mk]
        with x sample inj cov eq
      rw [←eq]
      dsimp only [N]
      classical
      by_cases nonempty : (CurveSimultaneousPhysical.commonCells x u v ρ).Nonempty
      · obtain ⟨I,hI⟩ := nonempty
        obtain ⟨_,_,cross⟩ := (Finset.mem_filter.mp hI).2
        obtain ⟨z,_,hz⟩ := cross a ha b hb
        have full : (interior (convexHull ℝ (range x))).Nonempty :=
          ⟨z,interior_mono (convexHull_mono (Set.image_subset_range x (I:Set (Fin n)))) hz⟩
        exact_mod_cast guarded_le_physical rule x sample inj (cov full) hr ha hb
      · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
        simp) tail
  intro η hη
  filter_upwards [estimate η hη] with n hn
  exact hn.trans_eq (integral_congr_ae (m n).ae_eq_mk.symm)

theorem fixed_segment {Γ : Set Space} (rule : Selection Γ 3) (μ : Measure Space)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hΓ : MeasurableSet Γ) (supp : μ Γᶜ=0)
    (cover : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂sampleLaw μ n,
      (interior (convexHull ℝ (range x))).Nonempty → ∀ y∈convexHull ℝ (range x),
      ∃ s∈rule.cells n x, y∈simplex s)
    {u v : Space} {ρ p L c : ℝ} (hr : 0<ρ) (hL : 0<L) (hc : 0<c)
    (tail : ∀ᶠ n : ℕ in atTop, (sampleLaw μ n).real
        {x | ((CurveSimultaneousPhysical.commonCells x u v ρ).card:ℝ) < L*(n:ℝ)^p} ≤
      Real.exp (-c*(n:ℝ)^(1/3:ℝ))) :
    ∀ a∈ball u ρ, ∀ b∈ball v ρ,
      (L:EReal) ≤ liminf (fun n : ℕ => ((expected rule μ n a b / (n:ℝ)^p:ℝ):EReal)) atTop := by
  intro a ha b hb
  rw [le_liminf_iff]
  intro k hk
  obtain ⟨q,hkq,hqL⟩ := EReal.exists_between_coe_real hk
  have hq : q<L := EReal.coe_lt_coe_iff.mp hqL
  have h := fixed_segment_eventually rule μ hΓ supp cover hr hL hc tail a ha b hb (L-q) (sub_pos.mpr hq)
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
  have pos : 0<(n:ℝ)^p := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
  rw [show L-(L-q)=q by ring] at hn
  exact hkq.trans_le (EReal.coe_le_coe_iff.mpr ((le_div_iff₀ pos).mpr hn))

end Crossings.CurveSelectionExpectation
