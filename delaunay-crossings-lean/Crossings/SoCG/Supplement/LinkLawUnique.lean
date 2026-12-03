-- Uniqueness of the sampling law on two analytic components.
import Crossings.SoCG.Supplement.Base

noncomputable section

open Set Metric Filter MeasureTheory Real
open Crossings Crossings.SoCG
open Crossings.CircleGeometry (Space)
open scoped Topology ContDiff

namespace Crossings.SoCG.LinkLawUnique

theorem image_Ico_eq_range {f : ℝ → Space} (per : Function.Periodic f (2 * π)) (a : ℝ) :
    f '' Ico a (a + 2 * π) = range f := by
  apply Subset.antisymm (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  have hp : (0:ℝ) < 2 * π := by positivity
  refine ⟨toIcoMod hp a t, toIcoMod_mem_Ico hp a t, ?_⟩
  rw [toIcoMod]
  exact per.sub_zsmul_eq _

theorem range_measurable {f : ℝ → Space} (per : Function.Periodic f (2 * π))
    (hf : Continuous f) : MeasurableSet (range f) := by
  rw [← image_Ico_eq_range per 0]
  have hc : IsCompact (f '' Icc 0 (0 + 2 * π)) := isCompact_Icc.image hf
  have eq : f '' Icc 0 (0 + 2 * π) = f '' Ico 0 (0 + 2 * π) := by
    apply Subset.antisymm _ (image_mono Ico_subset_Icc_self)
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.2 with h | h
    · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      rw [h, zero_add]
      exact (per 0).symm.trans (by rw [zero_add])
    · exact ⟨t, ⟨ht.1, h⟩, rfl⟩
  rw [← eq]
  exact hc.isClosed.measurableSet

theorem link_law_unique (γ : Bool → ℝ → Space) (per : ∀ i, Function.Periodic (γ i) (2 * π))
    (cont : ∀ i, Continuous (γ i)) (disj : Disjoint (range (γ true)) (range (γ false)))
    (μ ν : Measure Space) (a : ℝ)
    (hμ : μ (range (γ true) ∪ range (γ false))ᶜ = 0)
    (hν : ν (range (γ true) ∪ range (γ false))ᶜ = 0)
    (agree : ∀ i (S : Set ℝ), MeasurableSet S → S ⊆ Ico a (a + 2 * π) →
      μ (γ i '' S) = ν (γ i '' S)) :
    μ = ν := by
  have mR : ∀ i, MeasurableSet (range (γ i)) := fun i => range_measurable (per i) (cont i)
  have aeμ : ∀ᵐ x ∂μ, x ∈ range (γ true) ∪ range (γ false) := by rw [ae_iff]; exact hμ
  have aeν : ∀ᵐ x ∂ν, x ∈ range (γ true) ∪ range (γ false) := by rw [ae_iff]; exact hν
  ext B hB
  have piece : ∀ i, B ∩ range (γ i) = γ i '' (γ i ⁻¹' B ∩ Ico a (a + 2 * π)) := by
    intro i
    rw [← image_Ico_eq_range (per i) a]
    ext x
    constructor
    · rintro ⟨hxB, t, ht, rfl⟩
      exact ⟨t, ⟨hxB, ht⟩, rfl⟩
    · rintro ⟨t, ⟨htB, ht⟩, rfl⟩
      exact ⟨htB, t, ht, rfl⟩
  have mS : ∀ i, MeasurableSet (γ i ⁻¹' B ∩ Ico a (a + 2 * π)) :=
    fun i => ((cont i).measurable hB).inter measurableSet_Ico
  have split : ∀ m : Measure Space, (∀ᵐ x ∂m, x ∈ range (γ true) ∪ range (γ false)) →
      m B = m (B ∩ range (γ true)) + m (B ∩ range (γ false)) := by
    intro m ae
    have hU : MeasurableSet (range (γ true) ∪ range (γ false)) := (mR true).union (mR false)
    rw [← Measure.restrict_eq_self_of_ae_mem ae, Measure.restrict_apply hB, inter_union_distrib_left]
    rw [Measure.restrict_eq_self_of_ae_mem ae]
    exact measure_union (disj.mono inter_subset_right inter_subset_right)
      (hB.inter (mR false))
  rw [split μ aeμ, split ν aeν, piece true, piece false,
    agree true _ (mS true) inter_subset_right, agree false _ (mS false) inter_subset_right]

theorem F3_law_characterized :
    ∃ γ : Bool → ℝ → Space, ∃ μ : Measure Space, ∃ a : ℝ,
      ∀ ν : Measure Space, ν (range (γ true) ∪ range (γ false))ᶜ = 0 →
      (∀ i (S : Set ℝ), MeasurableSet S → S ⊆ Ico a (a + 2 * π) →
        ν (γ i '' S) = ENNReal.ofReal ((∫ x in S, ‖deriv (γ i) x‖) /
          ((∫ x in Ico a (a + 2 * π), ‖deriv (γ true) x‖) +
            (∫ x in Ico a (a + 2 * π), ‖deriv (γ false) x‖)))) →
      ν = μ := by
  obtain ⟨γ, per, emb, reg, disj, μ, -, supp, ⟨a, img, -⟩, -⟩ := corollary_F_3
  have cont : ∀ i, Continuous (γ i) :=
    fun i => continuous_iff_continuousAt.mpr fun u => (reg i u).1.continuousAt
  refine ⟨γ, μ, a, fun ν hν mν => ?_⟩
  exact link_law_unique γ per cont disj ν μ a hν supp
    (fun i S hS hsub => (mν i S hS hsub).trans (img i S hS hsub).symm)

end Crossings.SoCG.LinkLawUnique
