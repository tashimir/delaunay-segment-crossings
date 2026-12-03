-- The translation identity in coordinates adapted to the query direction.
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

namespace Crossings

open Set MeasureTheory
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E]

def heightGraph (base : Set E) (height : E → ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ base ∧ p.2 = height p.1}

def graphSlab (base : Set E) (height : E → ℝ) (length : ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ base ∧ height p.1 ≤ p.2 ∧ p.2 ≤ height p.1 + length}

theorem measure_graphSlab (μ : Measure E) {base : Set E} (hbase : MeasurableSet base)
    {height : E → ℝ} (hh : Measurable height) (length : ℝ) :
    (μ.prod volume) (graphSlab base height length) = ENNReal.ofReal length * μ base := by
  classical
  have hm : MeasurableSet (graphSlab base height length) :=
    (hbase.preimage measurable_fst).inter
      ((measurableSet_le (hh.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd ((hh.comp measurable_fst).add_const length)))
  rw [Measure.prod_apply hm]
  calc
    _ = ∫⁻ x, base.indicator (fun _ => ENNReal.ofReal length) x ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ base
      · have hsec : Prod.mk x ⁻¹' graphSlab base height length =
            Icc (height x) (height x + length) := by
          ext t
          simp [graphSlab, hx]
        rw [hsec, Real.volume_Icc, indicator_of_mem hx]
        simp
      · have hsec : Prod.mk x ⁻¹' graphSlab base height length = ∅ := by
          ext t
          simp [graphSlab, hx]
        simp [hsec, hx]
    _ = ENNReal.ofReal length * μ base := lintegral_indicator_const hbase _

variable [AddCommGroup E]

def verticalOffsets (facet : Set (E × ℝ)) (length : ℝ) : Set (E × ℝ) :=
  {v | ∃ p ∈ facet, ∃ t ∈ Icc 0 length, v = (-p.1, t - p.2)}

omit [MeasurableSpace E] in
theorem offsets_graph_eq (base : Set E) (height : E → ℝ) (length : ℝ) :
    verticalOffsets (heightGraph base height) length =
      graphSlab ((fun x : E => -x) ⁻¹' base) (fun x => -height (-x)) length := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨p,z⟩, ⟨hp, hz⟩, t, ⟨ht0, htl⟩, hpv⟩
    change z = height p at hz
    have hx : x = -p := congrArg Prod.fst hpv
    have hy : y = t - z := congrArg Prod.snd hpv
    change -x ∈ base ∧ -height (-x) ≤ y ∧ y ≤ -height (-x) + length
    rw [hx, neg_neg, hy, hz]
    exact ⟨hp, by linarith, by linarith⟩
  · rintro ⟨hx, hlow, hhigh⟩
    change -x ∈ base at hx
    change -height (-x) ≤ y at hlow
    change y ≤ -height (-x) + length at hhigh
    exact ⟨(-x, height (-x)), ⟨hx, rfl⟩, y + height (-x),
      ⟨by linarith, by linarith⟩, Prod.ext (neg_neg x).symm (by dsimp; linarith)⟩

theorem measure_offsets_graph (μ : Measure E)
    (hneg : MeasurePreserving (fun x : E => -x) μ μ)
    {base : Set E} (hbase : MeasurableSet base) {height : E → ℝ}
    (hh : Measurable height) (length : ℝ) :
    (μ.prod volume) (verticalOffsets (heightGraph base height) length) =
      ENNReal.ofReal length * μ base := by
  have hh' : Measurable (fun x : E => -height (-x)) := (hh.comp hneg.measurable).neg
  rw [offsets_graph_eq, measure_graphSlab μ (hbase.preimage hneg.measurable) hh' length,
    hneg.measure_preimage hbase.nullMeasurableSet]

theorem measure_offsets_of_null_projection (μ : Measure E)
    (hneg : MeasurePreserving (fun x : E => -x) μ μ)
    (facet : Set (E × ℝ)) (hzero : μ (Prod.fst '' facet) = 0) (length : ℝ) :
    (μ.prod volume) (verticalOffsets facet length) = 0 := by
  let base := Prod.fst '' facet
  have hsubset : verticalOffsets facet length ⊆
      ((fun x : E => -x) ⁻¹' base) ×ˢ (univ : Set ℝ) := by
    rintro _ ⟨p, hp, t, _, rfl⟩
    exact ⟨by
      change -(-p.1) ∈ Prod.fst '' facet
      rw [neg_neg]
      exact ⟨p, hp, rfl⟩, mem_univ _⟩
  apply measure_mono_null hsubset
  rw [Measure.prod_prod, hneg.measure_preimage (NullMeasurableSet.of_null hzero)]
  simp [hzero]

end Crossings
