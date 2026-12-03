-- Used in tetrahedra at fourth-order contacts on smooth curves and analytic links.
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Maps.Proper.Basic

namespace Crossings

open Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

def badDisplacements (obstacle : Set V) : Set (V × V) :=
  {p | ∃ t : unitInterval, p.1 + (t : ℝ) • p.2 ∈ obstacle}

def badEndpoints (obstacle : Set V) : Set (V × V) :=
  {p | ∃ t : unitInterval, p.1 + (t : ℝ) • (p.2 - p.1) ∈ obstacle}

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in

theorem isClosed_badDisplacements {obstacle : Set V} (hc : IsClosed obstacle) :
    IsClosed (badDisplacements obstacle) := by
  let f : (V × V) × unitInterval → V := fun p => p.1.1 + (p.2 : ℝ) • p.1.2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hset : badDisplacements obstacle = Prod.fst '' (f ⁻¹' obstacle) := by
    ext p
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨(p,t), ht, rfl⟩
    · rintro ⟨⟨p,t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
  rw [hset]
  exact isClosedMap_fst_of_compactSpace _ (hc.preimage hf)

theorem badEndpoints_null_of_fixed_displacements (μ : Measure V) [SFinite μ]
    [IsAddLeftInvariant μ] [NullSingletonClass μ] {obstacle : Set V}
    (hc : IsClosed obstacle)
    (hfixed : ∀ v : V, v ≠ 0 → μ {a | ∃ t : unitInterval, a + (t : ℝ) • v ∈ obstacle} = 0) :
    (μ.prod μ) (badEndpoints obstacle) = 0 := by
  have hbad := isClosed_badDisplacements hc
  have hdisp : (μ.prod μ) (badDisplacements obstacle) = 0 := by
    rw [Measure.prod_apply_symm hbad.measurableSet]
    calc
      _ = ∫⁻ _ : V, (0 : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_ne μ (0 : V)] with v hv
        exact hfixed v hv
      _ = 0 := by simp
  have hend : IsClosed (badEndpoints obstacle) :=
    hbad.preimage (by fun_prop : Continuous (fun p : V × V => (p.1, p.2 - p.1)))
  have hp := (measurePreserving_prod_add μ μ).measure_preimage hend.measurableSet.nullMeasurableSet
  have heq : (fun p : V × V => (p.1, p.1 + p.2)) ⁻¹' badEndpoints obstacle =
      badDisplacements obstacle := by
    ext p
    simp [badEndpoints, badDisplacements]
  rw [heq, hdisp] at hp
  exact hp.symm

abbrev AvoidanceSpace (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))

theorem badStarts_null_of_hausdorff_null {k : ℕ} (obstacle : Set (AvoidanceSpace k))
    (hzero : μH[(k : ℝ)] obstacle = 0) {v : AvoidanceSpace k} (hv : v ≠ 0) :
    volume {a | ∃ t : unitInterval, a + (t : ℝ) • v ∈ obstacle} = 0 := by
  let K : Submodule ℝ (AvoidanceSpace k) := (ℝ ∙ v)ᗮ
  let P := K.orthogonalProjectionOnto
  let _ : Fact (Module.finrank ℝ (AvoidanceSpace k) = k+1) := ⟨by simp [AvoidanceSpace]⟩
  have hdim : Module.finrank ℝ K = k := Submodule.finrank_orthogonal_span_singleton hv
  let ν : Measure K := μH[(Module.finrank ℝ K : ℝ)]
  have hz : ν (P '' obstacle) = 0 := by
    change μH[(Module.finrank ℝ K : ℝ)] (K.orthogonalProjectionOnto '' obstacle) = 0
    rw [hdim]
    apply le_antisymm _ (by positivity)
    exact (hausdorffMeasure_orthogonalProjectionOnto_le K (k : ℝ) obstacle
      (by positivity)).trans hzero.le
  have hsurj : Function.Surjective P := fun y => ⟨y, K.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have : IsAddHaarMeasure ν := by dsimp [ν]; infer_instance
  obtain ⟨c, _, hmap⟩ :=
    P.toLinearMap.exists_map_addHaar_eq_smul_addHaar volume ν hsurj
  have hq : QuasiMeasurePreserving P volume ν := by
    refine ⟨P.continuous.measurable, ?_⟩
    change (volume.map P.toLinearMap) ≪ ν
    rw [hmap]
    exact smul_absolutelyContinuous
  have hvP : P v = 0 := K.orthogonalProjectionOnto_eq_zero_iff.mpr
    ((ℝ ∙ v).le_orthogonal_orthogonal (Submodule.subset_span (by simp)))
  apply measure_mono_null _ (hq.preimage_null hz)
  rintro a ⟨t, ht⟩
  exact ⟨a + (t : ℝ) • v, ht, by simp [map_add, map_smul, hvP]⟩

theorem badEndpoints_null_of_hausdorff_null {k : ℕ} {obstacle : Set (AvoidanceSpace k)}
    (hc : IsClosed obstacle) (hzero : μH[(k : ℝ)] obstacle = 0) :
    (volume.prod volume) (badEndpoints obstacle) = 0 :=
  badEndpoints_null_of_fixed_displacements volume hc
    (fun _v hv => badStarts_null_of_hausdorff_null obstacle hzero hv)

theorem badEndpoints_null_of_open_sdiff {k : ℕ} {U G : Set (AvoidanceSpace k)}
    (hU : IsOpen U) (hG : IsOpen G) (hzero : μH[(k : ℝ)] (U \ G) = 0) :
    (volume.prod volume) (badEndpoints (U \ G)) = 0 := by
  obtain ⟨C, hC, hCU, hcov, _⟩ := hU.exists_iUnion_isClosed
  have hsub : badEndpoints (U \ G) ⊆ ⋃ n, badEndpoints (C n \ G) := by
    rintro p ⟨t, hut, hgt⟩
    rw [← hcov] at hut
    obtain ⟨n, hnt⟩ := mem_iUnion.mp hut
    exact mem_iUnion.mpr ⟨n, t, hnt, hgt⟩
  apply measure_mono_null hsub
  apply measure_iUnion_null_iff.mpr
  intro n
  have hpart : C n \ G ⊆ U \ G := fun _ hx => ⟨hCU n hx.1, hx.2⟩
  exact badEndpoints_null_of_hausdorff_null ((hC n).sdiff hG)
    (measure_mono_null hpart hzero)

theorem ae_segment_subset_of_hausdorff_null {k : ℕ} {U G : Set (AvoidanceSpace k)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hG : IsOpen G)
    (hzero : μH[(k : ℝ)] (U \ G) = 0) :
    ∀ᵐ p : AvoidanceSpace k × AvoidanceSpace k ∂(volume.prod volume),
      p.1 ∈ U → p.2 ∈ U → segment ℝ p.1 p.2 ⊆ G := by
  have havoid : ∀ᵐ p ∂(volume.prod volume), p ∉ badEndpoints (U \ G) := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_mem_eq] using badEndpoints_null_of_open_sdiff hU hG hzero
  filter_upwards [havoid] with p hp
  intro hstart hfinish q hq
  have hqu := hconv.segment_subset hstart hfinish hq
  rw [segment_eq_image'] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  by_contra hqg
  exact hp ⟨⟨t, ht⟩, hqu, hqg⟩

end Crossings
