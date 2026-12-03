-- Normalized arclength on a regular embedded space circle, using one representative per angle.
import Crossings.CurveArcSampling
import Crossings.SmoothAngularGraph
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace Crossings.SmoothCircleLength
open Topology Set Function Filter MeasureTheory Real CircleGeometry CurveArcLengthWindows CurveArcSampling
open scoped ENNReal ContDiff Topology

structure Loop where
  curve : ℝ → Space
  smooth : ContDiff ℝ ∞ curve
  regular : ∀ t, deriv curve t ≠ 0
  periodic : Periodic curve (2*π)
  embedded : IsClosedEmbedding (periodic.lift : Angle → Space)

variable (L : Loop)
def periodSet := Ico (-π) (-π+2*π)
def Loop.circle : Angle → Space := L.periodic.lift
def Loop.Γ := range L.circle
def Loop.speed (x : ℝ) := ‖deriv L.curve x‖
def Loop.length := ∫ x in periodSet, L.speed x
def Loop.raw : Measure Space :=
  Measure.map L.curve ((volume.withDensity (fun x => ENNReal.ofReal (L.speed x))).restrict periodSet)
def Loop.sampling : Measure Space := ENNReal.ofReal (1/L.length) • L.raw

theorem Loop.range_curve : range L.curve = L.Γ := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨(t : Angle), rfl⟩
  · rintro _ ⟨a, rfl⟩
    induction a using Angle.induction_on with | _ t => exact ⟨t, rfl⟩

theorem Loop.connected : IsConnected L.Γ := by
  rw [← L.range_curve]
  exact isConnected_range L.smooth.continuous

theorem Loop.speed_continuous : Continuous L.speed :=
  (L.smooth.of_le (by simp) : ContDiff ℝ 1 L.curve).continuous_deriv_one.norm

theorem Loop.speed_integrable : IntegrableOn L.speed periodSet :=
  (L.speed_continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

theorem Loop.length_pos : 0<L.length := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) L.speed_integrable).mpr
  have all : Function.support L.speed=univ := by
    ext x; simp [Function.mem_support,Loop.speed,L.regular]
  change 0<(volume.restrict periodSet) (Function.support L.speed)
  rw [all,Measure.restrict_apply_univ,periodSet,Real.volume_Ico,ENNReal.ofReal_pos]
  linarith [pi_pos]

theorem Loop.inj_period : InjOn L.curve periodSet := by
  intro u hu v hv eq
  have ag := L.embedded.injective (a₁:=(u : Angle)) (a₂:=(v : Angle)) eq
  let : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩
  have same := congrArg (AddCircle.equivIco (2*π:ℝ) (-π)) ag
  change AddCircle.equivIco (2*π:ℝ) (-π) (u : AddCircle (2*π:ℝ))=
    AddCircle.equivIco (2*π:ℝ) (-π) (v : AddCircle (2*π:ℝ)) at same
  rw [AddCircle.equivIco_coe_eq hu,AddCircle.equivIco_coe_eq hv] at same
  exact congrArg Subtype.val same

theorem Loop.raw_univ : L.raw univ=ENNReal.ofReal L.length := by
  rw [Loop.raw,Measure.map_apply L.smooth.continuous.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,withDensity_apply _ (show MeasurableSet periodSet from measurableSet_Ico)]
  exact (ofReal_integral_eq_lintegral_ofReal L.speed_integrable
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))).symm

theorem Loop.raw_image {S : Set ℝ} (ms : MeasurableSet S) (hs : S⊆periodSet) :
    L.raw (L.curve '' S)=ENNReal.ofReal (∫ x in S, L.speed x) := by
  have mc := L.smooth.continuous.measurable
  have mg := ms.image_of_measurable_injOn mc (L.inj_period.mono hs)
  have pre : (L.curve ⁻¹' (L.curve '' S)) ∩ periodSet=S := by
    ext x
    constructor
    · rintro ⟨⟨v,hv,e⟩,hx⟩
      rwa [←L.inj_period (hs hv) hx e]
    · intro hx; exact ⟨⟨x,hx,rfl⟩,hs hx⟩
  rw [Loop.raw,Measure.map_apply mc mg,Measure.restrict_apply (mc mg),pre,withDensity_apply _ ms]
  exact (ofReal_integral_eq_lintegral_ofReal (L.speed_integrable.mono_set hs)
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))).symm

instance (L : Loop) : IsProbabilityMeasure L.sampling := by
  constructor
  rw [Loop.sampling,Measure.smul_apply,L.raw_univ]
  change ENNReal.ofReal (1/L.length)*ENNReal.ofReal L.length=1
  rw [←ENNReal.ofReal_mul (by have h:=L.length_pos; positivity),one_div,
    inv_mul_cancel₀ L.length_pos.ne',ENNReal.ofReal_one]

theorem Loop.image_mass {S : Set ℝ} (ms : MeasurableSet S) (hs : S⊆periodSet) :
    L.sampling.real (L.curve '' S)=(∫ x in S, L.speed x)/L.length := by
  rw [measureReal_def,Loop.sampling,Measure.smul_apply,L.raw_image ms hs]
  change (ENNReal.ofReal (1/L.length)*ENNReal.ofReal (∫ x in S, L.speed x)).toReal=_
  rw [←ENNReal.ofReal_mul (by have h:=L.length_pos; positivity),one_div,inv_mul_eq_div,
    ENNReal.toReal_ofReal (show 0≤(∫ x in S, L.speed x)/L.length from
      div_nonneg (integral_nonneg fun _ => norm_nonneg _) L.length_pos.le)]

instance (L : Loop) : NullSingletonClass L.sampling := by
  constructor
  intro p
  suffices L.raw {p}=0 by simp [Loop.sampling,this]
  by_cases h : p∈L.curve '' periodSet
  · obtain ⟨u,hu,rfl⟩ := h
    simpa using L.raw_image (measurableSet_singleton u) (singleton_subset_iff.mpr hu)
  · have empty : L.curve ⁻¹' {p} ∩ periodSet=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hu⟩
      exact h ⟨x,hu,hx⟩
    have mc := L.smooth.continuous.measurable
    rw [Loop.raw,Measure.map_apply mc (measurableSet_singleton p),
      Measure.restrict_apply (mc (measurableSet_singleton p)),empty,measure_empty]

theorem Loop.compact : IsCompact L.Γ := by
  let : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩
  let : CompactSpace Angle := inferInstanceAs (CompactSpace (AddCircle (2*π:ℝ)))
  exact @isCompact_range Angle Space _ _ ‹CompactSpace Angle› L.circle L.embedded.continuous

theorem Loop.supported : L.sampling L.Γᶜ=0 := by
  have pre : L.curve ⁻¹' L.Γᶜ=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x hx => hx ⟨(x:Angle),rfl⟩
  simp [Loop.sampling,Loop.raw,Measure.map_apply L.smooth.continuous.measurable
    L.compact.isClosed.measurableSet.compl,pre]
end Crossings.SmoothCircleLength
