-- Normalized arclength on the actual union of both stereographic circles, with a single representative of each angle in a half-open period.
import Crossings.AnalyticLinkArcCharts
import Crossings.CurveArcLengthWindows
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
namespace Crossings.AnalyticLinkSampling

open Set MeasureTheory Real CircleGeometry AnalyticLinkProjection AnalyticLinkEmbedding
open AnalyticLinkArcCharts CurveArcLengthWindows
open scoped ENNReal

def speed (f : Bool) (x : ℝ) := ‖deriv (curve f) x‖
def length (f : Bool) := ∫ x in fundamental, speed f x
def total := length true + length false

def raw (f : Bool) : Measure Space :=
  Measure.map (curve f) ((volume.withDensity (fun x => ENNReal.ofReal (speed f x))).restrict fundamental)

def sampling : Measure Space := ENNReal.ofReal (1/total) • (raw true+raw false)

theorem continuous_speed (f : Bool) : Continuous (speed f) := by
  have c : ContDiff ℝ 1 (curve f) := contDiff_iff_contDiffAt.mpr (fun u => (analytic_curve f u).contDiffAt)
  exact c.continuous_deriv_one.norm

theorem speed_integrable (f : Bool) : IntegrableOn (speed f) fundamental :=
  ((continuous_speed f).continuousOn.integrableOn_compact (isCompact_Icc (a:=left) (b:=left+2*π))).mono_set Ico_subset_Icc_self

theorem length_pos (f : Bool) : 0<length f := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) (speed_integrable f)).mpr
  have all : Function.support (speed f)=univ := by
    ext x; simp [Function.mem_support,speed,velocity_ne_zero]
  change 0<(volume.restrict fundamental) (Function.support (speed f))
  rw [all,Measure.restrict_apply_univ, fundamental,Real.volume_Ico,ENNReal.ofReal_pos]
  linarith [pi_pos]

theorem total_pos : 0<total := add_pos (length_pos true) (length_pos false)

private theorem mc (f : Bool) : Measurable (curve f) :=
  (continuous_iff_continuousAt.mpr (fun x => (analytic_curve f x).continuousAt)).measurable

theorem raw_univ (f : Bool) : raw f univ=ENNReal.ofReal (length f) := by
  rw [raw,Measure.map_apply (mc f) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
    withDensity_apply _ (show MeasurableSet fundamental from measurableSet_Ico)]
  exact (ofReal_integral_eq_lintegral_ofReal (speed_integrable f)
    (Filter.Eventually.of_forall (fun x => norm_nonneg _))).symm

theorem raw_image (f : Bool) {S : Set ℝ} (ms : MeasurableSet S) (hs : S⊆fundamental) :
    raw f (curve f '' S)=ENNReal.ofReal (∫ x in S, speed f x) := by
  have mg : MeasurableSet (curve f '' S) := ms.image_of_measurable_injOn (mc f) ((fundamental_inj f).mono hs)
  have pre : (curve f ⁻¹' (curve f '' S)) ∩ fundamental=S := by
    ext x
    constructor
    · rintro ⟨⟨v,hv,e⟩,hx⟩
      rwa [←fundamental_inj f (hs hv) hx e]
    · intro hx; exact ⟨⟨x,hx,rfl⟩,hs hx⟩
  rw [raw,Measure.map_apply (mc f) mg,Measure.restrict_apply ((mc f) mg),pre,withDensity_apply _ ms]
  exact (ofReal_integral_eq_lintegral_ofReal ((speed_integrable f).mono_set hs)
    (Filter.Eventually.of_forall (fun x => norm_nonneg _))).symm

private theorem no_cross (f g : Bool) (ne : f≠g) (u v : ℝ) : curve f u≠curve g v := by
  cases f <;> cases g
  all_goals first | exact (ne rfl).elim | exact separate _ _ | exact (separate _ _).symm

private theorem other_zero (f g : Bool) (ne : f≠g) {S : Set ℝ} (ms : MeasurableSet S) (hs : S⊆fundamental) :
    raw g (curve f '' S)=0 := by
  have mg : MeasurableSet (curve f '' S) := ms.image_of_measurable_injOn (mc f) ((fundamental_inj f).mono hs)
  have pre : curve g ⁻¹' (curve f '' S)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨u,_,e⟩
    exact no_cross f g ne u x e
  rw [raw,Measure.map_apply (mc g) mg,pre,measure_empty]

theorem image_mass (f : Bool) {S : Set ℝ} (ms : MeasurableSet S) (hs : S⊆fundamental) :
    sampling (curve f '' S)=ENNReal.ofReal ((∫ x in S, speed f x)/total) := by
  rw [sampling,Measure.smul_apply,Measure.add_apply]
  have sum : raw true (curve f '' S) + raw false (curve f '' S)=ENNReal.ofReal (∫ x in S, speed f x) := by
    cases f
    · rw [other_zero false true (by decide) ms hs,zero_add,raw_image false ms hs]
    · rw [other_zero true false (by decide) ms hs,add_zero,raw_image true ms hs]
  rw [sum]
  change ENNReal.ofReal (1/total)*ENNReal.ofReal (∫ x in S, speed f x)=_
  rw [←ENNReal.ofReal_mul (by have ht := total_pos; positivity)]
  congr 1
  ring

instance : IsProbabilityMeasure sampling := by
  constructor
  rw [sampling,Measure.smul_apply,Measure.add_apply,raw_univ,raw_univ,←ENNReal.ofReal_add (length_pos true).le (length_pos false).le]
  change ENNReal.ofReal (1/total)*ENNReal.ofReal total=1
  rw [←ENNReal.ofReal_mul (by have ht := total_pos; positivity),one_div,inv_mul_cancel₀ total_pos.ne',ENNReal.ofReal_one]

theorem image_fundamental (f : Bool) : curve f '' fundamental=range (curve f) := by
  apply Subset.antisymm (image_subset_range _ _)
  rintro p ⟨u,rfl⟩
  let : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩
  let x := AddCircle.equivIco (2*π:ℝ) left (u : AddCircle (2*π:ℝ))
  refine ⟨x,x.property,?_⟩
  exact congrArg (circle f) (AddCircle.coe_equivIco (p:=2*π) (a:=left) (y:=(u : AddCircle (2*π:ℝ))))

theorem component_mass (f : Bool) : sampling (range (curve f))=ENNReal.ofReal (length f/total) := by
  rw [←image_fundamental f]
  exact image_mass f measurableSet_Ico Subset.rfl

theorem chart_interval (i : Fin 3) {u v : ℝ} (hu : left≤u) (hv : v≤right) :
    sampling (AnalyticLinkExterior.arcPoint i '' Icc u v)=
      ENNReal.ofReal (arcMass (curve (branch i)) total (u+offset i) (v+offset i)) := by
  have seteq : AnalyticLinkExterior.arcPoint i '' Icc u v=curve (branch i) '' Icc (u+offset i) (v+offset i) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x+offset i,⟨by linarith [hx.1],by linarith [hx.2]⟩,(param i x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x-offset i,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
      rw [param,sub_add_cancel]
  rw [seteq]
  apply image_mass _ measurableSet_Icc
  apply Subset.trans _ (translated_subset i)
  exact Icc_subset_Icc (by linarith) (by linarith)

theorem physical_window_mass (i : Fin 3) {u v : ℝ} (hu : left≤u) (uv : u≤v) (hv : v≤right) :
    sampling (AnalyticLinkExterior.arcPoint i '' Icc u v)=
      ENNReal.ofReal (arcMass (AnalyticLinkExterior.arcPoint i) total u v) := by
  rw [chart_interval i hu hv]
  apply congrArg ENNReal.ofReal
  unfold arcMass
  apply congrArg (fun x : ℝ => x/total)
  have p : AnalyticLinkExterior.arcPoint i=fun x => curve (branch i) (x+offset i) := funext (param i)
  rw [p]
  simp only [deriv_comp_add_const]
  let f (x : ℝ) := ‖deriv (curve (branch i)) x‖
  have tr := intervalIntegral.integral_comp_add_right (a:=u) (b:=v) f (offset i)
  rw [intervalIntegral.integral_of_le uv,intervalIntegral.integral_of_le (by linarith : u+offset i≤v+offset i)] at tr
  simpa only [integral_Icc_eq_integral_Ioc,f] using tr.symm

theorem raw_singleton (f : Bool) (p : Space) : raw f {p}=0 := by
  by_cases h : p∈curve f '' fundamental
  · obtain ⟨u,hu,rfl⟩ := h
    have one := raw_image f (measurableSet_singleton u) (singleton_subset_iff.mpr hu)
    simpa using one
  · have empty : curve f ⁻¹' {p} ∩ fundamental=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro u ⟨hx,hu⟩
      exact h ⟨u,hu,hx⟩
    rw [raw,Measure.map_apply (mc f) (measurableSet_singleton p),
      Measure.restrict_apply ((mc f) (measurableSet_singleton p)),empty,measure_empty]

instance : NullSingletonClass sampling := ⟨fun p => by simp [sampling,raw_singleton]⟩

theorem chart_width_bounds (i : Fin 3) : ∃ l>0, ∃ L>0, ∀ u v,
    left≤u → u≤v → v≤right →
    l*(v-u) ≤ sampling.real (AnalyticLinkExterior.arcPoint i '' Icc u v) ∧
    sampling.real (AnalyticLinkExterior.arcPoint i '' Icc u v) ≤ L*(v-u) := by
  let f := branch i
  have c : ContDiff ℝ 1 (curve f) := contDiff_iff_contDiffAt.mpr (fun u => (analytic_curve f u).contDiffAt)
  have lr : left+offset i≤right+offset i := by dsimp [left,right]; linarith
  obtain ⟨l,hl,L,hL,bounds⟩ := phase_mass (curve f) lr total_pos c.continuous_deriv_one.continuousOn
    (fun x _ => velocity_ne_zero f x)
  refine ⟨l,hl,L,hL,fun u v hu uv hv => ?_⟩
  have width := bounds (u+offset i) (v+offset i) (by linarith) (by linarith) (by linarith)
  have pos : 0≤arcMass (curve f) total (u+offset i) (v+offset i) :=
    div_nonneg (integral_nonneg fun _ => norm_nonneg _) total_pos.le
  rw [measureReal_def,chart_interval i hu hv,ENNReal.toReal_ofReal pos]
  simpa only [add_sub_add_right_eq_sub] using width

end Crossings.AnalyticLinkSampling
