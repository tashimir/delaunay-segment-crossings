-- Collision-free samples and ordering of sites on a marked phase arc.
import Crossings.SamplingLaw
import Crossings.Occupancy
import Mathlib.Probability.Independence.Basic

noncomputable section
namespace Crossings.CurveSampleDistinct
open Set Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Occupancy

theorem sample_injective {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] (n : ℕ) :
    ∀ᵐ x ∂sampleLaw μ n, Injective x := by
  let P := sampleLaw μ n
  have ind : iIndepFun (fun i : Fin n => fun x : Fin n → X => x i) P :=
    iIndepFun_pi (μ:=fun _ : Fin n => μ) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have pair (i j : Fin n) : ∀ᵐ x ∂P, i≠j → x i≠x j := by
    by_cases eq : i=j
    · exact Eventually.of_forall (fun _ h => (h eq).elim)
    have hp : MeasurePreserving (fun x : Fin n → X => (x i,x j)) P (μ.prod μ) := by
      refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),?_⟩
      have h := (ind.indepFun eq).map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
      rw [(measurePreserving_eval (fun _ : Fin n => μ) i).map_eq,
        (measurePreserving_eval (fun _ : Fin n => μ) j).map_eq] at h
      exact h
    have nondiag : ∀ᵐ q : X × X ∂μ.prod μ, q.1≠q.2 :=
      (ae_prod_iff_ae_ae measurableSet_diagonal.compl).mpr <| Eventually.of_forall fun t =>
        (μ.ae_ne t).mono (fun _ h => Ne.symm h)
    exact (hp.quasiMeasurePreserving.tendsto_ae.eventually nondiag).mono fun _ h _ => h
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (pair i))] with x hx
  exact fun i j h => by_contra fun ne => hx i j ne h

theorem on_support {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (V : Set E) {k : ℕ} (hk : 0<k) {m M : ℝ} (μ : Measure E) [IsProbabilityMeasure μ]
    (law : SamplingLaw.OnSupport V k μ m M) : NullSingletonClass μ := by
  let _ := nullSingletonClass_hausdorff (X:=E) (show (0:ℝ)<k by exact_mod_cast hk)
  constructor
  intro x
  by_cases hx : x∈V
  · have upper := (law.2 {x} (singleton_subset_iff.mpr hx) (measurableSet_singleton x)).2
    simp only [measureReal_def,measure_singleton,ENNReal.toReal_zero,zero_div,mul_zero] at upper
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm upper ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top μ _)
  · exact measure_mono_null (singleton_subset_iff.mpr hx) law.1

theorem distinct_phases {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] (n : ℕ)
    (W : Set X) (phase : X → ℝ) (unique : W.InjOn phase) :
    ∀ᵐ x ∂sampleLaw μ n, {i | x i∈W}.InjOn (fun j => phase (x j)) := by
  filter_upwards [sample_injective μ n] with x hx
  exact fun _ hu _ hv eq => hx (unique hu hv eq)

end Crossings.CurveSampleDistinct
