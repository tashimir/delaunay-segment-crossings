-- General position of finite independent samples on real-analytic curves.
import Crossings.AnalyticCurveGeneralPosition
import Crossings.SliceGeneralPosition
import Mathlib.Probability.Independence.Basic

noncomputable section
namespace Crossings.AnalyticCurveSamplingPosition
open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Function Metric Occupancy SliceGeneralPosition
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem hyperplane_null {γ : ℝ → E} (an : ∀ t, AnalyticAt ℝ γ t)
    (nonplanar : ∀ v : E, v≠0 → ∀ c : ℝ, ∃ t, ⟪v,γ t⟫_ℝ≠c)
    (ν : Measure ℝ) [NullSingletonClass ν] : HyperplaneNull (ν.map γ) := by
  intro v nv c
  have ct : Continuous γ := continuous_iff_continuousAt.mpr fun t => (an t).continuousAt
  have me : MeasurableSet {x : E | ⟪v,x⟫_ℝ=c} := (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  rw [Measure.map_apply ct.measurable me]
  obtain ⟨t₀,out⟩ := nonplanar v nv c
  have sc := AnalyticCurveGeneralPosition.countable_zeros (f:=fun t => ⟪v,γ t⟫_ℝ-c)
    (fun t => (((innerSL ℝ v).analyticAt _).comp (f:=γ) (an t)).sub analyticAt_const) ⟨t₀,sub_ne_zero.mpr out⟩
  exact (sc.mono fun t ht => sub_eq_zero.mpr ht).measure_zero ν

theorem iid_affine (μ : Measure E) [IsProbabilityMeasure μ] (hyp : HyperplaneNull μ)
    (k : ℕ) (hk : k≤Module.finrank ℝ E) :
    ∀ᵐ x ∂sampleLaw μ (k+1), AffineIndependent ℝ x := by
  let M := MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+1) => E) 0
  let Q := fun p : E × (Fin k → E) => LinearIndependent ℝ (fun i => p.2 i-p.1)
  have ct : Continuous (fun p : E × (Fin k → E) => fun i => p.2 i-p.1) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_snd).sub continuous_fst
  have me : MeasurableSet {p | Q p} := (isOpen_setOfPred_linearIndependent.preimage ct).measurableSet
  have pair : ∀ᵐ p ∂μ.prod (sampleLaw μ k), Q p :=
    (ae_prod_iff_ae_ae me).mpr (Eventually.of_forall (fun t => iid_independent μ hyp t k hk))
  have trans := (measurePreserving_piFinSuccAbove (fun _:Fin (k+1) => μ) 0).quasiMeasurePreserving.tendsto_ae pair
  filter_upwards [trans] with x hx
  rw [affineIndependent_iff_linearIndependent_vsub ℝ x 0]
  rw [← linearIndependent_equiv (finSuccAboveEquiv (0:Fin (k+1)))]
  simpa [Q,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,Fin.tail,Function.comp_def,
    finSuccAboveEquiv_apply, vsub_eq_sub] using hx

theorem subfamily {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {k n : ℕ} (e : Fin k ↪ Fin n) :
    MeasurePreserving (fun x : Fin n → X => x ∘ e) (sampleLaw μ n) (sampleLaw μ k) := by
  let eval (i : Fin n) (x : Fin n → X) := x i
  have h : iIndepFun eval (sampleLaw μ n) := iIndepFun_pi (μ:=fun _:Fin n => μ)
    (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hs := iIndepFun.precomp (g:=e) e.injective h
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)),?_⟩
  have eq := hs.map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)
  change (sampleLaw μ n).map (fun x : Fin n → X => fun i => x (e i)) = Measure.pi (fun _:Fin k => μ)
  refine eq.trans ?_
  congr 1
  funext i
  exact (measurePreserving_eval (fun _:Fin n => μ) (e i)).map_eq

theorem all_subfamilies (μ : Measure E) [IsProbabilityMeasure μ] (nulls : HyperplaneNull μ)
    (k n : ℕ) (hk : k≤Module.finrank ℝ E) :
    ∀ᵐ x ∂sampleLaw μ n, ∀ e : Fin (k+1) ↪ Fin n, AffineIndependent ℝ (x ∘ e) :=
  eventually_all.mpr fun e => (subfamily μ e).quasiMeasurePreserving.tendsto_ae
    (iid_affine μ nulls k hk)

end Crossings.AnalyticCurveSamplingPosition
