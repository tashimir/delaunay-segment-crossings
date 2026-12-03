-- Ambient probabilities of the base patches, tip patches and collectors in an interface window.
import Crossings.IntrinsicWindows
import Crossings.SamplingLaw

noncomputable section

namespace Crossings.InterfacePatchMass

open MeasureTheory Set Metric Crossings.ChartMass Crossings.IntrinsicWindows
open Crossings.SamplingLaw Crossings.TangentIncidence

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "δ" => Module.finrank ℝ D

theorem uniform_patches {V : Set E} [Nonempty V] (hV : IsCompact V)
    (T : E → Submodule ℝ E) (atlas : RegularTangentAtlas D V T) (hδ : 0 < δ)
    {ε m M K : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hK : 0 < K) :
    ∃ a > (0:ℝ), ∃ A > (0:ℝ), ∃ τ > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) τ,
      (∀ x : V, ∀ e ∈ T (x:E), ‖e‖ = 1 → ∃ W : Set E,
        MeasurableSet W ∧ W ⊆ V ∧ (∀ y ∈ W, ‖y-((x:E)+t • e)‖ ≤ ε*t) ∧
        ∀ (μ : Measure E) [IsProbabilityMeasure μ], OnSupport V δ μ m M → a*t^δ ≤ μ.real W) ∧
      (∀ x : V, ∀ (μ : Measure E) [IsProbabilityMeasure μ], OnSupport V δ μ m M →
        a*t^δ ≤ μ.real (V ∩ closedBall (x:E) t)) ∧
      (∀ x : V, ∀ (μ : Measure E) [IsProbabilityMeasure μ], OnSupport V δ μ m M →
        μ.real (closedBall (x:E) (K*t)) ≤ A*t^δ) := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let ε' := min ε 1
  have he : 0 < ε' := lt_min hε one_pos
  obtain ⟨a,ha,tw,htw,hpatch⟩ := SignedAtlas.uniform_on_support hV T atlas he hm
  obtain ⟨charts,cover⟩ := atlas.chart_cover
  obtain ⟨_,_,A,hA,tc,htc,hcollect⟩ := uniform_patch_collector_mass charts
    (fun x => ⟨x,cover x⟩) hm hM (ε := 1) one_pos hK
  have hdim := (isClosed_tangent_incidence hV.isClosed T atlas).2
  have hVm := hV.isClosed.measurableSet
  refine ⟨min a (a/2^δ),lt_min ha (by positivity),A,hA,min tw tc,lt_min htw htc,?_⟩
  intro t ht
  have ht₁ := ht.2.trans (min_le_left _ _)
  have ht₂ := ht.2.trans (min_le_right _ _)
  have htn : 0 ≤ t^δ := pow_nonneg ht.1.le _
  refine ⟨?_,?_,?_⟩
  · intro x e hmem hunit
    obtain ⟨W,ho,hs,hmass⟩ := hpatch x e hmem hunit t ⟨ht.1,ht₁⟩
    refine ⟨Subtype.val '' W,(MeasurableEmbedding.subtype_coe hVm).measurableSet_image' ho.measurableSet,
      (by rintro y ⟨z,hz,rfl⟩; exact z.property),?_,?_⟩
    · rintro y ⟨z,hz,rfl⟩
      exact (hs z hz).trans (mul_le_mul_of_nonneg_right (min_le_left ε 1) ht.1.le)
    · intro μ _ hμ
      obtain ⟨ρ,_,eqn,law⟩ := exists_intrinsic_law hVm μ hμ
      rw [← eqn,(ambient_patch hVm ρ ho.measurableSet).2]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) htn).trans (hmass ρ M law)
  · intro x μ _ hμ
    obtain ⟨ρ,hprob,eqn,law⟩ := exists_intrinsic_law hVm μ hμ
    have := hprob
    have low := minimum_ball_lower T hδ hdim (min_le_right ε 1) hpatch x t ⟨ht.1,ht₁⟩ ρ law
    have hid : (Subtype.val '' closedBall x t : Set E) = V ∩ closedBall (x:E) t := by
      ext y
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.property,hw⟩
      · rintro ⟨hy,hd⟩
        exact ⟨⟨y,hy⟩,hd,rfl⟩
    rw [← hid,← eqn,(ambient_patch hVm ρ measurableSet_closedBall).2]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) htn).trans low
  · intro x μ _ hμ
    obtain ⟨ρ,_,eqn,law⟩ := exists_intrinsic_law hVm μ hμ
    obtain ⟨i,hi⟩ := hcollect x
    rw [← eqn,ambient_ball ρ x (K*t)]
    exact (hi ρ law t ht.1 ht₂).2

end Crossings.InterfacePatchMass
