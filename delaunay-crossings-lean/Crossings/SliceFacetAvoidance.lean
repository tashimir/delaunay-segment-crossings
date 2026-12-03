-- Independent restrictions of a random sample and the exclusion of fixed query points from the boundaries of any sampled simplex.
import Crossings.SliceGeneralPosition

noncomputable section

namespace Crossings.SliceFacetAvoidance

open Set MeasureTheory Crossings.SliceGeneralPosition Crossings.Occupancy

variable {X : Type*} [MeasurableSpace X]

private theorem restrictionLaw {k n : ℕ} (F : Fin k ↪ Fin n) (ν : Measure X)
    [IsProbabilityMeasure ν] : MeasurePreserving (fun ω : Fin n → X => ω ∘ F)
      (sampleLaw ν n) (sampleLaw ν k) := by
  classical
  let T := ((range F)ᶜ : Set (Fin n))
  let G := (Fintype.equivFin T).symm
  let e := ((Equiv.ofInjective F F.injective).sumCongr G).trans (Equiv.Set.sumCompl (range F))
  have a := measurePreserving_arrowCongr' (fun _ : Fin n => ν)
    (fun _ : Fin k ⊕ Fin (Fintype.card T) => ν) e.symm (MeasurableEquiv.refl X)
    (fun _ => MeasurePreserving.id ν)
  have b := measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (Fintype.card T) => ν)
  exact (measurePreserving_fst.comp (b.comp a))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem restricted_displacements {V : Set E} (ν : Measure V) [IsProbabilityMeasure ν]
    (hyp : HyperplaneNull (ν.map ((↑) : V → E))) (q : E) {k n : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ ω ∂sampleLaw ν n, ∀ F : Fin k ↪ Fin n, LinearIndependent ℝ (fun i => (ω (F i):E)-q) := by
  classical
  let f : V → E := Subtype.val
  let μ := ν.map f
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ν.map f))
  have m : MeasurePreserving (fun ω : Fin k → V => f ∘ ω) (sampleLaw ν k) (sampleLaw μ k) :=
    ⟨Measurable.of_eval (fun j => measurable_subtype_coe.comp (measurable_pi_apply j)),
      Measure.pi_map_pi (f:=fun _ => f) (μ:=fun _ => ν) (fun _ => measurable_subtype_coe.aemeasurable)⟩
  apply ae_all_iff.mpr
  intro F
  exact (m.comp (restrictionLaw F ν)).quasiMeasurePreserving.tendsto_ae
    (iid_independent μ hyp q k hk)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

theorem outside_hull {ι : Type*} [Fintype ι] (v : ι → E) (q : E)
    (hi : LinearIndependent ℝ (fun j => v j-q)) : q ∉ convexHull ℝ (range v) := by
  classical
  intro hq
  rw [convexHull_range_eq_exists_affineCombination] at hq
  obtain ⟨S,w,_,sum,atq⟩ := hq
  have rep := S.affineCombination_eq_linear_combination v w sum
  rw [rep] at atq
  have rel : ∑ j ∈ S, w j • (v j-q)=0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum,one_smul,atq,sub_self]
  have zer := (linearIndependent_iff'.mp hi) S w rel
  have zero : ∑ j ∈ S, w j=0 := Finset.sum_eq_zero (fun j hj => zer j hj)
  linarith

end Crossings.SliceFacetAvoidance
