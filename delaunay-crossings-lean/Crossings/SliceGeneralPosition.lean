-- A query chosen before sampling almost surely avoids every sample facet.
import Crossings.Occupancy
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Convex.Combination

noncomputable section

namespace Crossings.SliceGeneralPosition

open Set MeasureTheory Crossings.Occupancy
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def HyperplaneNull (μ : Measure E) : Prop :=
  ∀ (v : E), v ≠ 0 → ∀ c : ℝ, μ {p | ⟪v,p⟫_ℝ = c}=0

omit [BorelSpace E] in
theorem translated_subspace_null {μ : Measure E} (hyp : HyperplaneNull μ)
    (q : E) (P : Submodule ℝ E) (proper : P ≠ ⊤) : μ {p | p-q ∈ P} = 0 := by
  have hperp : Pᗮ ≠ ⊥ := fun h => proper (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v,hv,hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  apply measure_mono_null (t:={p | ⟪v,p⟫_ℝ = ⟪v,q⟫_ℝ}) _ (hyp v hv₀ _)
  intro p hp
  have hz : ⟪v,p-q⟫_ℝ = 0 := (Submodule.mem_orthogonal' P v).mp hv _ hp
  exact sub_eq_zero.mp ((inner_sub_right _ _ _).symm.trans hz)

theorem iid_independent (μ : Measure E) [IsProbabilityMeasure μ] (hyp : HyperplaneNull μ)
    (q : E) (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ ω ∂sampleLaw μ k, LinearIndependent ℝ (fun i => ω i-q) := by
  classical
  induction k with
  | zero => exact Filter.Eventually.of_forall (fun _ => linearIndependent_empty_type)
  | succ k ih =>
    let tailLaw := sampleLaw μ k
    let add : E × (Fin k → E) → (Fin (k+1) → E) := fun p =>
      Fin.cons (p.1-q) (fun i => p.2 i-q)
    have ac : Continuous add := continuous_pi fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · change Continuous (fun p : E×(Fin k → E) => p.1-q)
        fun_prop
      · change Continuous (fun p : E×(Fin k → E) => p.2 j-q)
        fun_prop
    have hm : MeasurableSet {p | LinearIndependent ℝ (add p)} :=
      (isOpen_setOfPred_linearIndependent.preimage ac).measurableSet
    have hp : ∀ᵐ p ∂μ.prod tailLaw, LinearIndependent ℝ (add p) := by
      apply (Measure.ae_prod_iff_ae_ae hm).2
      apply (Measure.ae_ae_comm (p:=fun v w => LinearIndependent ℝ (add (v,w))) hm).2
      filter_upwards [ih (Nat.le_trans (Nat.le_succ k) hk)] with ω hω
      let P := Submodule.span ℝ (range (fun i => ω i-q))
      have nontop : P≠⊤ := fun h => by
        have hdim := finrank_le_of_span_eq_top h
        simp only [Fintype.card_fin] at hdim
        omega
      have outside : ∀ᵐ p ∂μ, p-q ∉ P :=
        ae_iff.mpr (by simpa only [not_not] using translated_subspace_null hyp q P nontop)
      filter_upwards [outside] with p hv
      exact linearIndependent_finCons.mpr ⟨hω,hv⟩
    have transport := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).quasiMeasurePreserving
    filter_upwards [transport.tendsto_ae hp] with ω hω
    have he : add ((MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+1) => E) 0) ω) =
        fun i => ω i-q := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [add,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,Fin.tail]
    exact he ▸ hω

end Crossings.SliceGeneralPosition
