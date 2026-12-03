-- Normalized arclength of the phase intervals used in the three marked arcs.
import Crossings.CurvePhaseGrid
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace Crossings.CurveArcLengthWindows
open Set Filter MeasureTheory
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def arcMass (φ : ℝ → E) (total u v : ℝ) := (∫ x in Icc u v, ‖deriv φ x‖)/total

theorem phase_mass (φ : ℝ → E) {A B total : ℝ} (ab : A≤B) (tot : 0<total)
    (cs : ContinuousOn (deriv φ) (Icc A B)) (reg : ∀ x∈Icc A B, deriv φ x≠0) :
    ∃ l>0, ∃ L>0, ∀ u v, A≤u → u≤v → v≤B →
      l*(v-u) ≤ arcMass φ total u v ∧ arcMass φ total u v ≤ L*(v-u) := by
  have nonempty : (Icc A B).Nonempty := ⟨A,le_rfl,ab⟩
  obtain ⟨x,hx,lo⟩ := isCompact_Icc.exists_isMinOn nonempty cs.norm
  obtain ⟨y,hy,hi⟩ := isCompact_Icc.exists_isMaxOn nonempty cs.norm
  refine ⟨‖deriv φ x‖/total,div_pos (norm_pos_iff.mpr (reg _ hx)) tot,
    ‖deriv φ y‖/total,div_pos (norm_pos_iff.mpr (reg _ hy)) tot,?_⟩
  intro u v au uv vb
  let I := Icc u v
  have inside : I ⊆ Icc A B := Icc_subset_Icc au vb
  have int : IntegrableOn (fun t => ‖deriv φ t‖) I := (cs.norm.mono inside).integrableOn_compact isCompact_Icc
  have finite : volume I≠⊤ := isCompact_Icc.measure_ne_top
  have lower := setIntegral_mono_on (integrableOn_const (C:=‖deriv φ x‖) finite) int measurableSet_Icc
    (fun t ht => lo (inside ht))
  have upper := setIntegral_mono_on int (integrableOn_const (C:=‖deriv φ y‖) finite) measurableSet_Icc
    (fun t ht => hi (inside ht))
  simp only [I,setIntegral_const,Real.volume_real_Icc_of_le uv,smul_eq_mul] at lower upper
  unfold arcMass
  constructor
  · apply (le_div_iff₀ tot).mpr
    calc
      ‖deriv φ x‖/total*(v-u)*total = (v-u)*‖deriv φ x‖ := by field_simp
      _ ≤ _ := lower
  · apply (div_le_iff₀ tot).mpr
    calc
      _ ≤ (v-u)*‖deriv φ y‖ := upper
      _ = ‖deriv φ y‖/total*(v-u)*total := by field_simp

end Crossings.CurveArcLengthWindows
