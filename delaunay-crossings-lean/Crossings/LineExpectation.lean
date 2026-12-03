-- Expected crossing count on the real line, including repeated sites.
import Crossings.LineGeometry
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Crossings
open MeasureTheory Set
open scoped BigOperators Classical

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

def sampleSites (X : Fin n → Ω → ℝ) (ω : Ω) : Finset ℝ :=
  Finset.univ.image (fun i => X i ω)

private theorem measurable_filtered_image_card (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (p : Ω → ℝ → Prop)
    (hp : ∀ i, MeasurableSet {ω | p ω (X i ω)}) (t : Finset (Fin n)) :
    Measurable (fun ω => (((t.image (fun i => X i ω)).filter (p ω)).card)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    let good := {ω | p ω (X i ω) ∧ ∀ j ∈ t, X i ω ≠ X j ω}
    have hdistinct : MeasurableSet {ω | ∀ j ∈ t, X i ω ≠ X j ω} := by
      simp only [Set.ofPred_forall]
      apply t.measurableSet_biInter
      intro j _
      exact (measurableSet_eq_fun (hX i) (hX j)).compl
    have hg : MeasurableSet good := (hp i).inter hdistinct
    let c := fun ω => ((t.image (fun j => X j ω)).filter (p ω)).card
    have hc : Measurable c := ih
    have hpiece : Measurable (good.piecewise (fun ω => c ω + 1) c) :=
      Measurable.piecewise hg (hc.add measurable_const) hc
    convert hpiece using 1
    funext ω
    by_cases hpred : p ω (X i ω)
    · by_cases hdup : X i ω ∈ t.image (fun j => X j ω)
      · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hdup
        have hw : ω ∉ good := fun h => h.2 j hj hji.symm
        simp [Set.piecewise, hw, Finset.image_insert, hdup, c]
      · have hw : ω ∈ good := ⟨hpred, fun j hj heq =>
          hdup (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩)⟩
        simp [Set.piecewise, hw, Finset.image_insert, Finset.filter_insert,
          hpred, hdup, c]
    · have hw : ω ∉ good := fun h => hpred h.1
      simp [Set.piecewise, hw, Finset.image_insert, Finset.filter_insert, hpred, c]

theorem measurable_lineCount (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (a b : ℝ) :
    Measurable (fun ω => lineCount (sampleSites X ω) a b) := by
  classical
  apply measurable_filtered_image_card X hX
    (fun ω x => HitsFrom (sampleSites X ω) a b x)
  intro i
  simp only [HitsFrom, sampleSites, Finset.exists_mem_image, Finset.forall_mem_image,
    Finset.mem_univ, true_and, forall_const, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  have hsucc : MeasurableSet {ω | ∀ k : Fin n, X i ω < X k ω → X j ω ≤ X k ω} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    exact (measurableSet_lt (hX i) (hX k)).imp (measurableSet_le (hX j) (hX k))
  exact (measurableSet_lt (hX i) (hX j)).inter (hsucc.inter
    ((measurableSet_lt (hX i) measurable_const).inter
      (measurableSet_lt measurable_const (hX j))))

theorem integrable_lineCount (P : Measure Ω) [IsFiniteMeasure P]
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (a b : ℝ) :
    Integrable (fun ω => (lineCount (sampleSites X ω) a b : ℝ)) P := by
  apply (integrable_const (n : ℝ)).mono'
    ((measurable_from_nat (f := fun k => (k : ℝ))).comp
      (measurable_lineCount X hX a b)).aestronglyMeasurable
  filter_upwards with ω
  have hcard : lineCount (sampleSites X ω) a b ≤ n := by
    unfold lineCount sampleSites
    calc
      _ ≤ _ := Finset.card_filter_le _ _
      _ ≤ _ := Finset.card_image_le
      _ = n := by simp
  simpa using (show (lineCount (sampleSites X ω) a b : ℝ) ≤ n by exact_mod_cast hcard)

theorem integral_lineCount_le (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ)
    (X : Fin n → Ω → ℝ) (hX : ∀ i, MeasurePreserving (X i) P μ) {a b : ℝ} (hab : a ≤ b) :
    (∫ ω, (lineCount (sampleSites X ω) a b : ℝ) ∂P) ≤ 1 + n * μ.real (Icc a b) := by
  classical
  let E := fun i => X i ⁻¹' Icc a b
  let Y := fun i => (E i).indicator (1 : Ω → ℝ)
  have hE (i) : MeasurableSet (E i) := (hX i).measurable measurableSet_Icc
  have hY (i) : Integrable (Y i) P := (integrable_const (1 : ℝ)).indicator (hE i)
  have hsum : Integrable (fun ω => ∑ i, Y i ω) P :=
    integrable_finsetSum _ (fun i _ => hY i)
  have hpoint (ω) : (lineCount (sampleSites X ω) a b : ℝ) ≤ 1 + ∑ i, Y i ω := by
    have h := lineCount_le (sampleSites X ω) hab
    have hc : ((sampleSites X ω).filter (fun x => x ∈ Icc a b)).card ≤
        (Finset.univ.filter (fun i => X i ω ∈ Icc a b)).card := by
      unfold sampleSites
      rw [Finset.filter_image]
      exact Finset.card_image_le
    have hs := h.trans (Nat.add_le_add_left hc 1)
    have hreal : (lineCount (sampleSites X ω) a b : ℝ) ≤
        1 + ((Finset.univ.filter (fun i => X i ω ∈ Icc a b)).card : ℝ) := by
      exact_mod_cast hs
    simpa [Y, E, Set.indicator, Finset.sum_ite] using hreal
  have hmass (i) : (∫ ω, Y i ω ∂P) = μ.real (Icc a b) :=
    (integral_indicator_one (hE i)).trans
      ((hX i).measureReal_preimage measurableSet_Icc.nullMeasurableSet)
  calc
    _ ≤ ∫ ω, 1 + ∑ i, Y i ω ∂P :=
      integral_mono (integrable_lineCount P X (fun i => (hX i).measurable) a b)
        ((integrable_const (1 : ℝ)).add hsum) hpoint
    _ = _ := by
      rw [integral_add (integrable_const (1 : ℝ)) hsum, integral_finsetSum _ (fun i _ => hY i)]
      simp [hmass]

theorem iid_lineCount_le_normalized (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) {u v a b M₀ : ℝ} (_huv : u < v) (hab : a ≤ b)
    (hs : Icc a b ⊆ Icc u v)
    (hdensity : ∀ E : Set ℝ, E ⊆ Icc u v → MeasurableSet E →
      μ.real E ≤ M₀ * (volume.real E / (v - u))) :
    (∫ x : Fin n → ℝ, (lineCount (Finset.univ.image x) a b : ℝ)
      ∂(Measure.pi (fun _ : Fin n => μ))) ≤ 1 + (M₀ / (v - u)) * n * (b - a) := by
  have h := integral_lineCount_le (Measure.pi (fun _ : Fin n => μ)) μ
    (fun i x => x i) (fun i => measurePreserving_eval (fun _ : Fin n => μ) i) hab
  have hmass := hdensity (Icc a b) hs measurableSet_Icc
  rw [Real.volume_real_Icc_of_le hab] at hmass
  calc
    _ ≤ _ := h
    _ ≤ 1 + n * (M₀ * ((b - a) / (v - u))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg n))
    _ = _ := by ring

end Crossings
