-- Tangent and chord contributions to the secant differential.
import Crossings.Secant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

open scoped BigOperators

noncomputable section

namespace Crossings.Secant

private theorem line_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x v : V) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

theorem secant_fderiv_apply {δ r d : ℕ} (φ : Fin (r + 1) → Site δ → Site d)
    (z v : Parameters δ r) (hφ : ∀ i, ContDiffAt ℝ 1 (φ i) (z.1 i)) :
    fderiv ℝ (secantMap φ) z v =
      (∑ i : Fin r, z.2 i • fderiv ℝ (φ i.castSucc) (z.1 i.castSucc) (v.1 i.castSucc)) +
      (1 - ∑ i : Fin r, z.2 i) •
        fderiv ℝ (φ (Fin.last r)) (z.1 (Fin.last r)) (v.1 (Fin.last r)) +
      ∑ i : Fin r, v.2 i • (φ i.castSucc (z.1 i.castSucc) - φ (Fin.last r) (z.1 (Fin.last r))) := by
  have hs (i : Fin (r + 1)) :
      HasDerivAt (fun t : ℝ => φ i (z.1 i + t • v.1 i))
        (fderiv ℝ (φ i) (z.1 i) (v.1 i)) 0 :=
    ((hφ i).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_deriv (z.1 i) (v.1 i)) (by simp)
  have hw (i : Fin r) := line_deriv (z.2 i) (v.2 i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hw i).smul (hs i.castSucc))
  have hlast := ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hw i)).const_sub 1).smul
    (hs (Fin.last r))
  have htotal := ((contDiffAt_secantMap hφ).differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (line_deriv z v) (by simp)
  have heq := htotal.unique (hsum.add hlast)
  simp only [Finset.sum_add_distrib, zero_smul, add_zero, neg_smul,
    smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at heq ⊢
  rw [heq]
  abel

theorem secant_fderiv_range_le_iff {δ r d : ℕ} (φ : Fin (r + 1) → Site δ → Site d)
    (z : Parameters δ r) (hφ : ∀ i, ContDiffAt ℝ 1 (φ i) (z.1 i))
    (hfirst : ∀ i : Fin r, z.2 i ≠ 0) (hlast : 1 - ∑ i : Fin r, z.2 i ≠ 0)
    (W : Submodule ℝ (Site d)) :
    (fderiv ℝ (secantMap φ) z).range ≤ W ↔
      (∀ i : Fin r, φ i.castSucc (z.1 i.castSucc) - φ (Fin.last r) (z.1 (Fin.last r)) ∈ W) ∧
      (∀ i : Fin (r + 1), ∀ u : Site δ, fderiv ℝ (φ i) (z.1 i) u ∈ W) := by
  classical
  constructor
  · intro hW
    have hmem (v : Parameters δ r) := hW (show fderiv ℝ (secantMap φ) z v ∈
        (fderiv ℝ (secantMap φ) z).range from ⟨v, rfl⟩)
    constructor
    · intro i
      have hc := hmem (0, Pi.single i 1)
      rw [secant_fderiv_apply φ z _ hφ] at hc
      simpa [Pi.single_apply, ite_smul] using hc
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · intro u
        have ht := hmem (Pi.single (Fin.last r) u, 0)
        rw [secant_fderiv_apply φ z _ hφ] at ht
        have hscaled : (1 - ∑ k : Fin r, z.2 k) •
            fderiv ℝ (φ (Fin.last r)) (z.1 (Fin.last r)) u ∈ W := by
          simpa [Pi.single_apply] using ht
        simpa [smul_smul, hlast] using W.smul_mem (1 - ∑ k : Fin r, z.2 k)⁻¹ hscaled
      · intro u
        have ht := hmem (Pi.single k.castSucc u, 0)
        rw [secant_fderiv_apply φ z _ hφ] at ht
        have hscaled : z.2 k • fderiv ℝ (φ k.castSucc) (z.1 k.castSucc) u ∈ W := by
          simpa [Pi.single_apply, apply_ite, smul_ite] using ht
        simpa [smul_smul, hfirst k] using W.smul_mem (z.2 k)⁻¹ hscaled
  · rintro ⟨hchord, htangent⟩ _ ⟨v, rfl⟩
    change (fderiv ℝ (secantMap φ) z) v ∈ W
    rw [secant_fderiv_apply φ z v hφ]
    exact W.add_mem
      (W.add_mem (W.sum_mem fun _ _ => W.smul_mem _ (htangent _ _)) (W.smul_mem _ (htangent _ _)))
      (W.sum_mem fun i _ => W.smul_mem _ (hchord i))

def chordTangents {δ r d : ℕ} (φ : Fin (r + 1) → Site δ → Site d) (z : Parameters δ r) :
    Submodule ℝ (Site d) :=
  Submodule.span ℝ (Set.range (fun i : Fin r =>
      φ i.castSucc (z.1 i.castSucc) - φ (Fin.last r) (z.1 (Fin.last r))) ∪
    ⋃ i : Fin (r + 1), Set.range (fderiv ℝ (φ i) (z.1 i)))

theorem chordTangents_eq_at_base {δ r d : ℕ} (φ : Fin (r + 1) → Site δ → Site d)
    (z : Parameters δ r) (b : Fin (r + 1)) :
    chordTangents φ z = Submodule.span ℝ (Set.range (fun i : Fin (r + 1) =>
      φ i (z.1 i) - φ b (z.1 b)) ∪ ⋃ i : Fin (r + 1), Set.range (fderiv ℝ (φ i) (z.1 i))) := by
  let p (i : Fin (r + 1)) := φ i (z.1 i)
  let W := Submodule.span ℝ (Set.range (fun i : Fin (r + 1) => p i - p b) ∪
    ⋃ i : Fin (r + 1), Set.range (fderiv ℝ (φ i) (z.1 i)))
  have hb (i : Fin (r + 1)) : p i - p b ∈ W := Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hl (i : Fin (r + 1)) : p i - p (Fin.last r) ∈ chordTangents φ z := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · exact Submodule.subset_span (Or.inl ⟨k, rfl⟩)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y (⟨i, rfl⟩ | ht)
    · change p i.castSucc - p (Fin.last r) ∈ W
      simpa using W.sub_mem (hb i.castSucc) (hb (Fin.last r))
    · exact Submodule.subset_span (Or.inr ht)
  · apply Submodule.span_le.mpr
    rintro y (⟨i, rfl⟩ | ht)
    · simpa [p] using (chordTangents φ z).sub_mem (hl i) (hl b)
    · exact Submodule.subset_span (Or.inr ht)

theorem secant_fderiv_range {δ r d : ℕ} (φ : Fin (r + 1) → Site δ → Site d)
    (z : Parameters δ r) (hφ : ∀ i, ContDiffAt ℝ 1 (φ i) (z.1 i))
    (hfirst : ∀ i : Fin r, z.2 i ≠ 0) (hlast : 1 - ∑ i : Fin r, z.2 i ≠ 0) :
    (fderiv ℝ (secantMap φ) z).range = chordTangents φ z := by
  apply le_antisymm
  · apply (secant_fderiv_range_le_iff φ z hφ hfirst hlast _).2
    exact ⟨fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩),
      fun i u => Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨i, u, rfl⟩))⟩
  · obtain ⟨hc, ht⟩ := (secant_fderiv_range_le_iff φ z hφ hfirst hlast _).1 le_rfl
    apply Submodule.span_le.mpr
    rintro y (⟨i, rfl⟩ | hy)
    · exact hc i
    · obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp hy
      exact ht i u

open MeasureTheory Measure in

theorem deficient_image_null {δ r d : ℕ} (hδ : 0 < δ) (hd : d = (r + 1) * (δ + 1))
    (φ : Fin (r + 1) → Site δ → Site d) (U : Set (Parameters δ r))
    (hφ : ∀ z ∈ U, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1 i))
    (hfirst : ∀ z ∈ U, ∀ i : Fin r, z.2 i ≠ 0)
    (hlast : ∀ z ∈ U, 1 - ∑ i : Fin r, z.2 i ≠ 0) :
    μH[(↑(d - 1) : ℝ)] (secantMap φ '' {z ∈ U | Module.finrank ℝ (chordTangents φ z) < d - 1}) = 0 := by
  apply measure_mono_null _ (rankDrop_image_null hδ hd φ U hφ)
  apply Set.image_mono
  rintro z ⟨hz, hdim⟩
  refine ⟨hz, ?_⟩
  rw [secant_fderiv_range φ z (hφ z hz) (hfirst z hz) (hlast z hz), finrank_parameters]
  have hres : d - 1 = (r + 1) * δ + r := by rw [hd, Nat.mul_add, Nat.mul_one]; omega
  simpa only [hres] using hdim

open MeasureTheory Measure in
theorem deficient_atlas_image_null {δ r d : ℕ} (hδ : 0 < δ)
    (hd : d = (r + 1) * (δ + 1)) {ι : Type*} [Countable ι]
    (φ : ι → Fin (r + 1) → Site δ → Site d) (U : ι → Set (Parameters δ r))
    (hφ : ∀ c, ∀ z ∈ U c, ∀ i, ContDiffAt ℝ 1 (φ c i) (z.1 i))
    (hfirst : ∀ c, ∀ z ∈ U c, ∀ i : Fin r, z.2 i ≠ 0)
    (hlast : ∀ c, ∀ z ∈ U c, 1 - ∑ i : Fin r, z.2 i ≠ 0) :
    μH[(↑(d - 1) : ℝ)] (⋃ c, secantMap (φ c) ''
      {z ∈ U c | Module.finrank ℝ (chordTangents (φ c) z) < d - 1}) = 0 :=
  measure_iUnion_null_iff.mpr fun c =>
    deficient_image_null hδ hd (φ c) (U c) (hφ c) (hfirst c) (hlast c)

end Crossings.Secant
