-- The first exceptional set in the interval-of-centres argument.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TakensFormal.ForMathlib.SardMoreira.MainTheorem

open MeasureTheory Measure
open scoped NNReal unitInterval BigOperators

noncomputable section

namespace Crossings.Secant

abbrev Site (δ : ℕ) := EuclideanSpace ℝ (Fin δ)
abbrev Parameters (δ r : ℕ) := (Fin (r + 1) → Site δ) × (Fin r → ℝ)

def secantMap {δ r d : ℕ} (φ : Fin (r + 1) → Site δ → Site d)
    (z : Parameters δ r) : Site d :=
  (∑ i : Fin r, z.2 i • φ i.castSucc (z.1 i.castSucc)) +
    (1 - ∑ i : Fin r, z.2 i) • φ (Fin.last r) (z.1 (Fin.last r))

theorem secantMap_of_sum_one {δ r d : ℕ} (φ : Fin (r + 1) → Site δ → Site d)
    (x : Fin (r + 1) → Site δ) (a : Fin (r + 1) → ℝ) (ha : ∑ i, a i = 1) :
    secantMap φ (x, fun i => a i.castSucc) = ∑ i, a i • φ i (x i) := by
  rw [Fin.sum_univ_castSucc] at ha
  have hlast : 1 - ∑ i : Fin r, a i.castSucc = a (Fin.last r) := by linarith
  rw [Fin.sum_univ_castSucc]
  simp [secantMap, hlast]

theorem finrank_parameters (δ r : ℕ) :
    Module.finrank ℝ (Parameters δ r) = (r + 1) * δ + r := by
  simp [Parameters, Site, Module.finrank_pi_fintype]

theorem contDiffAt_secantMap {δ r d : ℕ} {φ : Fin (r + 1) → Site δ → Site d}
    {z : Parameters δ r} (hφ : ∀ i, ContDiffAt ℝ 1 (φ i) (z.1 i)) :
    ContDiffAt ℝ 1 (secantMap φ) z := by
  have hsite (i : Fin (r + 1)) :
      ContDiffAt ℝ 1 (fun y : Parameters δ r => φ i (y.1 i)) z :=
    (hφ i).comp z (by fun_prop)
  unfold secantMap
  apply ContDiffAt.add
  · apply ContDiffAt.sum
    intro i _
    exact (by fun_prop : ContDiffAt ℝ 1 (fun y : Parameters δ r => y.2 i) z).smul
      (hsite i.castSucc)
  · have hw : ContDiffAt ℝ 1 (fun y : Parameters δ r => 1 - ∑ i, y.2 i) z := by fun_prop
    exact hw.smul (hsite (Fin.last r))

def rankDrop {δ r d : ℕ} (φ : Fin (r + 1) → Site δ → Site d)
    (U : Set (Parameters δ r)) : Set (Parameters δ r) :=
  {z ∈ U | Module.finrank ℝ (fderiv ℝ (secantMap φ) z).range <
    Module.finrank ℝ (Parameters δ r)}

theorem rankDrop_image_null {δ r d : ℕ} (hδ : 0 < δ) (hd : d = (r + 1) * (δ + 1))
    (φ : Fin (r + 1) → Site δ → Site d) (U : Set (Parameters δ r))
    (hφ : ∀ z ∈ U, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1 i)) :
    μH[(↑(d - 1) : ℝ)] (secantMap φ '' rankDrop φ U) = 0 := by
  let m := Module.finrank ℝ (Parameters δ r)
  have hm : m = (r + 1) * δ + r := finrank_parameters δ r
  have hmpos : 0 < m := by rw [hm]; positivity
  have hres : d - 1 = m := by rw [hd, hm, Nat.mul_add, Nat.mul_one]; omega
  have hbound : sardMoreiraBound m 1 0 (m - 1) = (m : ℝ≥0) := by
    simp [sardMoreiraBound]
  have hnull := hausdorffMeasure_sardMoreiraBound_image_null_of_finrank_le
    (k := 1) (α := 0) (p := m - 1) (f := secantMap φ) (s := rankDrop φ U)
    (by change m - 1 < m; omega) (by decide)
    (fun z hz => ContDiffPointwiseHolderAt.zero_exponent_iff.mpr
      (contDiffAt_secantMap (hφ z hz.1)))
    (fun z hz => by
      have hlt : Module.finrank ℝ (fderiv ℝ (secantMap φ) z).range < m := hz.2
      omega)
  change μH[(sardMoreiraBound m 1 0 (m - 1) : ℝ)] _ = 0 at hnull
  simpa [hres, hbound] using hnull

theorem rankDrop_atlas_image_null {δ r d : ℕ} (hδ : 0 < δ)
    (hd : d = (r + 1) * (δ + 1)) {ι : Type*} [Countable ι]
    (φ : ι → Fin (r + 1) → Site δ → Site d) (U : ι → Set (Parameters δ r))
    (hφ : ∀ c, ∀ z ∈ U c, ∀ i, ContDiffAt ℝ 1 (φ c i) (z.1 i)) :
    μH[(↑(d - 1) : ℝ)] (⋃ c, secantMap (φ c) '' rankDrop (φ c) (U c)) = 0 :=
  measure_iUnion_null_iff.mpr fun c => rankDrop_image_null hδ hd (φ c) (U c) (hφ c)

end Crossings.Secant
