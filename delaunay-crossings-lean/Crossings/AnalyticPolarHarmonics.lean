-- Finite Fourier expressions for the three coordinates of a polynomial polar loop.
import Crossings.AnalyticPolarPhysical
import Crossings.AnalyticTrigPolynomial
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace Crossings.AnalyticPolarHarmonics
open Real Set AnalyticHermite AnalyticTrigPolynomial SmoothHelixAssembly
open AnalyticPolarPhysical

theorem coordinates (A H : Poly) (j : Fin 3) :
    (fun t => curve (evalP A) (evalP H) t j) ∈ harmonics := by
  have ha := polynomial A
  have hz := polynomial H
  have hx := times_cos ha
  have hy := times_sin ha
  fin_cases j
  · exact harmonics.sub_mem hx (constant_mem 1)
  · change (fun t => (evalP A (dir t) * sin t + evalP H (dir t))/√2) ∈ harmonics
    simpa [Pi.smul_def, Pi.add_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      harmonics.smul_mem ((√2)⁻¹) (harmonics.add_mem hy hz)
  · change (fun t => (evalP A (dir t) * sin t - evalP H (dir t))/√2) ∈ harmonics
    simpa [Pi.smul_def, Pi.sub_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      harmonics.smul_mem ((√2)⁻¹) (harmonics.sub_mem hy hz)

def FiniteExpansion (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ →₀ ℝ, ∀ t, f t =
    (∑ k ∈ a.support, a k * cos ((k:ℝ) * t)) +
    (∑ k ∈ b.support, b k * sin ((k:ℝ) * t))

theorem finite_expansion {f : ℝ → ℝ} (h : f ∈ harmonics) : FiniteExpansion f := by
  rw [harmonics, Submodule.span_union, Submodule.mem_sup] at h
  obtain ⟨g,hg,v,hv,rfl⟩ := h
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  refine ⟨a,b,?_⟩
  intro t
  simp [Finsupp.sum, Finset.sum_apply, cosine, sine]

theorem coordinates_finite (A H : Poly) (j : Fin 3) :
    FiniteExpansion (fun t => curve (evalP A) (evalP H) t j) :=
  finite_expansion (coordinates A H j)

end Crossings.AnalyticPolarHarmonics
