-- Spheres tangent to a helical arc at two sites.
import Crossings.SoCG.Supplement.Base

noncomputable section

open Real Crossings Crossings.HelicalContact
open Crossings.CircleGeometry (Space)

namespace Crossings.SoCG.HelixBitangent

theorem front_sq (c : Space) (u : ℝ) :
    ‖screw u 1 0 0 - c‖ ^ 2 = (cos u - c 0) ^ 2 + (sin u - c 1) ^ 2 + (u - c 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  change (1 * cos u - 0 * sin u - c 0) ^ 2 + (1 * sin u + 0 * cos u - c 1) ^ 2 +
    (0 + u - c 2) ^ 2 = _
  ring

theorem front_sq_deriv (c : Space) (u : ℝ) :
    HasDerivAt (fun v => ‖screw v 1 0 0 - c‖ ^ 2)
      (2 * c 0 * sin u - 2 * c 1 * cos u + 2 * (u - c 2)) u := by
  have e : (fun v => ‖screw v 1 0 0 - c‖ ^ 2) =
      fun v => (cos v - c 0) ^ 2 + (sin v - c 1) ^ 2 + (v - c 2) ^ 2 := funext (front_sq c)
  rw [e]
  have h1 := ((hasDerivAt_cos u).sub_const (c 0)).pow 2
  have h2 := ((hasDerivAt_sin u).sub_const (c 1)).pow 2
  have h3 := ((hasDerivAt_id u).sub_const (c 2)).pow 2
  convert (h1.add h2).add h3 using 1
  · funext v
    simp only [Pi.add_apply, Pi.pow_apply, id]
  · simp only [id]
    norm_num
    ring

theorem bitangent_front {r : ℝ} (hr : 0 < r) (hrπ : r < π) (c : Space) :
    (‖screw r 1 0 0 - c‖ = ‖screw (-r) 1 0 0 - c‖ ∧
      HasDerivAt (fun v => ‖screw v 1 0 0 - c‖ ^ 2) 0 r ∧
      HasDerivAt (fun v => ‖screw v 1 0 0 - c‖ ^ 2) 0 (-r)) ↔
    (c 0 = -r / sin r ∧ c 1 = 0 ∧ c 2 = 0) := by
  have hs : 0 < sin r := sin_pos_of_pos_of_lt_pi hr hrπ
  have key : r * cos r < sin r := by
    rcases lt_or_ge r (π / 2) with h | h
    · have hc : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      have ht := Real.lt_tan hr h
      rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
      exact ht
    · have hc : cos r ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
      nlinarith
  have cancel : -r / sin r * sin r = -r := div_mul_cancel₀ (-r) hs.ne'
  constructor
  · rintro ⟨hn, d1, d2⟩
    have e1 := d1.unique (front_sq_deriv c r)
    have e2 := d2.unique (front_sq_deriv c (-r))
    rw [sin_neg, cos_neg] at e2
    have hsq : ‖screw r 1 0 0 - c‖ ^ 2 = ‖screw (-r) 1 0 0 - c‖ ^ 2 := by rw [hn]
    rw [front_sq, front_sq, cos_neg, sin_neg] at hsq
    have h2 : c 2 = -(c 1) * cos r := by linear_combination (e1 + e2) / 4
    have h3 : c 1 * sin r + c 2 * r = 0 := by linear_combination (-1/4 : ℝ) * hsq
    have h4 : c 1 * (sin r - r * cos r) = 0 := by linear_combination h3 - r * h2
    have h5 : c 1 = 0 := by
      rcases mul_eq_zero.mp h4 with h | h
      · exact h
      · exact absurd h (by linarith)
    refine ⟨?_, h5, by rw [h2, h5]; ring⟩
    rw [eq_div_iff hs.ne']
    linear_combination (e2 - e1) / 4
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · have hsq : ‖screw r 1 0 0 - c‖ ^ 2 = ‖screw (-r) 1 0 0 - c‖ ^ 2 := by
        rw [front_sq, front_sq, cos_neg, sin_neg, h1, h2]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
    · convert front_sq_deriv c r using 1
      rw [h0, h1, h2]
      linear_combination (-2 : ℝ) * cancel
    · convert front_sq_deriv c (-r) using 1
      rw [h0, h1, h2, sin_neg, cos_neg]
      linear_combination (2 : ℝ) * cancel

end Crossings.SoCG.HelixBitangent
