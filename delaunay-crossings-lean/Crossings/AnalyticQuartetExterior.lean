-- At the initial sphere, the front quartic and the two rear quadratics dominate the matched Taylor errors.
import Crossings.AnalyticBandJets
import Crossings.HelixGlobalFactors

noncomputable section
namespace Crossings.AnalyticQuartetExterior
open Set Metric CircleGeometry HelicalAngularCharts HelicalContact HelixGlobal AnalyticBandJets
open scoped ContDiff

theorem radius_of_bound {C : ℝ} (hC : 0<C) :
    ∃ r : ℝ, 0<r ∧ ∀ γ : Fin 3 → ℝ → Space,
      (∀ i u, |u|≤1 → |power 0 (γ i u) - power 0 (helix i u)| ≤ C*|u|^5) →
      ∀ i u, u≠0 → |u|≤r → 0<power 0 (γ i u) := by
  obtain ⟨a,ha,frontBounds⟩ := front_bounds
  let r := min (min 1 (a/2)) ((1/48)/C)
  have rp : 0<r := lt_min (lt_min zero_lt_one (half_pos ha)) (div_pos (by norm_num) hC)
  refine ⟨r,rp,?_⟩
  intro γ close i u un hu
  have small : |u|≤1 := hu.trans ((min_le_left ..).trans (min_le_left ..))
  have fa : |u|<a := (hu.trans ((min_le_left ..).trans (min_le_right ..))).trans_lt (half_lt_self ha)
  have coeff : |u| * C ≤ 1/48 := (le_div_iff₀ hC).mp (hu.trans (min_le_right ..))
  have error : |power 0 (γ i u)-power 0 (helix i u)| ≤ |u|^4 / 48 := by
    apply (close i u small).trans
    nlinarith [mul_le_mul_of_nonneg_right coeff (show 0≤|u|^4 by positivity)]
  have rearLower (p : Bool) : u^4/24 ≤ power 0 (helix (rearIndex p) u) := by
    rw [helix_power_rear,sub_zero]
    have q := (rear_bounds (rear_height_sq p) small).1
    have cmp := pow_le_pow_of_le_one (abs_nonneg u) small (by decide : 2≤4)
    rw [←abs_pow,abs_of_nonneg (by positivity : 0≤u^4),sq_abs] at cmp
    linarith [sq_nonneg u]
  have model : u^4/24 ≤ power 0 (helix i u) := by
    fin_cases i
    · change u^4/24 ≤ power 0 (helix 0 u)
      rw [helix_power_front,sub_zero]
      exact (frontBounds u fa).1
    · exact rearLower true
    · exact rearLower false
  have pu : 0<u^4 := by positivity
  rw [←abs_pow,abs_of_pos pu] at error
  linarith [(abs_le.mp error).1]

theorem punctured_arcs {γ : Fin 3 → ℝ → Space} {M : ℕ} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (jets : Matches M γ) (hM : 4≤M) :
    ∃ r : ℝ, 0<r ∧ ∀ i u, u≠0 → |u|≤r → 0<power 0 (γ i u) := by
  obtain ⟨C,hC,close⟩ := uniform_taylor smooth jets
  obtain ⟨r,rp,applyBound⟩ := radius_of_bound hC
  refine ⟨r,rp,applyBound γ ?_⟩
  intro i u small
  have h := close i 0 (Nat.zero_le _) 0 u (by norm_num) small
  calc
    _ ≤ C * |u|^(M+1) := by simpa [errorJet] using h
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg _) small (by omega)) hC.le

theorem power_displacement (t : ℝ) (x y : Space) :
    |power t x - power t y| ≤
      (‖x-HelicalContact.center t‖+‖y-HelicalContact.center t‖)*dist x y := by
  let c := HelicalContact.center t
  have h : |‖x-c‖-‖y-c‖| ≤ dist x y := by
    simpa [dist_eq_norm] using abs_norm_sub_norm_le (x-c) (y-c)
  change |(‖x-c‖^2-4)-(‖y-c‖^2-4)| ≤ _
  rw [show (‖x-c‖^2-4)-(‖y-c‖^2-4) = (‖x-c‖+‖y-c‖)*(‖x-c‖-‖y-c‖) by ring,
    abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem exterior_of_approximation {A : Type*} {γ : Fin 3 → ℝ → Space}
    {approx reference : A → Space} {U : Set A} {r m : ℝ}
    (localPos : ∀ i u, u≠0 → |u|≤r → 0<power 0 (γ i u))
    (charts : ∀ a∈U, ∃ i u, |u|≤r ∧ approx a=γ i u)
    (margin : ∀ a∉U, m ≤ power 0 (reference a))
    (close : ∀ a∉U, |power 0 (approx a)-power 0 (reference a)|<m) :
    ∀ x∈range approx, (∀ i, x≠γ i 0) → 0<power 0 x := by
  rintro _ ⟨a,rfl⟩ ne
  by_cases h : a∈U
  · obtain ⟨i,u,hu,id⟩ := charts a h
    rw [id]
    exact localPos i u (fun hz => ne i (hz ▸ id)) hu
  · linarith [(abs_lt.mp (close a h)).1,margin a h]

end Crossings.AnalyticQuartetExterior
