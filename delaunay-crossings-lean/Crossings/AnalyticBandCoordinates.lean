-- Uniform control of the four unscaled vector entries and transfer of the scalar error to the normalized powers used by horizontal interpolation.
import Crossings.AnalyticBandScales
import Crossings.PerturbedTilt
import Crossings.AnalyticQuartetGeometry

noncomputable section
namespace Crossings.AnalyticQuartetData
open Set Filter Metric CircleGeometry HelicalAngularCharts HelicalContact HelixGlobal
  PerturbedTilt AnalyticBandJets AnalyticQuartetGeometry
open scoped Topology ContDiff

theorem point_velocity {γ : Fin 3 → ℝ → Space} {M : ℕ} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (jets : Matches M γ) (hM : 1 ≤ M) {δ : ℝ} (hd : 0<δ) :
    ∃ r : ℝ, 0<r ∧ ∀ u : ℝ, |u|<r →
       (∀ i : Fin 3, dist (helix i 0) (γ i u)<δ) ∧ dist vel (deriv (γ 0) u)<δ := by
  have v0 (i : Fin 3) : γ i 0 = helix i 0 := by
    ext j
    simpa using jets i 0 (Nat.zero_le _) j
  have d0 : deriv (γ 0) 0 = vel := by
    rw [← helix_velocity]
    ext j
    have f := ((EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt.comp_hasDerivAt 0
      (((smooth 0).differentiable (by simp) 0).hasDerivAt)).deriv
    have g := ((EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt.comp_hasDerivAt 0
      (((helix_smooth 0).differentiable (by simp) 0).hasDerivAt)).deriv
    change deriv (fun u => γ 0 u j) 0 = deriv (γ 0) 0 j at f
    change deriv (fun u => helix 0 u j) 0 = deriv (helix 0) 0 j at g
    rw [← f,← g]
    simpa using jets 0 1 hM j
  have pts (i : Fin 3) : ∀ᶠ u in 𝓝 (0:ℝ), dist (helix i 0) (γ i u)<δ := by
    have ct := ((continuous_const (y:=helix i 0)).dist (smooth i).continuous).continuousAt (x:=0)
    exact ct.eventually_lt continuousAt_const (by simpa [v0] using hd)
  have vd : Continuous (deriv (γ 0)) := by
    exact (contDiff_infty_iff_deriv.mp (smooth 0)).2.continuous
  have velEv : ∀ᶠ u in 𝓝 (0:ℝ), dist vel (deriv (γ 0) u)<δ :=
    (continuous_const.dist vd).continuousAt.eventually_lt continuousAt_const (by simpa [d0] using hd)
  have ev := ((Filter.eventually_all.mpr pts).and velEv)
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨r,hr,fun u hu => inside (by simpa [Metric.mem_ball,Real.dist_eq] using hu)⟩

theorem scaled_error {γ : Fin 3 → ℝ → Space} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    {i : Fin 3} {j : ℕ} {τ u h a : ℝ} (hp : 0<h)
    (err : |errorJet γ i j τ u| ≤ a*h^2) :
    |iteratedDeriv j (fun v => power τ (γ i v)) u/h^2 -
      iteratedDeriv j (fun v => power τ (helix i v)) u/h^2| ≤ a := by
  rw [←sub_div,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
  rw [errorJet_eq smooth] at err
  exact err

private theorem near_of_sub {x y z δ : ℝ} (a : |x-y|≤δ/2) (b : |y-z|<δ/2) :
    dist z x<δ := by
  rw [dist_comm,Real.dist_eq]
  have triangle := abs_sub_le x y z
  linarith

theorem data_close {γ : Fin 3 → ℝ → Space} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    {δ w t e k F U : ℝ} (hd : 0<δ) (hw : 0<w)
    (points : dist (helix 1 0) (γ 1 t) < δ ∧
      dist (helix 2 0) (γ 2 (t+e*w^3)) < δ ∧
      dist (helix 0 0) (γ 0 (t+F*w^2)) < δ ∧ dist vel (deriv (γ 0) (t+U*w^2)) < δ)
    (err : ∀ (i : Fin 3) (j : ℕ), j≤1 → ∀ v∈({t,t+e*w^3,t+F*w^2,t+U*w^2}:Set ℝ),
      |errorJet γ i j (t+k*w^3) v| ≤ (δ/2)*(w^3)^2)
    (heights :
      |rear (rearHeight true) (-k*w^3)/(w^3)^2 - 2*k^2| < δ/2 ∧
      |rear (rearHeight false) ((e-k)*w^3)/(w^3)^2 - 2*(e-k)^2| < δ/2 ∧
      |front ((F-k*w)*w^2)/(w^3)^2| < δ/2 ∧
      |2*((U-k*w)*w^2-Real.sin ((U-k*w)*w^2))/(w^3)^2-U^3/3| < δ/2) :
    dist (ideal e k U) (data (γ 0) (fun b => γ (rearIndex b)) t e
      (t+F*w^2) w k (t+U*w^2)) < δ := by
  let τ := t+k*w^3
  have pe (i : Fin 3) (v : ℝ) (hv : v ∈ ({t,t+e*w^3,t+F*w^2,t+U*w^2}:Set ℝ)) :
      |power τ (γ i v)/(w^3)^2-power τ (helix i v)/(w^3)^2| ≤ δ/2 := by
    simpa [τ] using scaled_error smooth (pow_pos hw 3) (err i 0 (by decide) v hv)
  have hp := pe 1 t (by simp)
  have hm := pe 2 (t+e*w^3) (by simp)
  have hf := pe 0 (t+F*w^2) (by simp)
  have du := scaled_error smooth (pow_pos hw 3) (err 0 1 (by decide) (t+U*w^2) (by simp))
  rw [iteratedDeriv_one,iteratedDeriv_one] at du
  have derivFront (x : ℝ) : deriv (fun z => power τ (helix 0 z)) x =
      2*((x-τ)-Real.sin (x-τ)) := by
    simp_rw [helix_power_front]
    simpa [Function.comp_def] using ((front_deriv (x-τ)).comp x ((hasDerivAt_id x).sub_const τ)).deriv
  rw [show (1:Fin 3) = rearIndex true from rfl,helix_power_rear] at hp
  rw [show (2:Fin 3) = rearIndex false from rfl,helix_power_rear] at hm
  rw [helix_power_front] at hf
  change |deriv (fun z => power τ (γ 0 z)) _ / _ - deriv (fun z => power τ (helix 0 z)) _ / _| ≤ _ at du
  rw [derivFront] at du
  rw [show t-τ = -k*w^3 by dsimp [τ]; ring] at hp
  rw [show t+e*w^3-τ = (e-k)*w^3 by dsimp [τ]; ring] at hm
  rw [show t+F*w^2-τ = (F-k*w)*w^2 by dsimp [τ]; ring] at hf
  rw [show t+U*w^2-τ = (U-k*w)*w^2 by dsimp [τ]; ring] at du
  rw [Prod.dist_eq,max_lt_iff]
  constructor
  · apply (dist_pi_lt_iff hd).mpr
    intro j
    fin_cases j
    · exact points.1
    · exact points.2.1
    · exact points.2.2.1
    · exact points.2.2.2
  · apply (dist_pi_lt_iff hd).mpr
    intro j
    fin_cases j
    · exact near_of_sub hp heights.1
    · exact near_of_sub hm heights.2.1
    · exact near_of_sub (z:=0) hf (by simpa using heights.2.2.1)
    · exact near_of_sub du heights.2.2.2

end Crossings.AnalyticQuartetData
