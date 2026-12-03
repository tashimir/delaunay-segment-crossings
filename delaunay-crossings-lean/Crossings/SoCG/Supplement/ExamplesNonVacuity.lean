-- Sampling laws and moving contacts in the two model embeddings.
import Crossings.SoCG.EXP
import Crossings.SoCG.InterfaceApplication
import Crossings.SoCG.AuxClaims
import Crossings.SoCG.CoherentSelection
import Crossings.SurfaceCounts

noncomputable section
open Set Metric
open scoped ContDiff
open Crossings Crossings.Secant Crossings.MovingProfileGeometry Crossings.MovingProfilePower

namespace Crossings.SoCG.ExamplesNonVacuity

theorem radius_smooth {δ : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (k : ℝ) (k1 : k ≤ 1) (P : Site δ →L[ℝ] Z) {w : Site δ} (hw : ‖w‖ = 1) {t : ℝ}
    (ht : |t| ≤ √5/16) :
    ContDiffAt ℝ ∞ (fun t : ℝ => dist (site P (√(level k (‖t • w‖^2))) (t • w))
      (center (Z:=Z) (slope k (‖t • w‖^2)) (t • w))) t := by
  obtain ⟨h1, -, h3⟩ := Crossings.SoCG.experiments_contacts_smooth k k1 P hw ht
  apply ContDiffAt.dist ℝ h1 h3
  intro h
  have e := congrArg (MovingProfileCoordinates.first (Site δ) Z) h
  change √(level k (‖t • w‖^2)) = 0 at e
  have e2 : ‖t • w‖^2 = t^2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hw, one_pow, mul_one]
  have vs : ‖t • w‖^2 ≤ 5/256 := by
    rw [e2]
    have h5 : (√5/16)^2 = 5/256 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← h5]
    exact sq_le_sq' (by linarith [(abs_le.mp ht).1]) (abs_le.mp ht).2
  have pos := MovingProfileContacts.pole_pos (v := t • w) k1 vs
  rw [Real.sqrt_eq_zero'] at e
  linarith

open Crossings.SoCG.InterfaceExample in
theorem origin_interior (m : ℕ) : (0 : Ambient m) ∈ interior (convexHull ℝ (imageG m)) := by
  obtain ⟨U, -, hU, sub, -⟩ := Crossings.SoCG.InterfaceApplication.example_window m
  have h0 := sub hU
  have himg := RigidRegular.interior_hull_image
    (Crossings.SoCG.InterfaceGraphAtlas.coordinates m).toAffineIsometryEquiv (imageG m)
  have h0' : (0 : Site (2*((m+1)+1))) ∈
      (Crossings.SoCG.InterfaceGraphAtlas.coordinates m).toAffineIsometryEquiv ''
        interior (convexHull ℝ (imageG m)) := by
    rw [himg]; exact h0
  obtain ⟨x, hx, hx0⟩ := h0'
  have : x = 0 := by
    apply (Crossings.SoCG.InterfaceGraphAtlas.coordinates m).injective
    rw [map_zero]
    exact hx0
  rw [← this]
  exact hx

open MeasureTheory in
theorem F_law (δ : ℕ) :
    IsProbabilityMeasure (SurfaceCounts.surfaceLaw (Crossings.SoCG.AUX.Fsurface δ) δ) ∧
    SamplingLaw.OnSupport (Crossings.SoCG.AUX.Fsurface δ) δ
      (SurfaceCounts.surfaceLaw (Crossings.SoCG.AUX.Fsurface δ) δ) 1 1 := by
  have hV : IsCompact (Crossings.SoCG.AUX.Fsurface δ) := MovingProfileAtlas.compact 0 le_rfl _
  have : Nonempty (Crossings.SoCG.AUX.Fsurface δ) :=
    ⟨⟨site (ContinuousLinearMap.id ℝ (Site δ)) 1 0, 1, 0, by simp [level], rfl⟩⟩
  have prob : IsProbabilityMeasure (ChartMass.normalizedIntrinsic (Crossings.SoCG.AUX.Fsurface δ) δ) := by
    have := SurfaceCounts.probability (D := Site δ) (Crossings.SoCG.AUX.Fatlas δ) hV
    rwa [finrank_euclideanSpace_fin] at this
  have hden : ChartMass.BoundedDensity δ
      (ChartMass.normalizedIntrinsic (Crossings.SoCG.AUX.Fsurface δ) δ) 1 1 := by
    intro S _
    simp [ChartMass.normalizedIntrinsic_real]
  refine ⟨?_, SamplingLaw.intrinsic_law_on_support hV.isClosed.measurableSet _ hden⟩
  show IsProbabilityMeasure
    ((ChartMass.normalizedIntrinsic (Crossings.SoCG.AUX.Fsurface δ) δ).map Subtype.val)
  infer_instance

open MeasureTheory in
theorem F_nonvacuous (δ : ℕ) (dim : 0 < δ) :
    ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ a b : Crossings.SoCG.AUX.FSpace δ,
      segment ℝ a b ⊆ closedBall 0 r →
      RegularTheorem.expected
        (Crossings.SoCG.CoherentSelection.rule (Crossings.SoCG.AUX.Fsurface δ)
          (d := Module.finrank ℝ (Crossings.SoCG.AUX.FSpace δ)) rfl)
        (SurfaceCounts.surfaceLaw (Crossings.SoCG.AUX.Fsurface δ) δ) n a b ≤
          C * (1 + dist a b * (n:ℝ)^(1/(δ:ℝ))) := by
  obtain ⟨-, r, hr, -, H⟩ := Crossings.SoCG.example_F_regular_bound δ dim
  obtain ⟨C, hC, N, HN⟩ := H 1 1 one_pos one_pos
  obtain ⟨prob, hμ⟩ := F_law δ
  exact ⟨r, hr, C, hC, N, fun n hn a b hs => HN _ _ hμ n hn a b hs⟩

end Crossings.SoCG.ExamplesNonVacuity
