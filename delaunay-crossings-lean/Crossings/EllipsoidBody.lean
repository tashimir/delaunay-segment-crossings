-- Coordinate dilation identifies a solid ellipsoid and its boundary with the unit ball and sphere.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace Crossings.EllipsoidBody

open Set Metric

variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (k+1))

private def stretch (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) : E ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (fun i => a i * x i)
      invFun := fun x => WithLp.toLp 2 (fun i => x i / a i)
      left_inv := by intro x; ext i; exact mul_div_cancel_left₀ (x i) (ha i).ne'
      right_inv := by intro x; ext i; change a i * (x i / a i) = x i; field_simp [(ha i).ne']
      map_add' := by intro x y; ext i; exact mul_add _ _ _
      map_smul' := by intro c x; ext i; change a i * (c * x i) = c * (a i * x i); ring }

private theorem norm_unitCoordinates (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) (p : E) :
    ‖(stretch a ha).symm p‖^2 = ∑ i, (p i / a i)^2 :=
  EuclideanSpace.real_norm_sq_eq _

private theorem boundary_image (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) :
    (stretch a ha).toHomeomorph '' sphere 0 1 = {p : E | ∑ i, (p i/a i)^2 = 1} := by
  ext p
  rw [(stretch a ha).toHomeomorph.image_eq_preimage_symm]
  change dist ((stretch a ha).symm p) 0 = 1 ↔ ∑ i, (p i / a i)^2 = 1
  rw [dist_zero_right, ← norm_unitCoordinates a ha p]
  constructor <;> intro h <;> nlinarith [norm_nonneg ((stretch a ha).symm p)]

private theorem solid_image (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) :
    (stretch a ha).toHomeomorph '' closedBall 0 1 = {p : E | ∑ i, (p i/a i)^2 ≤ 1} := by
  ext p
  rw [(stretch a ha).toHomeomorph.image_eq_preimage_symm]
  change dist ((stretch a ha).symm p) 0 ≤ 1 ↔ ∑ i, (p i / a i)^2 ≤ 1
  rw [dist_zero_right, ← norm_unitCoordinates a ha p]
  constructor <;> intro h <;> nlinarith [norm_nonneg ((stretch a ha).symm p)]

theorem compact_boundary (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) :
    IsCompact {p : E | ∑ i, (p i / a i)^2 = 1} := by
  rw [← boundary_image a ha]
  exact (isCompact_sphere _ _).image (stretch a ha).continuous

theorem nonempty_boundary (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) :
    ({p : E | ∑ i, (p i / a i)^2 = 1} : Set E).Nonempty := by
  rw [← boundary_image a ha]
  have hs : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  exact hs.image _

theorem hull_boundary (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) :
    convexHull ℝ {p : E | ∑ i, (p i / a i)^2 = 1} = {p : E | ∑ i, (p i/a i)^2 ≤ 1} := by
  rw [← boundary_image a ha, ← solid_image a ha]
  change convexHull ℝ ((stretch a ha).toLinearMap '' _) = (stretch a ha).toLinearMap '' _
  rw [← LinearMap.image_convexHull, convexHull_sphere_eq_closedBall _ (by norm_num : (0:ℝ) ≤ 1)]

theorem interior_solid (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) :
    interior {p : E | ∑ i, (p i / a i)^2 ≤ 1} = {p : E | ∑ i, (p i/a i)^2 < 1} := by
  rw [← solid_image a ha, ← (stretch a ha).toHomeomorph.image_interior, interior_closedBall _ one_ne_zero]
  ext p
  rw [(stretch a ha).toHomeomorph.image_eq_preimage_symm]
  change dist ((stretch a ha).symm p) 0 < 1 ↔ ∑ i, (p i/a i)^2 < 1
  rw [dist_zero_right, ← norm_unitCoordinates a ha p]
  constructor <;> intro h <;> nlinarith [norm_nonneg ((stretch a ha).symm p)]

theorem frontier_solid (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) :
    frontier {p : E | ∑ i, (p i/a i)^2 ≤ 1} = {p : E | ∑ i, (p i/a i)^2 = 1} := by
  rw [← solid_image a ha, ← boundary_image a ha, ← (stretch a ha).toHomeomorph.image_frontier,
    frontier_closedBall _ one_ne_zero]

end Crossings.EllipsoidBody
