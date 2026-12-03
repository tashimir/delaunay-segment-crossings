-- The Delaunay walk on the ellipse times the full-span spherical factor.
import Crossings.ProductWalkLaw
import Crossings.ProductManifold
import Crossings.ProductAxialGeometry

noncomputable section

namespace Crossings.ProductCounterexample

open Set Metric MeasureTheory Crossings.Secant Crossings.SliceWindowTheorem Crossings.ProductWalkLaw
open Crossings.ProductAxialGeometry Crossings.SliceWalkUpper Crossings.SliceWalkLower

theorem product_law (a b : ℕ) : Law ((a+1)+1) (surface a b) := by
  let _ : ConnectedSpace (ProductManifold.Surface a b (pack a b)) :=
    isConnected_iff_connectedSpace.mp (ProductManifold.connected a b (pack a b))
  apply of_geometry (ProductManifold.atlas a b (pack a b)) (ProductManifold.analytic a b (pack a b))
    (ProductManifold.compact a b (pack a b)) (ProductManifold.full_span a b (pack a b))
    (fun _ => range_surface) submersion fills axialHeight height_smooth.contDiffOn
    (m:=3/2) (M:=3/2) (by norm_num) (fun x _ => ⟨(height_second x).ge,(height_second x).le⟩)
  exact fun _ => height

theorem ae_linear {d k : ℕ} {V : Set (Site (d+1))} (law : Law k V) :
    ∀ᵐ z : Site (d+1) × Site (d+1) ∂volume, z.1∈interior (convexHull ℝ V) →
      z.2∈interior (convexHull ℝ V) →
      ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (fun p => ‖p‖^2) (d+1)) (n:ℕ),
      N≤n → CoversHull rule n → c*n ≤ cost k rule n z.1 z.2 ∧ cost k rule n z.1 z.2 ≤ C*n := by
  filter_upwards [ae_distinct_axes d] with z haxis a b
  exact different_axis law _ _ ((convex_convexHull ℝ V).interior.segment_subset a b) haxis.symm

end Crossings.ProductCounterexample
