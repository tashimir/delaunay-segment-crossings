-- Used in linear growth across families of parallel slices.
import Crossings.ProductManifold
import Crossings.AxialSpheroidTheorem

noncomputable section

namespace Crossings.ProductSpheroidGeometry

open Crossings.Secant Crossings.RegularManifold Crossings.AxialSpheroid
open Crossings.ProductFactorAtlas Set Metric
open scoped ContDiff Topology

abbrev T (a : ℕ) := stretch (a+1) 2 1 (by norm_num) zero_lt_one
abbrev V (a : ℕ) := T a '' unit (a+1)

theorem compact (a : ℕ) : IsCompact (V a) :=
  (isCompact_sphere _ _).image (T a).continuous

theorem connected (a : ℕ) : IsConnected (V a) := by
  apply IsConnected.image _ _ (T a).continuous.continuousOn
  apply isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank ?_)
  · norm_num
  · simp [Site]

theorem full_span (a : ℕ) : affineSpan ℝ (V a)=⊤ := by
  apply AffineMap.span_eq_top_of_surjective (f:=(T a).toLinearEquiv.toAffineEquiv.toAffineMap) (T a).surjective
  apply affineSpan_eq_top_of_nonempty_interior
  rw [unit,convexHull_sphere_eq_closedBall _ (by norm_num : (0:ℝ)≤1)]
  exact ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩

private def target (a : ℕ) : Base a ≃ₜ V a :=
  (Homeomorph.setCongr Crossings.SliceSphereGeometry.surface_eq).trans
    ((T a).toHomeomorph.image (unit (a+1)))

def chart (a : ℕ) (j : Fin (a+2)×Bool) : OpenPartialHomeomorph (Site (a+1)) (V a) :=
  (baseChart j).trans (target a).toOpenPartialHomeomorph

private theorem deriv {a} {j:Fin (a+2)×Bool} {u:Site (a+1)} (hu : u∈(chart a j).source) :
    ContDiffAt ℝ ω (fun w => (chart a j w : Site (a+2))) u ∧
    Function.Injective (fderiv ℝ (fun w => (chart a j w : Site (a+2))) u) := by
  let f := fun w => (baseChart j w : Site (a+2))
  have hf : ContDiffAt ℝ ω f u := base_analytic j hu.1
  have inj : Function.Injective (fderiv ℝ f u) :=
    (Crossings.EllipsoidAtlas.atlas (fun _ : Fin (a+2) => (1:ℝ)) (fun _ => zero_lt_one)).immersion j u hu.1
  change ContDiffAt ℝ ω (T a ∘ f) u ∧ Function.Injective (fderiv ℝ (T a ∘ f) u)
  refine ⟨(T a).contDiff.contDiffAt.comp u hf,?_⟩
  rw [((T a).hasFDerivAt.comp u (hf.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact (T a).injective.comp inj

theorem chart_analytic {a : ℕ} {j : Fin (a+2)×Bool}
    {u : Site (a+1)} (hu : u∈(chart a j).source) :
    ContDiffAt ℝ ω (fun w => (chart a j w : Site (a+2))) u := (deriv hu).1

def atlas (a : ℕ) : EmbeddedAtlas (Site (a+1)) (V a) (Fin (a+2)×Bool) where
  chart := chart a
  cover p := by
    obtain ⟨j,hj⟩ := (Crossings.EllipsoidAtlas.atlas (fun _ : Fin (a+2) => (1:ℝ))
      (fun _ => zero_lt_one)).cover ((target a).symm p)
    exact ⟨j,Set.mem_univ _,hj⟩
  smooth _ _ h := ((deriv h).1.of_le (by simp)).contDiffWithinAt
  immersion _ _ h := (deriv h).2

theorem analytic (a : ℕ) :
    Crossings.AnalyticHyperplaneManifold.AnalyticCharts (Site (a+1)) (V a) := by
  intro p
  obtain ⟨j,hj⟩ := (atlas a).cover p
  exact ⟨chart a j,hj,(deriv ((chart a j).map_target hj)).1⟩

theorem margin {a : ℕ} {u v : Site (a+2)}
    (hs : segment ℝ u v ⊆ interior (convexHull ℝ (V a))) :
    ∃ κ ∈ Ioo (0:ℝ) 1, ∀ p∈segment ℝ u v,
      Crossings.AxialSpheroidTheorem.quadratic 2 1 p≤κ^2 := by
  have interior_eq : interior (convexHull ℝ (V a)) = T a '' ball 0 1 := by
    have hull := (T a).toLinearMap.image_convexHull (unit (a+1))
    change T a '' convexHull ℝ (unit (a+1)) = convexHull ℝ (V a) at hull
    rw [←hull,unit,convexHull_sphere_eq_closedBall _ (by norm_num : (0:ℝ)≤1)]
    change interior ((T a).toHomeomorph '' closedBall 0 1) = _
    rw [← (T a).toHomeomorph.image_interior,interior_closedBall _ (by norm_num : (1:ℝ)≠0)]
    rfl
  rw [interior_eq] at hs
  obtain ⟨u',hu,rfl⟩ := hs (left_mem_segment ℝ u v)
  obtain ⟨v',hv,rfl⟩ := hs (right_mem_segment ℝ (T a u') v)
  let r := max ‖u'‖ ‖v'‖
  let κ := (1+r)/2
  have lt1 : r<1 := max_lt (by simpa using hu) (by simpa using hv)
  have nonneg : 0≤r := (norm_nonneg _).trans (le_max_left ..)
  have hr : r≤κ := by dsimp [κ]; linarith
  have hκ : 0<κ := by dsimp [κ]; linarith
  refine ⟨κ,⟨hκ,by dsimp [κ]; linarith⟩,?_⟩
  intro p hp
  apply (Crossings.AxialSpheroidTheorem.physical_solid (k:=a+1) (by norm_num : (0:ℝ)<2)
    (by norm_num : (0:ℝ)<1) hκ.le ▸ ?_ : p∈{z | Crossings.AxialSpheroidTheorem.quadratic 2 1 z ≤ κ^2})
  have cv := (convex_closedBall (0 : Site (a+2)) κ).linear_image (T a).toLinearMap
  exact cv.segment_subset ⟨u',by simpa using (le_max_left ‖u'‖ ‖v'‖).trans hr,rfl⟩
    ⟨v',by simpa using (le_max_right ‖u'‖ ‖v'‖).trans hr,rfl⟩ hp

end Crossings.ProductSpheroidGeometry
