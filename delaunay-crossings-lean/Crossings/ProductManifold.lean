-- Intrinsic charts and global geometry of the ellipse times a spherical factor.
import Crossings.ProductFactorAtlas
import Crossings.AnalyticHyperplaneManifold
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section

namespace Crossings.ProductManifold

open Crossings.Secant Crossings.ProductSphericalFactor Crossings.RegularManifold Set Metric
open scoped ContDiff Topology

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

abbrev circle := sphere (0 : Site 2) 1
abbrev Surface (a b : ℕ) (pack : (Site 2 × B a b) ≃L[ℝ] Y) :=
  pack '' (circle ×ˢ image a b)

theorem compact (a b : ℕ) (pack : (Site 2 × B a b) ≃L[ℝ] Y) :
    IsCompact (Surface a b pack) :=
  ((isCompact_sphere _ _).prod (compact_image a b)).image pack.continuous

private theorem sphere_connected (a : ℕ) : IsConnected (sphere (0 : A a) 1) := by
  apply isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank ?_)
  · norm_num
  · simp [A]

theorem connected (a b : ℕ) (pack : (Site 2 × B a b) ≃L[ℝ] Y) :
    IsConnected (Surface a b pack) := by
  have fac : IsConnected (image a b) := (sphere_connected a).image _ (by
    intro z hz
    apply (analytic_embed (b:=b) _).continuousAt.continuousWithinAt
    intro eq
    simpa [eq] using mem_sphere_zero_iff_norm.mp hz)
  exact ((sphere_connected 0).prod fac).image _ pack.continuous.continuousOn

theorem full_span (a b : ℕ) (pack : (Site 2 × B a b) ≃L[ℝ] Y) :
    affineSpan ℝ (Surface a b pack) = ⊤ := by
  apply AffineMap.span_eq_top_of_surjective (f:=pack.toLinearEquiv.toAffineEquiv.toAffineMap)
    pack.surjective
  rw [affineSpan_prod_eq, full_affine_span]
  have h : affineSpan ℝ circle = ⊤ := by
    apply affineSpan_eq_top_of_nonempty_interior
    rw [convexHull_sphere_eq_closedBall _ (by norm_num : (0:ℝ)≤1)]
    exact ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  rw [h,AffineSubspace.prod_top_top]

private def circleChart (j : Fin 2 × Bool) : OpenPartialHomeomorph (Site 1) circle :=
  (Crossings.ProductFactorAtlas.baseChart (a:=0) j).trans
    (Homeomorph.setCongr Crossings.SliceSphereGeometry.surface_eq).toOpenPartialHomeomorph

private def param (a : ℕ) : Site ((a+1)+1) ≃L[ℝ] Site 1 × Site (a+1) :=
  (EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=a+1) (m:=1)).trans
    (ContinuousLinearEquiv.prodComm ℝ _ _)

private def target (a b : ℕ) (pack : (Site 2 × B a b) ≃L[ℝ] Y) :
    (circle × image a b) ≃ₜ Surface a b pack :=
  (Homeomorph.Set.prod circle (image a b)).symm.trans (pack.toHomeomorph.image _)

abbrev Index (a : ℕ) := (Fin 2 × Bool) × (Fin (a+2) × Bool)

def chart (a b : ℕ) (pack : (Site 2 × B a b) ≃L[ℝ] Y) (j : Index a) :
    OpenPartialHomeomorph (Site ((a+1)+1)) (Surface a b pack) :=
  ((param a).toHomeomorph.toOpenPartialHomeomorph.trans
    ((circleChart j.1).prod (Crossings.ProductFactorAtlas.chart b j.2))).trans
      (target a b pack).toOpenPartialHomeomorph

private theorem src {a b} {pack : (Site 2 × B a b) ≃L[ℝ] Y} {j : Index a}
    {u : Site ((a+1)+1)} (hu : u∈(chart a b pack j).source) :
    ((param a) u).1∈(circleChart j.1).source ∧
    ((param a) u).2∈(Crossings.ProductFactorAtlas.chart b j.2).source := hu.1.2

private theorem deriv {a b} {pack : (Site 2 × B a b) ≃L[ℝ] Y} {j : Index a}
    {u : Site ((a+1)+1)} (hu : u∈(chart a b pack j).source) :
    ContDiffAt ℝ ω (fun w => (chart a b pack j w : Y)) u ∧
    Function.Injective (fderiv ℝ (fun w => (chart a b pack j w : Y)) u) := by
  let f := fun z => (circleChart j.1 z : Site 2)
  let g := fun z => (Crossings.ProductFactorAtlas.chart b j.2 z : B a b)
  let z := param a u
  have h := src hu
  have hf : ContDiffAt ℝ ω f z.1 := Crossings.ProductFactorAtlas.base_analytic j.1 h.1.1
  have hg : ContDiffAt ℝ ω g z.2 := Crossings.ProductFactorAtlas.chart_analytic j.2 h.2
  have finj : Function.Injective (fderiv ℝ f z.1) :=
    (Crossings.EllipsoidAtlas.atlas (fun _ : Fin 2 => (1:ℝ)) (fun _ => zero_lt_one)).immersion j.1 _ h.1.1
  have ginj : Function.Injective (fderiv ℝ g z.2) :=
    (Crossings.ProductFactorAtlas.atlas a b).immersion j.2 _ h.2
  have form : (fun w => (chart a b pack j w : Y)) = pack ∘ Prod.map f g ∘ param a := rfl
  rw [form]
  constructor
  · exact pack.contDiff.contDiffAt.comp u ((hf.prodMap hg).comp u (param a).contDiff.contDiffAt)
  · have fd := (hf.differentiableAt (by simp)).hasFDerivAt
    have gd := (hg.differentiableAt (by simp)).hasFDerivAt
    rw [(pack.hasFDerivAt.comp u ((HasFDerivAt.prodMap z fd gd).comp u (param a).hasFDerivAt)).fderiv]
    intro v w e
    apply (param a).injective
    apply Prod.ext
    · exact finj (congrArg Prod.fst (pack.injective e))
    · exact ginj (congrArg Prod.snd (pack.injective e))

theorem chart_analytic {a b : ℕ} {pack : (Site 2 × B a b) ≃L[ℝ] Y} {j : Index a}
    {u : Site ((a+1)+1)} (hu : u∈(chart a b pack j).source) :
    ContDiffAt ℝ ω (fun w => (chart a b pack j w : Y)) u := (deriv hu).1

def atlas (a b : ℕ) (pack : (Site 2 × B a b) ≃L[ℝ] Y) :
    EmbeddedAtlas (Site ((a+1)+1)) (Surface a b pack) (Index a) where
  chart := chart a b pack
  cover p := by
    let t := (target a b pack).symm p
    let e := Homeomorph.setCongr (Crossings.SliceSphereGeometry.surface_eq (k:=1))
    obtain ⟨i,hi⟩ := (Crossings.EllipsoidAtlas.atlas (fun _ : Fin 2 => (1:ℝ))
      (fun _ => zero_lt_one)).cover (e.symm t.1)
    obtain ⟨j,hj⟩ := (Crossings.ProductFactorAtlas.atlas a b).cover t.2
    exact ⟨(i,j),Set.mem_univ _,⟨⟨⟨Set.mem_univ _,hi⟩,hj⟩,Set.mem_univ _⟩⟩
  smooth _ z hz := ((deriv hz).1.of_le (by simp)).contDiffWithinAt
  immersion _ _ hz := (deriv hz).2

theorem analytic (a b : ℕ) (pack : (Site 2 × B a b) ≃L[ℝ] Y) :
    Crossings.AnalyticHyperplaneManifold.AnalyticCharts (Site ((a+1)+1)) (Surface a b pack) := by
  intro p
  obtain ⟨j,hj⟩ := (atlas a b pack).cover p
  exact ⟨chart a b pack j,hj,(deriv ((chart a b pack j).map_target hj)).1⟩

end Crossings.ProductManifold
