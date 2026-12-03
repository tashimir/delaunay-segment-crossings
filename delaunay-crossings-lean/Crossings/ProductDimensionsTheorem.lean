-- Used in linear growth across families of parallel slices.
import Crossings.ProductCounterexample
import Crossings.ProductApplicability

noncomputable section

namespace Crossings.ProductDimensionsTheorem

open scoped ContDiff

open Set MeasureTheory Crossings.Secant Crossings.RegularManifold
open Crossings.ProductWalkLaw Crossings.SliceWindowTheorem
open Crossings.SliceWalkUpper Crossings.SliceWalkLower Crossings.ProductAxialGeometry

def Bounded {d k : ℕ} (V : Set (Site (d+1))) (u v : Site (d+1)) : Prop :=
  ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (fun p => ‖p‖^2) (d+1)) (n:ℕ),
    N≤n → CoversHull rule n → cost k rule n u v ≤ C

def LinearRate {d k : ℕ} (V : Set (Site (d+1))) (u v : Site (d+1)) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (fun p => ‖p‖^2) (d+1)) (n:ℕ),
    N≤n → CoversHull rule n → c*n ≤ cost k rule n u v ∧ cost k rule n u v ≤ C*n

structure Example {d : ℕ} (δ : ℕ) (V : Set (Site (d+1))) : Prop where
  compact : IsCompact V
  connected : IsConnected V
  full_span : affineSpan ℝ V = ⊤
  interior_nonempty : (interior (convexHull ℝ V)).Nonempty
  embedded : ∃ (ι : Type) (charts : EmbeddedAtlas (Site δ) V ι), ∀ j z, z∈(charts.chart j).source →
    ContDiffAt ℝ ω (fun w => (charts.chart j w : Site (d+1))) z
  analytic : Crossings.AnalyticHyperplaneManifold.AnalyticCharts (Site δ) V
  axial_geometry : Crossings.ProductApplicability.Geometry V
  axial_sampling : Crossings.ProductApplicability.Sampling δ V
  axial_estimate : Law δ V
  bounded : ∀ u v, segment ℝ u v ⊆ interior (convexHull ℝ V) → axis v=axis u →
    Bounded (k:=δ) V u v
  linear : ∀ u v, segment ℝ u v ⊆ interior (convexHull ℝ V) → axis v≠axis u →
    LinearRate (k:=δ) V u v
  ae_linear : ∀ᵐ z : Site (d+1) × Site (d+1) ∂volume,
    z.1∈interior (convexHull ℝ V) → z.2∈interior (convexHull ℝ V) →
    LinearRate (k:=δ) V z.1 z.2

private theorem make {d δ : ℕ} {V : Set (Site (d+1))} {ι : Type}
    (compact : IsCompact V) (connected : IsConnected V) (full : affineSpan ℝ V=⊤)
    (atlas : EmbeddedAtlas (Site δ) V ι)
    (smooth : ∀ j z, z∈(atlas.chart j).source →
      ContDiffAt ℝ ω (fun w => (atlas.chart j w : Site (d+1))) z)
    (analytic : Crossings.AnalyticHyperplaneManifold.AnalyticCharts (Site δ) V) (law : Law δ V)
    (geometry : Crossings.ProductApplicability.Geometry V) :
    Example δ V :=
  ⟨compact,connected,full,interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr full,
   ⟨ι,atlas,smooth⟩,analytic,geometry,Crossings.ProductApplicability.sampling connected analytic full law.1,
   law,equal_axis law,different_axis law,ProductCounterexample.ae_linear law⟩

def Witness : (d δ : ℕ) → Set (Site d) → Prop
  | 0, _, _ => False
  | _+1, δ, V => Example δ V

theorem corollary_4_2 (d δ : ℕ) (hd : 3≤d) (hk : 2≤δ) (range : δ≤d-1) :
    ∃ V : Set (Site d), Witness d δ V := by
  obtain ⟨a,rfl⟩ : ∃ a, δ=a+2 := ⟨δ-2,by omega⟩
  by_cases hyp : d=a+3
  · subst d
    exact ⟨ProductSpheroidGeometry.V (a+1),
      make (ProductSpheroidGeometry.compact _) (ProductSpheroidGeometry.connected _)
        (ProductSpheroidGeometry.full_span _) (ProductSpheroidGeometry.atlas _)
        (fun _ _ hz => ProductSpheroidGeometry.chart_analytic hz)
        (ProductSpheroidGeometry.analytic _) (ProductSpheroidGeometry.law _)
        (Crossings.ProductApplicability.spheroid _)⟩
  · obtain ⟨b,rfl⟩ : ∃ b, d=((a+2+b)+1)+1 := ⟨d-(a+4),by omega⟩
    exact ⟨surface a b,make (ProductManifold.compact a b (pack a b))
      (ProductManifold.connected a b (pack a b)) (ProductManifold.full_span a b (pack a b))
      (ProductManifold.atlas a b (pack a b)) (fun _ _ hz => ProductManifold.chart_analytic hz)
      (ProductManifold.analytic a b (pack a b))
      (ProductCounterexample.product_law a b) (Crossings.ProductApplicability.product a b)⟩

end Crossings.ProductDimensionsTheorem
