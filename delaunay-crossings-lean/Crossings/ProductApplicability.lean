-- Used in linear growth across families of parallel slices.
import Crossings.ProductAxialGeometry
import Crossings.ProductSpheroidLaw

noncomputable section

namespace Crossings.ProductApplicability

open Set Metric MeasureTheory Crossings.Secant Crossings.RegularManifold
open Crossings.SliceWindowTheorem Crossings.SliceWalkUpper Crossings.ChartMass
open scoped ENNReal

structure Geometry {d : ℕ} (V : Set (Site (d+1))) : Prop where
  axialRange : axis '' V ⊆ Icc (-2:ℝ) 2
  left_endpoint : (-2:ℝ) ∈ axis '' V
  right_endpoint : (2:ℝ) ∈ axis '' V
  height_data : ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Icc (-2:ℝ) 2) ∧
    (∀ t ∈ Icc (-2:ℝ) 2, iteratedDeriv 2 h t = 3/2) ∧
    (∀ p ∈ V, ‖p‖^2 = h (axis p))
  submersion : ∀ p : V, axis (p : Site (d+1)) ∈ Ioo (-2:ℝ) 2 →
    ∃ w ∈ tangent V (p : Site (d+1)), axis w ≠ 0
  fills : ∀ t ∈ Ioo (-2:ℝ) 2, convexHull ℝ V ∩ {p | axis p = t} =
    convexHull ℝ {p ∈ V | axis p = t}

structure Sampling {d : ℕ} (δ : ℕ) (V : Set (Site (d+1))) : Prop where
  probability : IsProbabilityMeasure (normalizedIntrinsic V δ)
  absolute_continuity : (normalizedIntrinsic V δ) ≪ (μH[(δ:ℝ)] : Measure V)
  exact_volume_fraction : ∀ A : Set V, (normalizedIntrinsic V δ).real A =
    let H := (μH[(δ:ℝ)] : Measure V)
    H.real A / H.real univ
  hyperplane_null : Crossings.SliceGeneralPosition.HyperplaneNull
    ((normalizedIntrinsic V δ).map ((↑) : V → Site (d+1)))

private theorem single_sphere (d : ℕ) {t : ℝ} (ht : |t| = 1) :
    (EuclideanSpace.single (0 : Fin (d+1)) t : Site (d+1)) ∈ sphere 0 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  simpa [PiLp.norm_single] using ht

open Crossings.ProductAxialGeometry in
theorem product (a b : ℕ) : Geometry (ProductAxialGeometry.surface a b) := by
  let yset := ProductSphericalFactor.image a b
  have ne : yset.Nonempty := by
    obtain ⟨p,hp⟩ := (ProductManifold.connected a b (pack a b)).nonempty
    obtain ⟨⟨u,y⟩,hy,_⟩ := hp
    exact ⟨y,hy.2⟩
  obtain ⟨y,hy⟩ := ne
  have ends (t : ℝ) (ht : |t|=1) : 2*t ∈ axis '' surface a b := by
    let u : Site 2 := EuclideanSpace.single 0 t
    refine ⟨pack a b (u,y),⟨(u,y),⟨single_sphere 1 ht,hy⟩,rfl⟩,?_⟩
    rw [axis_pack]
    simp [u]
  refine ⟨?_,by simpa using ends (-1) (by norm_num), by simpa using ends 1 (by norm_num),
    ⟨axialHeight,height_smooth.contDiffOn,fun t _ => height_second t, fun _ => height⟩,
    submersion,fills⟩
  rintro _ ⟨p,hp,rfl⟩
  exact range_surface hp

open Crossings.ProductSpheroidGeometry in
theorem spheroid (a : ℕ) : Geometry (V a) := by
  let h : ℝ → ℝ := fun x => 1+(3/4)*x^2
  have coord (u : Site (a+2)) : axis (T a u) = 2 * axis u := Crossings.AxialSpheroid.axis (by norm_num) zero_lt_one u
  have ends (t : ℝ) (ht : |t|=1) : 2*t ∈ axis '' V a := by
    let u : Site (a+2) := EuclideanSpace.single 0 t
    refine ⟨T a u,⟨u,single_sphere (a+1) ht,rfl⟩,?_⟩
    rw [coord]
    simp [axis,u]
  refine ⟨?_,by simpa using ends (-1) (by norm_num),by simpa using ends 1 (by norm_num),⟨h,?_,?_,?_⟩,?_,?_⟩
  · rintro _ ⟨p,⟨u,hu,rfl⟩,rfl⟩
    rw [coord]
    have un : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have bound : ‖u 0‖ ≤ ‖u‖ := PiLp.norm_apply_le u 0
    rw [Real.norm_eq_abs,un,abs_le] at bound
    change -2 ≤ 2*u 0 ∧ 2*u 0 ≤ 2
    constructor <;> linarith [bound.1,bound.2]
  · have smooth : ContDiff ℝ 2 h := by dsimp [h]; fun_prop
    exact smooth.contDiffOn
  · intro t _
    dsimp [h]
    rw [iteratedDeriv_const_add (by decide : 0<2),iteratedDeriv_const_mul_field,iteratedDeriv_pow]
    norm_num
  · rintro _ ⟨u,hu,rfl⟩
    rw [coord]
    rw [show ‖T a u‖^2 = ((2:ℝ)^2-1^2)*(u 0)^2+1^2 from
      Crossings.AxialSpheroid.height_on_unit (by norm_num) zero_lt_one u hu]
    change _ = 1+(3/4)*(2*u 0)^2
    ring
  · intro p hp
    obtain ⟨u,hu,eq⟩ := p.property
    rw [← eq,coord] at hp
    have ui : axis u ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hp.1],by linarith [hp.2]⟩
    obtain ⟨w,hw,hwax⟩ := Crossings.SliceSphereGeometry.submersion (k:=a) ⟨u,hu⟩ ui
    let D := (T a).toContinuousLinearMap
    have move : tangent (sphere (0:Site (a+2)) 1) u ≤
        (tangent (V a) (T a u)).comap D.toLinearMap := by
      apply Submodule.span_le.mpr
      intro z hz
      have maps : (T a) '' sphere (0:Site (a+2)) 1 ⊆ V a := Subset.rfl
      have hd : HasFDerivAt (T a) D u := D.hasFDerivAt
      exact Submodule.subset_span
        (tangentConeAt_mono maps (hd.hasFDerivWithinAt.mapsTo_tangent_cone hz))
    refine ⟨T a w,?_,?_⟩
    · rw [← eq]
      exact move hw
    · rw [coord]
      exact mul_ne_zero (by norm_num) hwax
  · intro t ht
    let S := Crossings.AxialSpheroid.unit (a+1)
    have scale (u : Site (a+2)) : axis (T a u) = t ↔ axis u = t/2 := by
      rw [coord]
      constructor <;> intro he <;> linarith
    have image_level (A : Set (Site (a+2))) :
        T a '' A ∩ {p | axis p = t} = T a '' (A ∩ {p | axis p = t/2}) := by
      ext p
      constructor
      · rintro ⟨⟨u,hu,rfl⟩,he⟩
        exact ⟨u,⟨hu,(scale u).mp he⟩,rfl⟩
      · rintro ⟨u,⟨hu,he⟩,rfl⟩
        exact ⟨⟨u,hu,rfl⟩,(scale u).mpr he⟩
    have hull (A : Set (Site (a+2))) :
        convexHull ℝ (T a '' A) = T a '' convexHull ℝ A :=
      ((T a).toLinearEquiv.toLinearMap.image_convexHull A).symm
    let L : Set (Site (a+2)) := {p | axis p = t}
    let L' : Set (Site (a+2)) := {p | axis p = t/2}
    have sphere_slice : convexHull ℝ S ∩ L' = convexHull ℝ (S ∩ L') :=
      Crossings.SliceSphereGeometry.fills (k:=a) (t/2)
        ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change convexHull ℝ (T a '' S) ∩ L = convexHull ℝ ((T a '' S) ∩ L)
    calc
      convexHull ℝ (T a '' S) ∩ L = T a '' (convexHull ℝ S ∩ L') :=
        (congrArg (fun A => A ∩ L) (hull S)).trans (image_level (convexHull ℝ S))
      _ = T a '' convexHull ℝ (S ∩ L') := congrArg (fun A => T a '' A) sphere_slice
      _ = convexHull ℝ ((T a '' S) ∩ L) :=
        (hull (S ∩ L')).symm.trans (congrArg (convexHull ℝ) (image_level S).symm)

theorem sampling {d δ : ℕ} {V : Set (Site (d+1))}
    (connected : IsConnected V)
    (analytic : Crossings.AnalyticHyperplaneManifold.AnalyticCharts (Site δ) V)
    (full : affineSpan ℝ V = ⊤) (prob : IsProbabilityMeasure (normalizedIntrinsic V δ)) :
    Sampling δ V := by
  let _ : ConnectedSpace V := isConnected_iff_connectedSpace.mp connected
  have ac : (normalizedIntrinsic V δ) ≪ (μH[(δ:ℝ)] : Measure V) :=
    Measure.smul_absolutelyContinuous
  exact ⟨prob,ac,normalizedIntrinsic_real δ,Crossings.AnalyticHyperplaneManifold.hyperplanes analytic full _
    (by simpa only [Site,finrank_euclideanSpace_fin] using ac)⟩

end Crossings.ProductApplicability
