-- The ellipse times its spherical factor has full axial slices and admits a noncritical axial coordinate at every point between the ends of the ellipse.
import Crossings.ProductSphericalFactor
import Crossings.SliceSphereGeometry
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Prod

noncomputable section

namespace Crossings.ProductAxialGeometry

open Set Metric Crossings.Secant Crossings.ProductSphericalFactor
open Crossings.RegularManifold Crossings.SliceWindowTheorem
open scoped Topology ContDiff

abbrev Space (a b : ℕ) := Site (((a+2+b)+1)+1)

private def join (a b : ℕ) (p : Site 2 × B a b) : Space a b :=
  WithLp.toLp 2 <| Fin.cons (2*p.1 0) (Fin.cons (p.1 1) (fun i => p.2 (finSumFinEquiv.symm i)))

private def split (a b : ℕ) (p : Space a b) : Site 2 × B a b :=
  (WithLp.toLp 2 ![p 0/2,p 1], WithLp.toLp 2 (fun i => p (finSumFinEquiv i).succ.succ))

def pack (a b : ℕ) : (Site 2 × B a b) ≃L[ℝ] Space a b :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := join a b
    invFun := split a b
    left_inv := by
      rintro ⟨x,y⟩
      apply Prod.ext
      · ext i
        fin_cases i <;> simp [join,split]
      · ext i
        simp [join,split]
    right_inv := by
      intro p
      ext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
      · simp [join,split]
        ring
      · simp [join,split]
      · simp [join,split]
    map_add' := by
      intro p q
      ext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => rfl) j) i
      · simp [join,mul_add]
      · rfl
    map_smul' := by
      intro c p
      ext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => rfl) j) i
      · change 2*(c*p.1 0) = c*(2*p.1 0)
        ring
      · rfl }

def surface (a b : ℕ) : Set (Space a b) :=
  pack a b '' (sphere (0:Site 2) 1 ×ˢ ProductSphericalFactor.image a b)

theorem axis_pack {a b : ℕ} (p : Site 2 × B a b) :
    axis (pack a b p)=2*p.1 0 := rfl

theorem pack_norm {a b : ℕ} (p : Site 2 × B a b) :
    ‖pack a b p‖^2 = (2*p.1 0)^2+(p.1 1)^2+‖p.2‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  change (2*p.1 0)^2+((p.1 1)^2+∑ i : Fin (a+2+b), (p.2 (finSumFinEquiv.symm i))^2)=_
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun j => (p.2 j)^2)]
  ring

def axialHeight (x : ℝ) := 2+(3/4)*x^2

theorem height_smooth : ContDiff ℝ 2 axialHeight := by
  change ContDiff ℝ 2 (fun x : ℝ => 2+(3/4)*x^2)
  fun_prop

theorem height_second (x : ℝ) : iteratedDeriv 2 axialHeight x = 3/2 := by
  change iteratedDeriv 2 (fun z : ℝ => 2+(3/4)*z^2) x=3/2
  rw [iteratedDeriv_const_add (by decide : 0<2),iteratedDeriv_const_mul_field,
    iteratedDeriv_pow]
  norm_num

theorem height {a b : ℕ} {p : Space a b} (hp : p∈surface a b) :
    ‖p‖^2=axialHeight (axis p) := by
  obtain ⟨⟨u,y⟩,hu,rfl⟩ := hp
  have h1 := congrArg (fun x : ℝ => x^2) (mem_sphere_zero_iff_norm.mp hu.1)
  have h2 := mem_sphere_zero_iff_norm.mp (image_on_sphere a b hu.2)
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow] at h1
  rw [pack_norm,axis_pack]
  dsimp [axialHeight]
  rw [h2]
  nlinarith

theorem range_surface {a b : ℕ} {p : Space a b} (hp : p∈surface a b) :
    axis p ∈ Icc (-2:ℝ) 2 := by
  obtain ⟨⟨u,y⟩,hu,rfl⟩ := hp
  have h1 := congrArg (fun x : ℝ => x^2) (mem_sphere_zero_iff_norm.mp hu.1)
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow] at h1
  rw [axis_pack]
  constructor <;> dsimp <;> nlinarith [sq_nonneg (u 1),sq_nonneg (u 0-1),sq_nonneg (u 0+1)]

theorem fills {a b : ℕ} (v : ℝ) (hv : v ∈ Ioo (-2:ℝ) 2) :
    (convexHull ℝ (surface a b)) ∩ {p | axis p=v} =
      convexHull ℝ {p∈surface a b | axis p=v} := by
  let C := sphere (0:Site 2) 1
  let M := ProductSphericalFactor.image a b
  have mapH (S : Set (Site 2 × B a b)) :
      convexHull ℝ (pack a b '' S) = pack a b '' convexHull ℝ S :=
    ((pack a b).toLinearEquiv.toLinearMap.image_convexHull S).symm
  have level : {p∈surface a b | axis p=v} = pack a b '' ({u∈C | axis u=v/2} ×ˢ M) := by
    ext p
    constructor
    · rintro ⟨⟨⟨u,y⟩,hu,rfl⟩,h⟩
      refine ⟨(u,y),⟨⟨hu.1,?_⟩,hu.2⟩,rfl⟩
      change 2*u 0=v at h
      change u 0=v/2
      linarith
    · rintro ⟨⟨u,y⟩,hu,rfl⟩
      refine ⟨⟨(u,y),⟨hu.1.1,hu.2⟩,rfl⟩,?_⟩
      have h : u 0=v/2 := hu.1.2
      change 2*u 0=v
      linarith
  have hh : v/2 ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have circle : convexHull ℝ {u∈C | axis u=v/2} = convexHull ℝ C ∩ {u | axis u=v/2} :=
    (Crossings.SliceSphereGeometry.fills (k:=0) (v/2) hh).symm
  rw [level,mapH,convexHull_prod,circle]
  change (convexHull ℝ (pack a b '' (C ×ˢ M))) ∩ _ = _
  rw [mapH,convexHull_prod]
  ext p
  constructor
  · rintro ⟨⟨⟨u,y⟩,hu,rfl⟩,h⟩
    refine ⟨(u,y),⟨⟨hu.1,?_⟩,hu.2⟩,rfl⟩
    change 2*u 0=v at h
    change u 0=v/2
    linarith
  · rintro ⟨⟨u,y⟩,hu,rfl⟩
    refine ⟨⟨(u,y),⟨hu.1.1,hu.2⟩,rfl⟩,?_⟩
    have h : u 0=v/2 := hu.1.2
    change 2*u 0=v
    linarith

theorem submersion {a b : ℕ} (p : surface a b) (hp : axis (p:Space a b) ∈ Ioo (-2:ℝ) 2) :
    ∃ w∈tangent (surface a b) (p:Space a b), axis w≠0 := by
  obtain ⟨z,mem,hp'⟩ := p.property
  rcases z with ⟨u,y⟩
  let P := pack a b
  let T : Site 2 → Space a b := fun ξ => P (ξ,y)
  let D := P.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Site 2) (B a b))
  have hd : HasFDerivAt T D u := P.hasFDerivAt.comp u (hasFDerivAt_prodMk_left u y)
  have maps : T '' sphere (0:Site 2) 1 ⊆ surface a b := by
    rintro _ ⟨ξ,hξ,rfl⟩
    exact ⟨(ξ,y),⟨hξ,mem.2⟩,rfl⟩
  have ht : tangent (sphere (0:Site 2) 1) u ≤ (tangent (surface a b) (T u)).comap D.toLinearMap := by
    apply Submodule.span_le.mpr
    intro w hw
    exact Submodule.subset_span (tangentConeAt_mono maps (hd.hasFDerivWithinAt.mapsTo_tangent_cone hw))
  have hx : axis u ∈ Ioo (-1:ℝ) 1 := by
    rw [← hp',axis_pack] at hp
    change -1<u 0 ∧ u 0<1
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
  obtain ⟨w,hw,hax⟩ := Crossings.SliceSphereGeometry.submersion (k:=0) ⟨u,mem.1⟩ hx
  refine ⟨D w,?_,?_⟩
  · rw [← hp']
    exact ht hw
  · change 2*w 0≠0
    exact mul_ne_zero (by norm_num) hax

theorem interior_axis {a b : ℕ} {q : Space a b} (hq : q∈interior (convexHull ℝ (surface a b))) :
    axis q ∈ Ioo (-2:ℝ) 2 := by
  have haxis : Function.Surjective (axis (d:=a+2+b+1)) := by
    intro t
    refine ⟨EuclideanSpace.single 0 t,?_⟩
    change (EuclideanSpace.single 0 t : Space a b) 0=t
    simp
  have sub : convexHull ℝ (surface a b) ⊆ axis ⁻¹' Icc (-2:ℝ) 2 :=
    convexHull_min (fun _ hp => range_surface hp) ((convex_Icc _ _).linear_preimage axis.toLinearMap)
  have ho := (axis.isOpenMap haxis).image_interior_subset (convexHull ℝ (surface a b)) ⟨q,hq,rfl⟩
  have h := interior_mono (image_subset_iff.mpr sub) ho
  rwa [interior_Icc] at h

open MeasureTheory MeasureTheory.Measure

theorem ae_distinct_axes (k : ℕ) :
    ∀ᵐ z : Site (k+1) × Site (k+1) ∂volume, axis z.1 ≠ axis z.2 := by
  let X := Site (k+1)
  let A : X × X →L[ℝ] ℝ := axis.comp (ContinuousLinearMap.fst ℝ X X) -
    axis.comp (ContinuousLinearMap.snd ℝ X X)
  have hk : A.toLinearMap.ker ≠ ⊤ := by
    intro he
    have hz := DFunLike.congr_fun (LinearMap.ker_eq_top.mp he) (EuclideanSpace.single 0 1,0)
    change (EuclideanSpace.single 0 1 : X) 0-(0:X) 0=0 at hz
    simp [X] at hz
  let : (volume : Measure (X × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hn := addHaar_submodule volume A.toLinearMap.ker hk
  rw [ae_iff]
  apply measure_mono_null _ hn
  intro z hz
  change axis z.1-axis z.2=0
  exact sub_eq_zero.mpr (not_not.mp hz)

end Crossings.ProductAxialGeometry
