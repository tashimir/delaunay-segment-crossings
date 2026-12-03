-- Covariance of regular queries under Euclidean rigid motions.
import Crossings.RegularManifold
import Crossings.ChartInvariance
import Mathlib.Analysis.Normed.Affine.Isometry

noncomputable section

namespace Crossings.RigidRegular

open Set Metric Crossings.SupportFamily Crossings.RegularManifold Crossings.RegularContacts
open Crossings.OrdinaryPower Crossings.OrdinaryLocus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem smooth_motion (T : E ≃ᵃⁱ[ℝ] F) : ContDiff ℝ 2 T := by
  have he : (T : E → F) = fun x => T.linearIsometryEquiv x + T 0 := by
    funext x
    simpa using T.map_vadd (0:E) x
  rw [he]
  exact T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const

private theorem motion_derivative (T : E ≃ᵃⁱ[ℝ] F) (x : E) :
    HasFDerivAt T T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have he : (T : E → F) = fun z => T.linearIsometryEquiv z + T 0 := by
    funext z
    simpa using T.map_vadd (0:E) z
  rw [he]
  exact T.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const _

variable {D ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {V : Set E}

private def movedChart (T : E ≃ᵃⁱ[ℝ] F) (e : OpenPartialHomeomorph D V) :
    OpenPartialHomeomorph D (T '' V) :=
  let t := T.toHomeomorph.image V
  { toPartialEquiv := e.toPartialEquiv.transEquiv t.toEquiv
    open_source := e.open_source
    open_target := e.open_target.preimage t.symm.continuous
    continuousOn_toFun := t.continuous.comp_continuousOn e.continuousOn
    continuousOn_invFun := e.symm.continuousOn.comp t.symm.continuous.continuousOn fun _ => id }

def movedAtlas (T : E ≃ᵃⁱ[ℝ] F) (a : EmbeddedAtlas D V ι) :
    EmbeddedAtlas D (T '' V) ι where
  chart i := movedChart T (a.chart i)
  cover p := a.cover ((T.toHomeomorph.image V).symm p)
  smooth i := (smooth_motion T).comp_contDiffOn (a.smooth i)
  immersion i x hx := by
    have hf := ((a.smooth i).contDiffAt ((a.chart i).open_source.mem_nhds hx)).differentiableAt
      (by norm_num)
    change Function.Injective ⇑(fderiv ℝ (T ∘ fun z => ((a.chart i) z : E)) x)
    rw [fderiv_comp x (motion_derivative T _).differentiableAt hf, (motion_derivative T _).fderiv]
    exact T.linearIsometryEquiv.injective.comp (a.immersion i x hx)

theorem hull_image (T : E ≃ᵃⁱ[ℝ] F) (S : Set E) :
    T '' convexHull ℝ S = convexHull ℝ (T '' S) :=
  T.toAffineEquiv.toAffineMap.image_convexHull S

theorem interior_hull_image (T : E ≃ᵃⁱ[ℝ] F) (S : Set E) :
    T '' interior (convexHull ℝ S) = interior (convexHull ℝ (T '' S)) := by
  change T.toHomeomorph '' _ = _
  rw [T.toHomeomorph.image_interior]
  exact congrArg interior (hull_image T S)

theorem contacts_image (T : E ≃ᵃⁱ[ℝ] F) (V : Set E) (c : E) (r : ℝ) :
    T '' (V ∩ sphere c r) = (T '' V) ∩ sphere (T c) r := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hx,(T.dist_map x c).trans he⟩
  · rintro ⟨⟨x,hx,rfl⟩,he⟩
    exact ⟨x,⟨hx,(T.dist_map x c).symm.trans he⟩,rfl⟩

theorem family_image (T : E ≃ᵃⁱ[ℝ] F) {Q V : Set E} {q c : E} {r : ℝ} :
    (T q,T c,r) ∈ family (T '' V) (T '' Q) ↔ (q,c,r) ∈ family V Q := by
  have hh := hull_image T (V ∩ sphere c r)
  rw [contacts_image] at hh
  change (T q ∈ T '' Q ∧ 0 ≤ r ∧ Disjoint (T '' V) (ball (T c) r) ∧ T q ∈ _) ↔ _
  rw [← hh, T.injective.mem_set_image, T.injective.mem_set_image]
  have hd : Disjoint (T '' V) (ball (T c) r) ↔ Disjoint V (ball c r) := by
    simp only [Set.disjoint_left]
    constructor
    · intro h x hx hy
      exact h (mem_image_of_mem T hx) (by simpa only [mem_ball,T.dist_map] using hy)
    · rintro h _ ⟨x,hx,rfl⟩ hy
      exact h hx (by simpa only [mem_ball,T.dist_map] using hy)
  rw [hd]
  rfl

theorem tangent_map_le (T : E ≃ᵃⁱ[ℝ] F) (V : Set E) (x : E) :
    (tangent V x).map T.linearIsometryEquiv.toLinearEquiv.toLinearMap ≤ tangent (T '' V) (T x) := by
  unfold tangent
  rw [Submodule.map_span]
  apply Submodule.span_mono
  exact ((motion_derivative T x).hasFDerivWithinAt.mapsTo_tangent_cone).image_subset

theorem contactSpan_map_le (T : E ≃ᵃⁱ[ℝ] F) (V S : Set E) :
    (contactSpan (tangent V) S).map T.linearIsometryEquiv.toLinearEquiv.toLinearMap ≤
      contactSpan (tangent (T '' V)) (T '' S) := by
  rw [contactSpan,Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨v,(⟨x,hx,y,hy,rfl⟩|hv),rfl⟩
  · exact Or.inl ⟨T x,mem_image_of_mem T hx,T y,mem_image_of_mem T hy,T.map_vsub x y⟩
  · obtain ⟨x,hv⟩ := mem_iUnion.mp hv
    obtain ⟨hx,hv⟩ := mem_iUnion.mp hv
    exact Or.inr (mem_iUnion.mpr ⟨T x,mem_iUnion.mpr ⟨mem_image_of_mem T hx,
      tangent_map_le T V x ⟨v,hv,rfl⟩⟩⟩)

theorem map_ordinary (T : E ≃ᵃⁱ[ℝ] F) (a : EmbeddedAtlas D V ι)
    {c : E} {r : ℝ} {p : V} (h : Ordinary a.chart (c,r) p) :
    Ordinary (movedAtlas T a).chart (T c,r) ((T.toHomeomorph.image V) p) := by
  obtain ⟨i,hi,hH⟩ := h
  let e := a.chart i
  let t := T.toHomeomorph.image V
  have hback : t.symm (t p) = p := t.symm_apply_apply p
  have htarget : t p ∈ (movedChart T e).target := by
    change t.symm (t p) ∈ e.target
    rwa [hback]
  let z := e.symm p
  have hφ := (a.smooth i).contDiffAt (e.open_source.mem_nhds (e.map_target hi))
  have hψ := (smooth_motion T).contDiffAt.comp z hφ
  have h1 := chartPower_contDiffAt (c,r) z hφ
  have h2 := chartPower_contDiffAt (T c,r) z hψ
  have eqpow : (fun y => chartPower (T ∘ fun w => (e w:E)) ((T c,r),y)) =
      (fun y => chartPower (fun w => (e w:E)) ((c,r),y)) := by
    funext y
    simp only [chartPower,Function.comp_apply,← dist_eq_norm,T.dist_map]
  refine ⟨i,htarget,?_⟩
  intro u hu
  change 0 < curvature (chartPower (T ∘ fun w => (e w:E))) ((T c,r),e.symm (t.symm (t p))) (0,u)
  rw [hback]
  change 0 < curvature _ ((T c,r),z) _
  rw [← ChartInvariance.fibre_curvature h2, eqpow, ChartInvariance.fibre_curvature h1]
  exact hH u hu

theorem map_regular (T : E ≃ᵃⁱ[ℝ] F) (a : EmbeddedAtlas D V ι) :
    MapsTo T (regular a) (regular (movedAtlas T a)) := by
  classical
  rintro q ⟨hq,hqV,hr⟩
  refine ⟨?_,fun h => hqV (T.injective.mem_set_image.mp h),?_⟩
  · rw [← interior_hull_image]
    exact mem_image_of_mem T hq
  intro c r hs
  obtain ⟨c,rfl⟩ := T.surjective c
  have hf : (q,c,r) ∈ family V univ := (family_image T).mp (by
    rw [Set.image_univ, T.surjective.range_eq]
    exact hs)
  obtain ⟨hO,hS⟩ := hr c r hf
  constructor
  · intro y hy
    obtain ⟨p,rfl⟩ := (T.toHomeomorph.image V).surjective y
    apply map_ordinary T a (hO p ?_)
    change dist (T (p:E)) (T c) = r at hy
    simpa only [mem_sphere,T.dist_map] using hy
  · intro B hB hmin
    let S := T ⁻¹' (B : Set F)
    have hrep : q ∈ convexHull ℝ S := by
      apply T.injective.mem_set_image.mp
      rw [hull_image, T.surjective.image_preimage]
      exact hmin.1
    obtain ⟨A,hA,hminimal,_⟩ := minimal_subset hrep
    have him : T '' (A : Set E) ⊆ (B : Set F) := by rintro _ ⟨p,hp,rfl⟩; exact hA hp
    have hcontacts : (A : Set E) ⊆ V ∩ sphere c r := by
      intro x hx
      apply T.injective.mem_set_image.mp
      rw [contacts_image]
      exact hB (hA hx)
    have htop := hS A hcontacts hminimal
    have hle := contactSpan_map_le T V (A : Set E)
    rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr T.linearIsometryEquiv.surjective] at hle
    apply top_unique
    refine hle.trans ?_
    unfold contactSpan
    apply Submodule.span_mono
    rintro v (⟨x,hx,y,hy,hxy⟩|hv)
    · exact Or.inl ⟨x,him hx,y,him hy,hxy⟩
    · obtain ⟨x,hv⟩ := mem_iUnion.mp hv
      obtain ⟨hx,hv⟩ := mem_iUnion.mp hv
      exact Or.inr (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨him hx,hv⟩⟩)

end Crossings.RigidRegular
