-- A positive change of vertical scale preserves the axial lift and every selected cell of the prolate spheroid under its coordinate dilation.
import Crossings.SliceWalkUpper
import Crossings.SphereSupport
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section

namespace Crossings.AxialSpheroid

open Set Metric MeasureTheory Crossings.Secant Crossings.SupportSlopes Crossings.SliceWalkUpper
open Crossings.WindowWalk Crossings.MeasurableSimplices Crossings.SegmentCount Crossings.Occupancy
open scoped InnerProductSpace

def unit (k : ℕ) : Set (Site (k+1)) := sphere 0 1

def stretch (k : ℕ) (R a : ℝ) (hR : 0<R) (ha : 0<a) : Site (k+1) ≃L[ℝ] Site (k+1) :=
  let c (i : Fin (k+1)) := if i=0 then R else a
  have hn (i) : c i ≠ 0 := by dsimp [c]; split <;> positivity
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (fun i => c i*x i)
      invFun := fun y => WithLp.toLp 2 (fun i => y i/c i)
      left_inv := by intro x; ext i; exact mul_div_cancel_left₀ _ (hn i)
      right_inv := by intro x; ext i; change c i*(x i/c i)=x i; field_simp [hn i]
      map_add' := by intro x y; ext i; exact mul_add _ _ _
      map_smul' := by intro b x; ext i; change c i*(b*x i)=b*(c i*x i); ring }

def shell (k : ℕ) (R a : ℝ) (hR : 0<R) (ha : 0<a) := stretch k R a hR ha '' unit k

theorem coord {k : ℕ} {R a : ℝ} (hR : 0<R) (ha : 0<a) (x : Site (k+1)) (i : Fin (k+1)) :
    stretch k R a hR ha x i = (if i=0 then R else a)*x i := rfl

theorem axis {k : ℕ} {R a : ℝ} (hR : 0<R) (ha : 0<a) (x : Site (k+1)) :
    stretch k R a hR ha x 0 = R*x 0 := by simp [coord]

theorem norm_stretch_sq {k : ℕ} {R a : ℝ} (hR : 0<R) (ha : 0<a) (x : Site (k+1)) :
    ‖stretch k R a hR ha x‖^2 = a^2*‖x‖^2+(R^2-a^2)*(x 0)^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,coord,ite_true,eq_self,
    Fin.succ_ne_zero,ite_false,mul_pow,← Finset.mul_sum]
  ring

theorem height_on_unit {k : ℕ} {R a : ℝ} (hR : 0<R) (ha : 0<a) (x : Site (k+1)) (hx : x∈unit k) :
    ‖stretch k R a hR ha x‖^2 = (R^2-a^2)*(x 0)^2+a^2 := by
  have h : ‖x‖=1 := by simpa [unit] using hx
  rw [norm_stretch_sq,h]
  ring

section Transport

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {V : Set E} {H L : E → ℝ} {scale β : ℝ} {d n : ℕ}

def pullPlane (T : E ≃L[ℝ] E) (scale β : ℝ) (p : Plane E) : Plane E :=
  ⟨scale⁻¹ • T.toContinuousLinearMap.adjoint p.grad, (p.intercept-β)/scale⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem pullPlane_eval (T : E ≃L[ℝ] E) (p : Plane E) (scale β : ℝ) (x : E) :
    (pullPlane T scale β p).eval x = (p.eval (T x)-β)/scale := by
  simp only [pullPlane,Plane.eval,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
  change scale⁻¹*⟪p.grad,T x⟫_ℝ+(p.intercept-β)/scale=(⟪p.grad,T x⟫_ℝ+p.intercept-β)/scale
  ring

def siteMap (T : E ≃L[ℝ] E) (V : Set E) : V ≃ₜ (T '' V) := T.toHomeomorph.image V

def sampleMap (T : E ≃L[ℝ] E) (V : Set E) (n : ℕ) : (Fin n → V) ≃ₜ (Fin n → (T '' V)) :=
  Homeomorph.piCongrRight fun _ => siteMap T V

def pullSelection (T : E ≃L[ℝ] E) (hl : 0<scale) (hheight : ∀ x∈V, L (T x)=scale*H x+β)
    (rule : Selection (T '' V) L d) : Selection V H d where
  cells n ω := rule.cells n (sampleMap T V n ω)
  decision n i := (rule.decision n i).preimage (sampleMap T V n).continuous.measurable
  size n ω i h := rule.size n (sampleMap T V n ω) i h
  lower n ω F sel := by
    obtain ⟨p,hp,hF⟩ := rule.lower n (sampleMap T V n ω) F sel
    refine ⟨pullPlane T scale β p,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      have h := hp _ (mem_range_self i)
      change p.eval (T (ω i)) ≤ L (T (ω i)) at h
      rw [pullPlane_eval]
      apply (div_le_iff₀ hl).mpr
      rw [hheight _ (ω i).property] at h
      change p.eval (T (ω i))-β ≤ H (ω i)*scale
      rw [mul_comm (H _)]
      linarith
    · intro j hj
      refine ⟨mem_range_self j,?_⟩
      have h := (hF j hj).2
      change p.eval (T (ω j))=L (T (ω j)) at h
      rw [pullPlane_eval]
      apply (div_eq_iff hl.ne').mpr
      rw [hheight _ (ω j).property] at h
      change p.eval (T (ω j))-β=H (ω j)*scale
      rw [mul_comm (H _)]
      linarith

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem region_image (T : E ≃L[ℝ] E) (ω : Fin n → V) (F : Finset (Fin n)) :
    T '' region ω F = region (sampleMap T V n ω) F := by
  classical
  change T.toLinearMap '' convexHull ℝ _ = convexHull ℝ _
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  simp only [sampledVertices,Finset.coe_image,mem_image]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,rfl⟩

theorem hits_eq (T : E ≃L[ℝ] E) (hl : 0<scale) (hheight : ∀ x∈V, L (T x)=scale*H x+β)
    (rule : Selection (T '' V) L d) (ω : Fin n → V) (v w : E) :
    hits ((pullSelection T hl hheight rule).cells n ω) (fun i => interior (region ω i)) (segment ℝ v w) =
    hits (rule.cells n (sampleMap T V n ω)) (fun i => interior (region (sampleMap T V n ω) i))
      (segment ℝ (T v) (T w)) := by
  classical
  ext i
  simp only [hits,Finset.mem_filter]
  apply and_congr_right
  intro _
  have hi : T '' interior (region ω i) = interior (region (sampleMap T V n ω) i) :=
    (T.toHomeomorph.image_interior _).trans (congrArg interior (region_image T ω i))
  have hs : T '' segment ℝ v w = segment ℝ (T v) (T w) := image_segment ℝ T.toAffineMap v w
  rw [← hi,← hs,← image_inter T.injective,Set.image_nonempty]

theorem expected_eq (T : E ≃L[ℝ] E) (hl : 0<scale) (hheight : ∀ x∈V, L (T x)=scale*H x+β)
    (rule : Selection (T '' V) L d) (ν : Measure V) [IsProbabilityMeasure ν]
    (μ : Measure (T '' V)) [IsProbabilityMeasure μ] (transport : MeasurePreserving (siteMap T V) ν μ)
    (v w : E) (n : ℕ) :
    (∫ ω, ((hits ((pullSelection T hl hheight rule).cells n ω)
      (fun i => interior (region ω i)) (segment ℝ v w)).card:ℝ) ∂sampleLaw ν n) =
    ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i))
      (segment ℝ (T v) (T w))).card:ℝ) ∂sampleLaw μ n := by
  have mp : MeasurePreserving (sampleMap T V n) (sampleLaw ν n) (sampleLaw μ n) :=
    measurePreserving_pi (fun _ : Fin n => ν) (fun _ => μ) (fun _ => transport)
  simp_rw [hits_eq T hl hheight rule]
  let count (z : Fin n → (T '' V)) : ℝ := ((hits (rule.cells n z) (fun i => interior (region z i)) (segment ℝ (T v) (T w))).card : ℝ)
  exact mp.integral_comp (sampleMap T V n).toMeasurableEquiv.measurableEmbedding count

end Transport

end Crossings.AxialSpheroid
