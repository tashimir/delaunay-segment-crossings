-- A periodic space curve given by its cylindrical radius and height is a smoothly parametrized embedded circle whenever its radius stays positive.
import Crossings.AnalyticLinkEmbedding

noncomputable section
namespace Crossings.SmoothAngularGraph
open Set Function Real CircleGeometry AnalyticLinkStereography
open Topology
open scoped ContDiff

def graph (r z : ℝ → ℝ) (t : ℝ) : Space := vec (r t*cos t) (r t*sin t) (z t)

theorem smooth {r z : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (graph r z) := by
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have cg : ContDiff ℝ ∞ (fun t => ![r t*cos t,r t*sin t,z t]) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact hr.mul contDiff_cos
    · exact hr.mul contDiff_sin
    · exact hz
  exact A.toContinuousLinearMap.contDiff.comp cg

theorem regular {r z : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hz : ContDiff ℝ ∞ z)
    (pos : ∀ t, 0<r t) (t : ℝ) : deriv (graph r z) t≠0 := by
  intro eq
  have df := ((smooth hr hz).differentiable (by simp)).differentiableAt (x:=t) |>.hasDerivAt
  rw [eq] at df
  have dx := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).hasFDerivAt.comp_hasDerivAt t df
  have dy := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 3)).hasFDerivAt.comp_hasDerivAt t df
  rw [map_zero] at dx dy
  change HasDerivAt (fun t => r t*cos t) 0 t at dx
  change HasDerivAt (fun t => r t*sin t) 0 t at dy
  have dr := (hr.differentiable (by simp)).differentiableAt (x:=t) |>.hasDerivAt
  have x := dx.unique (dr.mul (hasDerivAt_cos t))
  have y := dy.unique (dr.mul (hasDerivAt_sin t))
  apply (pos t).ne'
  linear_combination sin t * x - cos t * y - r t*(sin_sq_add_cos_sq t)

theorem periodic {r z : ℝ → ℝ} (pr : Periodic r (2*π)) (pz : Periodic z (2*π)) :
    Periodic (graph r z) (2*π) := by intro t; simp [graph,pr t,pz t]

theorem circle {r z : ℝ → ℝ} (pr : Periodic r (2*π)) (pz : Periodic z (2*π))
    (hr : ContDiff ℝ ∞ r) (hz : ContDiff ℝ ∞ z) (pos : ∀ t, 0<r t) :
    IsClosedEmbedding ((periodic pr pz).lift : Real.Angle → Space) := by
  let : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩
  let : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*π : ℝ)))
  have ct : Continuous ((periodic pr pz).lift : Real.Angle → Space) :=
    (smooth hr hz).continuous.quotient_liftOn' _
  apply ct.isClosedEmbedding
  intro a b
  induction a using Real.Angle.induction_on with | _ a =>
    induction b using Real.Angle.induction_on with | _ b =>
      intro h
      have x := congrArg (fun v : Space => v 0) h
      have y := congrArg (fun v : Space => v 1) h
      change r a*cos a=r b*cos b at x
      change r a*sin a=r b*sin b at y
      have sq : r a^2=r b^2 := by
        linear_combination (r a*cos a+r b*cos b)*x + (r a*sin a+r b*sin b)*y -
          r a^2*(sin_sq_add_cos_sq a)+r b^2*(sin_sq_add_cos_sq b)
      have eq := (sq_eq_sq₀ (pos a).le (pos b).le).mp sq
      rw [←eq] at x y
      exact Real.Angle.cos_sin_inj (mul_left_cancel₀ (pos a).ne' x) (mul_left_cancel₀ (pos a).ne' y)

end Crossings.SmoothAngularGraph
