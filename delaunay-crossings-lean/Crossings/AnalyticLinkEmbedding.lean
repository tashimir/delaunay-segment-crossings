-- The two stereographic parametrizations descend to embedded circles.
import Crossings.AnalyticLinkCircles
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace Crossings.AnalyticLinkEmbedding

open Set Real Function CircleGeometry AnalyticLinkHeights AnalyticLinkStereography AnalyticLinkProjection
open AnalyticLinkCircles Topology

def curve (front : Bool) : ℝ → Space := if front then beta else rho

def recover (front : Bool) (y : Space) : ℝ × ℝ :=
  let p := inverse y
  if front then (p.1/a,p.2.1/a)
  else ((p.1+3*p.2.1)/(5*a/2),(p.2.1-3*p.1)/(5*a/2))

theorem recover_curve (f : Bool) (u : ℝ) : recover f (curve f u)=(cos u,sin u) := by
  cases f
  · simp only [curve,Bool.false_eq_true,ite_false,rho,recover,
      inverse_project _ (unit_rear u) (by linarith [(XY_off_pole u).2])]
    dsimp [Y]
    ext <;> field_simp [axes.1.ne'] <;> ring
  · simp only [curve,ite_true,beta,recover,
      inverse_project _ (unit_front u) (by linarith [(XY_off_pole u).1])]
    dsimp [X]
    ext <;> field_simp [axes.1.ne']

theorem periodic_curve (f : Bool) : Periodic (curve f) (2*π) := by
  intro u
  have h : 2*(u+2*π)=(2*u+2*π)+2*π := by ring
  cases f <;> simp [curve,beta,rho,X,Y,h,sin_add_two_pi,cos_add_two_pi]

def circle (f : Bool) : Real.Angle → Space := (periodic_curve f).lift

@[simp] theorem circle_coe (f : Bool) (u : ℝ) : circle f u=curve f u := rfl

theorem analytic_curve (f : Bool) (u : ℝ) : AnalyticAt ℝ (curve f) u := by
  cases f
  · exact analyticAt_rho u
  · exact analyticAt_beta u

theorem continuous_circle (f : Bool) : Continuous (circle f) :=
  (continuous_iff_continuousAt.mpr (fun u => (analytic_curve f u).continuousAt)).quotient_liftOn' _

theorem circle_injective (f : Bool) : Injective (circle f) := by
  intro x y
  induction x using Real.Angle.induction_on with | _ x =>
    induction y using Real.Angle.induction_on with | _ y =>
      intro eq
      have h := congrArg (recover f) eq
      simp only [circle_coe,recover_curve] at h
      exact Real.Angle.cos_sin_inj (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem closed_embedding (f : Bool) : IsClosedEmbedding (circle f) := by
  let : Fact (0<(2*π : ℝ)) := ⟨by positivity⟩
  let : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*π : ℝ)))
  exact (continuous_circle f).isClosedEmbedding (circle_injective f)

theorem range_circle (f : Bool) : range (circle f)=range (curve f) := by
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    induction u using Real.Angle.induction_on with
    | _ u => exact ⟨u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(u:Real.Angle),rfl⟩

private theorem derivative_recover (f : Bool) (y : Space) : DifferentiableAt ℝ (recover f) y := by
  let g (x : Space) := 2*x 0/(1+‖x‖^2)
  let h (x : Space) := 2*x 1/(1+‖x‖^2)
  have cv (j : Fin 3) : AnalyticAt ℝ (fun x : Space => x j) y :=
    (EuclideanSpace.proj (𝕜:=ℝ) j).analyticAt y
  have den : AnalyticAt ℝ (fun x : Space => 1+‖x‖^2) y := by
    simp_rw [norm_three]
    exact analyticAt_const.add (((cv 0).pow 2).add ((cv 1).pow 2) |>.add ((cv 2).pow 2))
  have component (j : Fin 3) : AnalyticAt ℝ (fun x : Space => 2*x j/(1+‖x‖^2)) y :=
    (analyticAt_const.mul (cv j)).div den (show 1+‖y‖^2≠0 by positivity)
  have dg : AnalyticAt ℝ g y := component 0
  have dh : AnalyticAt ℝ h y := component 1
  have ha := axes.1
  have nonzero : 5*a/2≠0 := by positivity
  cases f
  · change DifferentiableAt ℝ (fun z : Space => ((g z+3*h z)/(5*a/2),(h z-3*g z)/(5*a/2))) y
    exact (((dg.add (analyticAt_const.mul dh)).div analyticAt_const nonzero).prod
      ((dh.sub (analyticAt_const.mul dg)).div analyticAt_const nonzero)).differentiableAt
  · change DifferentiableAt ℝ (fun z : Space => (g z/a,h z/a)) y
    exact ((dg.div analyticAt_const ha.ne').prod (dh.div analyticAt_const ha.ne')).differentiableAt

theorem velocity_ne_zero (f : Bool) (u : ℝ) : deriv (curve f) u≠0 := by
  intro h
  have d := (derivative_recover f (curve f u)).hasFDerivAt.comp_hasDerivAt u (analytic_curve f u).differentiableAt.hasDerivAt
  rw [h,map_zero] at d
  have eq : recover f ∘ curve f = fun t => (cos t,sin t) := funext (recover_curve f)
  rw [eq] at d
  have same := d.unique (HasDerivAt.prodMk (hasDerivAt_cos u) (hasDerivAt_sin u))
  have c : (0:ℝ)=cos u := congrArg Prod.snd same
  have s : (0:ℝ)= -sin u := congrArg Prod.fst same
  nlinarith [sin_sq_add_cos_sq u]

theorem speed_bounds (f : Bool) {K : Set ℝ} (compact : IsCompact K) (nonempty : K.Nonempty) :
    ∃ lo hi : ℝ, 0<lo ∧ ∀ u∈K, lo≤‖deriv (curve f) u‖ ∧ ‖deriv (curve f) u‖≤hi := by
  have sm : ContDiff ℝ 1 (curve f) := contDiff_iff_contDiffAt.mpr
    (fun x => (analytic_curve f x).contDiffAt)
  have c := sm.continuous_deriv_one.norm.continuousOn (s:=K)
  obtain ⟨i,_,lo⟩ := compact.exists_isMinOn nonempty c
  obtain ⟨j,_,hi⟩ := compact.exists_isMaxOn nonempty c
  exact ⟨_,_,norm_pos_iff.mpr (velocity_ne_zero f i),fun u hu => ⟨lo hu,hi hu⟩⟩

end Crossings.AnalyticLinkEmbedding
