-- Real-analytic parametrizations and continuity of the physical power factor.
import Crossings.AnalyticLinkProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

noncomputable section
namespace Crossings.AnalyticLinkCircles

open Set Function Real CircleGeometry AnalyticLinkHeights AnalyticLinkStereography AnalyticLinkProjection
open scoped Topology

theorem analyticAt_beta (u : ℝ) : AnalyticAt ℝ beta u := by
  apply (analyticAt_project (p:=X u) (XY_off_pole u).1.ne').comp
  show AnalyticAt ℝ X u
  unfold X
  fun_prop

theorem analyticAt_rho (u : ℝ) : AnalyticAt ℝ rho u := by
  apply (analyticAt_project (p:=Y u) (XY_off_pole u).2.ne').comp
  show AnalyticAt ℝ Y u
  unfold Y
  fun_prop

theorem continuous_beta : Continuous beta := continuous_iff_continuousAt.mpr fun u => (analyticAt_beta u).continuousAt

theorem continuous_rho : Continuous rho := continuous_iff_continuousAt.mpr fun u => (analyticAt_rho u).continuousAt

theorem continuousAt_weight (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (p : Space) :
    ContinuousAt (fun q : ℝ × Space => weight q.1 q.2) (t,p) := by
  have A : ContinuousAt (fun q : ℝ × Space => 1+‖q.2‖^2) (t,p) := by fun_prop
  have B : ContinuousAt (fun q : ℝ × Space => 3+cos (2*q.1)/b) (t,p) := by fun_prop
  exact A.div B (pole_positive ht).ne'

end Crossings.AnalyticLinkCircles
