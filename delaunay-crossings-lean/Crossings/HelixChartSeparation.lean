-- The three compact helical arcs have disjoint images even when their phases differ.
import Crossings.HelicalAngularCharts

noncomputable section
namespace Crossings.HelixChartSeparation
open Set Real HelicalAngularCharts

theorem pairwise {T : ℝ} (hT : T<1/4) :
    Pairwise (fun i j : Fin 3 => Disjoint (helix i '' Icc (-T) (T+T))
      (helix j '' Icc (-T) (T+T))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  have z := congrArg (fun p : CircleGeometry.Space => p 2) eq
  change (base j).2+v=(base i).2+u at z
  have root : (1:ℝ)<√2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  have lo := hu.1
  have hi := hu.2
  have lo' := hv.1
  have hi' := hv.2
  fin_cases i <;> fin_cases j <;> first | exact hij rfl | (norm_num [base] at z; linarith)

end Crossings.HelixChartSeparation
