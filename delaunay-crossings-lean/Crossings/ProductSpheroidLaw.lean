-- Fixed interior queries on one prolate hypersurface.
import Crossings.ProductSpheroidGeometry
import Crossings.ProductWalkLaw

noncomputable section

namespace Crossings.ProductSpheroidGeometry

open Set Metric MeasureTheory Crossings.Secant Crossings.ProductWalkLaw
open Crossings.SliceWindowTheorem Crossings.AxialSpheroidTheorem

theorem law (a : ℕ) : Law (a+1) (V a) := by
  have first := corollary_4_3 a (κ:=1/2) (by norm_num) (by norm_num)
  obtain ⟨_,_,_,_,_,first⟩ := first
  refine ⟨(first 1 2 zero_lt_one (by norm_num)).1,?_⟩
  intro u v inside
  obtain ⟨κ,hκ,margin⟩ := margin inside
  obtain ⟨c,hc,C,hC,N,bounds⟩ := corollary_4_3 a hκ.1 hκ.2
  refine ⟨c/2,by positivity,C,hC,N,?_⟩
  intro rule n hn cover
  obtain ⟨low,up⟩ := (bounds 1 2 zero_lt_one (by norm_num)).2 rule n hn cover u v margin
  change c*(1+(n:ℝ)*(|v 0-u 0|/2)) ≤ cost (a+1) rule n u v at low
  change cost (a+1) rule n u v ≤ C*(1+(n:ℝ)*(|v 0-u 0|/2)) at up
  change c/2*(1+(n:ℝ)*|v 0-u 0|) ≤ _ ∧ _ ≤ C*(1+(n:ℝ)*|v 0-u 0|)
  have nonneg : 0≤C*(n:ℝ)*|v 0-u 0| := by positivity
  constructor <;> nlinarith

end Crossings.ProductSpheroidGeometry
