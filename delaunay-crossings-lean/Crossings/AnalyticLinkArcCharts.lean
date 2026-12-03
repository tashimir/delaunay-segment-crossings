-- Injective arclength charts for the three separated marked arcs.
import Crossings.AnalyticLinkExterior

noncomputable section
namespace Crossings.AnalyticLinkArcCharts

open Set Function Real CircleGeometry AnalyticLinkHeights AnalyticLinkStereography AnalyticLinkProjection
open AnalyticLinkCircles AnalyticLinkEmbedding AnalyticLinkExterior

def left : ℝ := -(1/10)
def right : ℝ := 11/10
def window : Set ℝ := Icc left right
def fundamental : Set ℝ := Ico left (left+2*π)
def branch : Fin 3 → Bool := ![true,false,false]
def offset : Fin 3 → ℝ := ![0,0,phase]

theorem param (i : Fin 3) (u : ℝ) : arcPoint i u=curve (branch i) (u+offset i) := by
  fin_cases i <;> simp [arcPoint,branch,offset,curve]

theorem large_pi : (3:ℝ)<π := by
  have h := Real.sin_lt (show 0<π/6 by linarith [pi_pos])
  rw [sin_pi_div_six] at h
  linarith

theorem phase_bounds : π<phase ∧ phase<3/2*π := by
  unfold phase
  constructor
  · linarith [arctan_pos.mpr (show (0:ℝ)<3/4 by norm_num)]
  · linarith [arctan_lt_pi_div_two (3/4)]

theorem translated_subset (i : Fin 3) : Icc (left+offset i) (right+offset i)⊆fundamental := by
  intro x hx
  have off : 0≤offset i ∧ offset i<3/2*π := by
    fin_cases i
    · exact ⟨le_rfl,by change 0<3/2*π; positivity⟩
    · exact ⟨le_rfl,by change 0<3/2*π; positivity⟩
    · exact ⟨by change 0≤phase; linarith [phase_bounds.1,pi_pos],phase_bounds.2⟩
  obtain ⟨h1,h2⟩ := hx
  change left≤x ∧ x<left+2*π
  dsimp [left,right] at *
  constructor <;> linarith [large_pi]

theorem fundamental_inj (f : Bool) : InjOn (curve f) fundamental := by
  intro u hu v hv eq
  have ag := circle_injective f (a₁:=(u : Angle)) (a₂:=(v : Angle)) eq
  let : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩
  let F := AddCircle.equivIco (2*π:ℝ) left
  have same := congrArg F ag
  change AddCircle.equivIco (2*π:ℝ) left (u : AddCircle (2*π:ℝ))=
    AddCircle.equivIco (2*π:ℝ) left (v : AddCircle (2*π:ℝ)) at same
  rw [AddCircle.equivIco_coe_eq hu,AddCircle.equivIco_coe_eq hv] at same
  exact congrArg Subtype.val same

theorem in_fundamental (i : Fin 3) {u : ℝ} (hu : u∈window) : u+offset i ∈ fundamental :=
  translated_subset i ⟨by linarith [hu.1],by linarith [hu.2]⟩

theorem injective_chart (i : Fin 3) : InjOn (arcPoint i) window := by
  intro u hu v hv eq
  rw [param,param] at eq
  exact add_right_cancel (fundamental_inj (branch i) (in_fundamental i hu) (in_fundamental i hv) eq)

private theorem rear_apart {u v : ℝ} (hu : u∈window) (hv : v∈window) : rho u≠rho (v+phase) := by
  intro hyp
  have h1 : u∈fundamental := by simpa [offset] using in_fundamental 1 hu
  have h2 : v+phase∈fundamental := in_fundamental 2 hv
  have eq := fundamental_inj false h1 h2 hyp
  have up := hu.2
  have lo := hv.1
  dsimp [right,left] at up lo
  linarith [large_pi,phase_bounds.1]

theorem disjoint_charts : Pairwise fun i j : Fin 3 =>
    Disjoint (arcPoint i '' window) (arcPoint j '' window) := by
  intro i j dij
  apply disjoint_left.mpr
  rintro p ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  fin_cases i <;> fin_cases j
  all_goals first | exact dij rfl | exact separate _ _ eq | exact separate _ _ eq.symm |
    exact rear_apart hu hv eq.symm | exact rear_apart hv hu eq

end Crossings.AnalyticLinkArcCharts
