-- Used in tetrahedra at fourth-order contacts on smooth curves and analytic links.
import Crossings.ExactFamilyGridRealization
import Crossings.ExactFamilyConclusion

noncomputable section
namespace Crossings.ExactFamilyTheorem
open Set Filter Metric MeasureTheory CircleGeometry ExactFamilyCharts ExactFamilyGridWindows CurveArcSampling
open CurveMeasuredGrid ExactFamilyConclusion
open scoped ContDiff

def Density (g : Charts) (μ : Measure Space) (total m M : ℝ) : Prop :=
  OnArc μ g.front 0 g.T₀ total m M ∧ ∀ p, OnArc μ (g.rear p) 0 g.T₀ total m M

theorem proposition_D_2 {g : Charts} (h : Hyp g)
    (regular_rear : ∀ p t, t∈g.T → deriv (g.rear p) t≠0) :
    ∃ u v : Space, ∃ ρ>0, closure (ball u ρ)⊆interior (convexHull ℝ g.Γ) ∧
      closure (ball v ρ)⊆interior (convexHull ℝ g.Γ) ∧ Disjoint (closure (ball u ρ)) (closure (ball v ρ)) ∧
      ∀ (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ], μ g.Γᶜ=0 →
      ∀ total m M : ℝ, 0<total → 0<m → m≤M → Density g μ total m M → Counts g.Γ μ u v ρ := by
  obtain ⟨p,a,u,v,ρ,hρ,hu,hv,apart,T,hT,b,hb,D,L,c₂,c₃,hd,hl,cs,room,real⟩ :=
    ExactFamilyGridRealization.realized_grid h
  refine ⟨u,v,ρ,hρ,hu,hv,apart,?_⟩
  intro μ _ _ supp total m M totalpos mp mM density
  let F := arc g p
  have su (i : Fin 3) (t : ℝ) (ht : t∈g.T) : ContDiffAt ℝ ∞ (F i) t := by
    fin_cases i
    · exact h.front_smooth t (h.chart_ext (h.time_chart ht))
    · exact h.rear_smooth p t (h.time_chart ht)
    · exact h.rear_smooth (!p) t (h.time_chart ht)
  have vv (i : Fin 3) (t : ℝ) (ht : t∈g.T) : deriv (F i) t≠0 := by
    fin_cases i
    · exact h.velocity t ht
    · exact regular_rear p t ht
    · exact regular_rear (!p) t ht
  have cs' (i : Fin 3) : ContinuousOn (deriv (F i)) g.T := fun t ht =>
    (((su i t ht).derivWithin (by simp : ∞+1≤(∞:ℕ∞ω))).continuousAt).continuousWithinAt
  have on (i : Fin 3) : OnArc μ (F i) 0 g.T₀ total m M := by
    fin_cases i
    · exact density.1
    · exact density.2 p
    · exact density.2 (!p)
  obtain ⟨l,pl,H,_,bounds⟩ := three_arcs μ F h.Tpos.le totalpos mp (mp.trans_le mM) cs' vv on
  obtain ⟨inj,sep⟩ := separated h p
  obtain ⟨q,pq,c,pc,tail,ae⟩ := ExactFamilyRates.tail μ g.T F
    (fun i t ht => (su i t ht).continuousAt.continuousWithinAt) inj sep bounds pl
    hT hb room hd hl cs (fun _ x => CurveSimultaneousPhysical.commonCells x u v ρ) (real μ supp)
  exact counts μ h.compact.isClosed.measurableSet supp hρ pq pc tail ae

end Crossings.ExactFamilyTheorem
