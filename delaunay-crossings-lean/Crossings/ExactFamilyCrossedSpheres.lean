-- The same positive-width band and the same fixed endpoint balls apply to every sufficiently small exact-family tetrahedron and its guarded sphere.
import Crossings.ExactFamilyChartsGeometry

noncomputable section
namespace Crossings.ExactFamilyCharts
open Set Filter Metric CircleGeometry CurveSimultaneousTiltRoot CurveSimultaneousIncidence
open SphereSupport ExactFamilyEnclosure
open scoped Topology

variable {g : Charts}

theorem Hyp.crossed_spheres (h : Hyp g) :
    ∃ p : Bool, ∃ U V : Space, ∃ ρ>0, ∃ lo>(0:ℝ), ∃ hi>lo, hi<g.T₀ ∧
      closure (ball U ρ) ⊆ interior (convexHull ℝ g.Γ) ∧
      closure (ball V ρ) ⊆ interior (convexHull ℝ g.Γ) ∧ Disjoint (closure (ball U ρ)) (closure (ball V ρ)) ∧
      ∃ ξ₁>0, ∃ ξ₂>ξ₁, ∃ D>0, ∃ w₀>0, ∀ t∈Icc lo hi, ∀ e∈Icc (1:ℝ) 2, ∀ w∈Ioo (0:ℝ) w₀,
      ∀ F∈Icc ξ₁ ξ₂, ∀ G∈Icc ξ₁ ξ₂, F<G →
        let f := t+F*w^2
        let b := t+G*w^2
        let tet : Fin 4 → Space := ![g.rear p t,g.rear (!p) (t+e*w^3),g.front f,g.front b]
        AffineIndependent ℝ tet ∧
          (∀ x∈ball U ρ, ∀ y∈ball V ρ, (openSegment ℝ x y ∩ interior (convexHull ℝ (range tet))).Nonempty) ∧
          ∃ k∈Ioo 0 e, ∃ R>(0:ℝ),
            let o := SphereSupport.center (tiltedPlane (g.H p) g.Φ t e F w k)
            ({g.rear p t,g.rear (!p) (t+e*w^3),g.front f,g.front b}:Set Space)⊆sphere o R ∧
            g.Γ ∩ closedBall o R ⊆ allowed (g.H p) t D (w^3) f b := by
  obtain ⟨p,balls,loc⟩ := h.localized_and_balls
  obtain ⟨U,V,ρ,hρ,η,hη,inU,inV,dis,crossing⟩ := balls
  let l := min g.T₀ η/4
  have hl : 0<l := div_pos (lt_min h.Tpos hη) (by norm_num)
  have ht : 2*l<g.T₀ := by dsimp only [l]; linarith [min_le_left g.T₀ η,h.Tpos]
  have he : 2*l<η := by dsimp only [l]; linarith [min_le_right g.T₀ η,hη]
  let K := Icc l (2*l)
  have lk : K.Nonempty := nonempty_Icc.mpr (by linarith)
  have sT : K⊆interior g.T := by
    rw [Charts.T,interior_Icc]
    intro t ht'
    exact ⟨hl.trans_le ht'.1,ht'.2.trans_lt ht⟩
  have sb : K⊆interior (ball (0:ℝ) η) := by
    rw [isOpen_ball.interior_eq]
    intro t ht'
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (hl.trans_le ht'.1)]
    exact ht'.2.trans_lt he
  obtain ⟨ξ₁,x1,ξ₂,x2,D,hD,w₀,hw₀,locus⟩ := loc isCompact_Icc lk sT
  obtain ⟨w',hw',inner⟩ := window_inside (show IsCompact K from isCompact_Icc) sb (x1.trans x2)
  refine ⟨p,U,V,ρ,hρ,l,hl,2*l,by linarith,ht,inU,inV,dis,ξ₁,x1,ξ₂,x2,D,hD,min w₀ w',lt_min hw₀ hw',?_⟩
  intro t ht' e he' w hw F hF G hG fg
  obtain ⟨full,witness⟩ := locus t ht' e he' w ⟨hw.1,hw.2.trans_le (min_le_left ..)⟩ F hF G hG fg
  have around := inner t ht' w ⟨hw.1,hw.2.trans_le (min_le_right ..)⟩
  have ha : t∈ball (0:ℝ) η := interior_subset (sb ht')
  have hb := around.1 e ⟨(by linarith [he'.1]),he'.2⟩
  have hf := around.2 F ⟨x1.le.trans hF.1,hF.2⟩
  have hg := around.2 G ⟨x1.le.trans hG.1,hG.2⟩
  exact ⟨full,crossing t ha _ hb _ hf _ hg full,witness⟩

end Crossings.ExactFamilyCharts
