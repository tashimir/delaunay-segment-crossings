-- The contact triangle of the physical two-circle link lies inside its convex hull.
import Crossings.AnalyticLinkTilt

noncomputable section
namespace Crossings.AnalyticLinkContactTriangle
open Set Filter CircleGeometry AnalyticLinkStereography AnalyticLinkProjection AnalyticLinkContactFamily
open AnalyticLinkHeights AnalyticLinkCircles AnalyticLinkExterior AnalyticLinkArcCharts AnalyticLinkTilt
open scoped Topology ContDiff InnerProductSpace

theorem contact_triangle {t : ℝ} (ht : t∈phases) :
    intrinsicInterior ℝ (convexHull ℝ ({beta t,rho t,rho (t+phase)}:Set Space)) ⊆
      interior (convexHull ℝ link) := by
  let b' := fun u => rho (u+phase)
  have hd (u : ℝ) (hu : u∈phases) : rho u≠beta u ∧ b' u≠beta u ∧ rho u≠b' u ∧
      iteratedDeriv 1 beta u≠0 :=
    ⟨(separate u u).symm,(separate u _).symm,arc_points_ne hu (by decide : (1:Fin 3)≠2),
      by simpa only [iteratedDeriv_one,AnalyticLinkEmbedding.curve,ite_true] using AnalyticLinkEmbedding.velocity_ne_zero true u⟩
  obtain ⟨_,_,_,_,_,split⟩ := lemma_D1 isOpen_univ convex_univ (show (0:ℝ)<1 by norm_num)
    (subset_univ _) (fun u hu => (sphere_contDiffAt hu).1.differentiableAt (by simp) |>.differentiableWithinAt)
    (fun u hu => (sphere_contDiffAt hu).2.differentiableAt (by simp) |>.differentiableWithinAt)
    (exact_arc 0) (exact_arc 1) (exact_arc 2) (Γ:=link)
    (fun u _ => Or.inl ⟨u,rfl⟩) (fun u _ => Or.inr ⟨u,rfl⟩)
    (fun u _ => Or.inr ⟨u+phase,rfl⟩) hd
  exact (split t ht).2.2

end Crossings.AnalyticLinkContactTriangle
