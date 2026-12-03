-- The exact cubic-root excess for the explicit pair of analytic circles in three-space.
import Crossings.ExactFamilyConclusion
import Crossings.AnalyticLinkGridRealization
import Crossings.AnalyticLinkBandCount

noncomputable section
namespace Crossings.AnalyticLinkTheorem
open Set Filter Metric MeasureTheory Real CircleGeometry AnalyticLinkProjection
open AnalyticLinkEmbedding AnalyticLinkSampling AnalyticLinkBandCount Topology

theorem corollary_5_3 :
    (∀ i : Bool, IsClosedEmbedding (circle i) ∧ (∀ u, AnalyticAt ℝ (curve i) u ∧ deriv (curve i) u≠0) ∧
      sampling (range (circle i))=ENNReal.ofReal (length i/total)) ∧
    Disjoint (range (circle true)) (range (circle false)) ∧
    (∃ u v : Space, ∃ ρ>0, closure (ball u ρ)⊆interior (convexHull ℝ link) ∧
      closure (ball v ρ)⊆interior (convexHull ℝ link) ∧ Disjoint (closure (ball u ρ)) (closure (ball v ρ)) ∧
      ExactFamilyConclusion.Counts link sampling u v ρ) := by
  refine ⟨fun i => ⟨closed_embedding i,fun x => ⟨analytic_curve i x,velocity_ne_zero i x⟩,
    by rw [range_circle]; exact component_mass i⟩,?_,?_⟩
  · rw [range_circle,range_circle]
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    exact separate a b h.symm
  · obtain ⟨u,v,ρ,hr,hu,hv,hsep,T,hT,b,hb,D,L,c₂,c₃,hd,hl,cs,room,geom⟩ :=
      AnalyticLinkGridRealization.realized_grid
    obtain ⟨b',pb,c,pc,tail,ae⟩ := shifted_tail hT hb room hd hl cs
      (fun _ x => CurveSimultaneousPhysical.commonCells x u v ρ) geom
    exact ⟨u,v,ρ,hr,hu,hv,hsep,ExactFamilyConclusion.counts sampling measurable_link support hr pb pc tail ae⟩

end Crossings.AnalyticLinkTheorem
