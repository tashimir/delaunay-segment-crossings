-- Density of the residual class of smooth embeddings.
import Crossings.SoCG.GEN
import Crossings.SoCG.CoherentSelection
import Mathlib.Topology.Baire.Lemmas

noncomputable section
namespace Crossings.SoCG.GenericityBaire
open Set Filter MeasureTheory
open Crossings.Secant (Site)
open Crossings.GenericManifoldTheorem (SmoothEmbedding)
open scoped Topology ContDiff Manifold

variable {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X] [BaireSpace (SmoothEmbedding δ d X)]

theorem embedding_in_every_open (hδ : 1≤δ) (hδd : δ<d) (U : Set (SmoothEmbedding δ d X))
    (op : IsOpen U) (ne : U.Nonempty) : ∃ p∈U, ∀ᵐ q : Site d × Site d ∂(volume.prod volume),
    q.1 ∈ interior (convexHull ℝ (range p.f)) → q.2 ∈ interior (convexHull ℝ (range p.f)) →
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ rule : RegularTheorem.Selection (range p.f) d, ∀ n ≥ N,
      RegularTheorem.expected rule (SurfaceCounts.surfaceLaw (range p.f) δ) n q.1 q.2 ≤
       C*(1+dist q.1 q.2*(n:ℝ)^(1/(δ:ℝ))) := by
  obtain ⟨S,_,dense,property⟩ := eventually_residual.mp (abstract_generic_uniform hδ hδd ne.choose)
  obtain ⟨p,inU,inS⟩ := dense.inter_open_nonempty U op ne
  exact ⟨p,inU,property p inS⟩

theorem coherent_embedding_in_every_open (hδ : 1≤δ) (hδd : δ<d)
    (U : Set (SmoothEmbedding δ d X)) (op : IsOpen U) (ne : U.Nonempty) :
    ∃ p∈U, ∀ᵐ q : Site d × Site d ∂(volume.prod volume),
      q.1 ∈ interior (convexHull ℝ (range p.f)) → q.2 ∈ interior (convexHull ℝ (range p.f)) →
      ∃ C > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N,
        RegularTheorem.expected (CoherentSelection.rule (range p.f) (d:=d) (by simp [Site]))
          (SurfaceCounts.surfaceLaw (range p.f) δ) n q.1 q.2 ≤
          C*(1+dist q.1 q.2*(n:ℝ)^(1/(δ:ℝ))) := by
  obtain ⟨p,inU,qualified⟩ := embedding_in_every_open hδ hδd U op ne
  refine ⟨p,inU,?_⟩
  filter_upwards [qualified] with q bound ha hb
  obtain ⟨C,pos,N,uniform⟩ := bound ha hb
  exact ⟨C,pos,N,uniform _⟩

#print axioms embedding_in_every_open
#print axioms coherent_embedding_in_every_open
end Crossings.SoCG.GenericityBaire
