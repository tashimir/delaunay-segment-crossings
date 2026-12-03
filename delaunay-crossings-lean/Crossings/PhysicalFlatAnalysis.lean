-- The marked flat sphere contact gives a regularity test on the open domain of distinct sites, positive radius and a valid unit tangent direction.
import Crossings.PhysicalResidual
import Crossings.GlobalIncidenceFieldsPolarization
import Crossings.FlatJetContinuity
import Crossings.IncidenceFamilyJetsFlat

noncomputable section
namespace Crossings.PhysicalFlatAnalysis

open Set Function Secant SmoothEmbeddingSpace PhysicalResidual FlatContactPhysical
  GlobalIncidenceFieldsFlat GlobalIncidenceFieldsPolarization
open scoped Topology ContDiff

variable {ι X : Type*} [TopologicalSpace X]
variable {δ k : ℕ} (C : ι → OpenPartialHomeomorph (Site (δ+1)) X)

def flat (i : Flat ι δ k) : FlatAnalysis C i := by
  obtain ⟨r,a,idx,j⟩ := i
  refine { values := ?_, derivatives := ?_,
           variation := fun t => variation t.1 a idx (direction j) t.2,
           fields := ?_, realizes := ?_, along := ?_ }
  · intro m z h
    exact (FlatJetContinuity.flat_joint Subtype.val continuous_subtype_val a idx j m z h.1.1 h.2.1).value
  · intro m z h
    exact (FlatJetContinuity.flat_joint Subtype.val continuous_subtype_val a idx j m z h.1.1 h.2.1).derivative
  · intro m z h _ Y
    apply variation_cont_of_translates m Y a idx (direction j) z h.1.1
    intro t
    exact (FlatJetContinuity.flat_joint (fun p : Embeddings C (Site (k+1)) => translate Y t p.val)
      ((translate_continuous Y t).comp continuous_subtype_val) a idx j m z h.1.1 h.2.1).value
  · intro m z h eq
    exact flat_surjective m a idx (direction j) z h.1.1 (m.property.1.injective.comp h.1.2)
      h.2.2 (unit_direction j _) eq
  · intro m N Y t p eq z h _
    obtain ⟨S,D⟩ := IncidenceFamilyJetsFlat.along a idx j m.val Y t z h.1.1 h.2.1
    rw [←eq] at D
    exact ⟨S,D⟩

end Crossings.PhysicalFlatAnalysis
