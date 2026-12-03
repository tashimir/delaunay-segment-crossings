-- The three sphere and plane incidences give regularity tests on the open domains of distinct marked sites.
import Crossings.PhysicalResidual
import Crossings.GlobalIncidenceFieldsPlane
import Crossings.IncidenceFamilyJetsPlane

noncomputable section
namespace Crossings.PhysicalNonflatAnalysis

open Set Function Secant SmoothEmbeddingSpace PhysicalResidual GlobalIncidenceFields
  GlobalIncidenceFieldsContinuity GlobalIncidenceFieldsPlane
open scoped Topology ContDiff

variable {ι X : Type*} [TopologicalSpace X]
variable {δ k : ℕ} (C : ι → OpenPartialHomeomorph (Site (δ+1)) X)

def two (i : Two ι δ k) : TwoAnalysis C i := by
  obtain ⟨r,a,b⟩ := i
  refine { values := ?_, derivatives := ?_,
           variation := fun t => twoVariation t.1 a b t.2,
           fields := ?_, realizes := ?_, along := ?_ }
  · intro m z h
    exact (two_joint Subtype.val continuous_subtype_val a b m z
      (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j))).value
  · intro m z h
    exact (two_joint Subtype.val continuous_subtype_val a b m z
      (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j))).derivative
  · intro m z h _ Y
    exact two_variation_cont a b Y m z (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j))
  · intro m z h eq
    refine two_surjective m a b z (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j)) ?_ eq
    intro u v same
    apply h.2
    apply m.property.1.injective
    cases u <;> cases v <;> exact same
  · intro m N Y t p eq z h _
    obtain ⟨S,D⟩ := IncidenceFamilyJetsTwo.along a b m.val Y t z
      (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j))
    rw [←eq] at D
    exact ⟨S,D⟩

def high (dim : δ+1<k+1) (i : High ι δ k) : HighAnalysis C i := by
  obtain ⟨r,a,j⟩ := i
  let T := SubcriticalSecantsCharts.chart j
  obtain ⟨sc,sn,sr,sh⟩ := IncidenceFamilyJetsPlane.chart_parameters_smooth j
  refine { values := ?_, derivatives := ?_,
           variation := fun t => superVariation t.1 a T t.2,
           fields := ?_, realizes := ?_, along := ?_ }
  · intro m z h
    exact (super_joint Subtype.val continuous_subtype_val a T sc sr sn sh m z h.1).value
  · intro m z h
    exact (super_joint Subtype.val continuous_subtype_val a T sc sr sn sh m z h.1).derivative
  · intro m z h _ Y
    exact super_variation_cont a T sc.continuous sn.continuous Y m z h.1
  · intro m z h eq
    exact super_surjective m a T z h.1 (m.property.1.injective.comp h.2) (super_normal_ne j z.2)
      dim r.property eq
  · intro m N Y t p eq z h _
    obtain ⟨S,D⟩ := IncidenceFamilyJetsPlane.supercriticalAlong a j m.val Y t z h.1
    rw [←eq] at D
    exact ⟨S,D⟩

def plane (i : Plane ι δ k) : PlaneAnalysis C i := by
  obtain ⟨r,a,b,j⟩ := i
  let ν := CoplanarContactPhysical.normal j
  let l := CoplanarContactPhysical.offset j
  have sn := CoplanarContactPhysical.smooth_normal j
  have sl := CoplanarContactPhysical.smooth_offset j
  refine { values := ?_, derivatives := ?_,
           variation := fun t => coplanarVariation t.1 a b ν t.2,
           fields := ?_, realizes := ?_, along := ?_ }
  · intro m z h
    exact (coplanar_joint Subtype.val continuous_subtype_val a b ν l sn sl m z
      (fun j => h.1 (.inl j)) (h.1 (.inr ()))).value
  · intro m z h
    exact (coplanar_joint Subtype.val continuous_subtype_val a b ν l sn sl m z
      (fun j => h.1 (.inl j)) (h.1 (.inr ()))).derivative
  · intro m z h _ Y
    exact coplanar_variation_cont a b ν sn.continuous Y m z (fun j => h.1 (.inl j)) (h.1 (.inr ()))
  · intro m z h eq
    refine coplanar_surjective m a b ν l z (fun j => h.1 (.inl j)) (h.1 (.inr ()))
      (coplanar_normal_ne j z.2.2.2) ?_ eq
    intro u v same
    apply h.2
    apply m.property.1.injective
    cases u <;> cases v <;> exact same
  · intro m N Y t p eq z h _
    obtain ⟨S,D⟩ := IncidenceFamilyJetsPlane.coplanarAlong a b j m.val Y t z
      (fun j => h.1 (.inl j)) (h.1 (.inr ()))
    rw [←eq] at D
    exact ⟨S,D⟩

end Crossings.PhysicalNonflatAnalysis
