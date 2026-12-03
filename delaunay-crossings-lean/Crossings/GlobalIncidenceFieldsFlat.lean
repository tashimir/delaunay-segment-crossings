-- One global chartwise-smooth field prescribes the marked flat-contact test.
import Crossings.GlobalIncidenceFields
import Crossings.DegenerateJetRank
import Crossings.FlatContactPhysical
import Crossings.AmbientGermExtension

noncomputable section
namespace Crossings.GlobalIncidenceFieldsFlat

open Set Filter Function SmoothEmbeddingSpace Secant ExtraContacts GlobalIncidenceFields
open FlatContactIncidence FlatContactPhysical
open scoped ContDiff Topology Manifold InnerProductSpace

variable {δ d r : ℕ} {X I J : Type*} [TopologicalSpace X]

theorem sphere_germs {k : ℕ} {C : I → OpenPartialHomeomorph (Site k) X} [Fintype J]
    (m : Embeddings C (Site d)) (a : J → I) (u : J → Site k)
    (src : ∀ j, u j∈(C (a j)).source) (sep : Injective (fun j => coord m.val (a j) (u j)))
    (c : Site d) (rad : ∀ j, coord m.val (a j) (u j) ≠ c)
    (g : J → Site k → ℝ) (sg : ∀ j, ContDiff ℝ ∞ (g j)) :
    ∃ Y : Map C (Site d), ∀ j, (fun v => 2*⟪coord m.val (a j) v-c,coord Y (a j) v⟫_ℝ)
      =ᶠ[𝓝 (u j)] g j := by
  classical
  let p j := coord m.val (a j) (u j)
  choose S sS agree using fun j => AmbientGermExtension.scalar (coord m.val (a j))
    (C (a j)).open_source (src j) (m.val.smooth (a j)) (m.property.2.2 (a j) (u j) (src j)) (g j) (sg j)
  obtain ⟨W,hW,germ⟩ := SmoothSpherePerturbations.prescribe 𝓘(ℝ,Site d) p sep id contMDiff_id
    c 0 rad (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
    S (fun j => (sS j).contMDiff.contMDiffOn)
  let Y : Map C (Site d) := ⟨fun x => W (m.val.f x), fun i => hW.contDiff.comp_contDiffOn (m.val.smooth i)⟩
  refine ⟨Y,fun j => ?_⟩
  let φ := coord m.val (a j)
  have tend : Tendsto φ (𝓝 (u j)) (𝓝 (p j)) :=
    ((m.val.smooth (a j)).contDiffAt ((C (a j)).open_source.mem_nhds (src j))).continuousAt
  filter_upwards [tend.eventually (germ j),agree j] with v hv he
  exact (((SubcriticalSecantsJets.constraint_derivatives (φ v) c 0 (W (φ v)) 0 0).1.deriv).symm.trans hv).trans he

variable {C : I → OpenPartialHomeomorph (Site (δ+1)) X}

def variation (m : Embeddings C (Site d)) (a : Fin (r+1) → I) (i : Fin (r+1))
    (dir : Site δ → Site (δ+1)) (z : Config δ r d) (Y : Map C (Site d)) : Tests δ r :=
  let x := z.1.1 i
  let v := dir z.2.2
  let g := fun w => 2*⟪coord m.val (a i) w-z.2.1.1,coord Y (a i) w⟫_ℝ
  (fun j => sphereVariation m (a j) (z.1.1 j) z.2.1.1 Y,
   fun j => fderiv ℝ (fderiv ℝ g) x v (EuclideanSpace.single j 1),
   iteratedFDeriv ℝ 3 g x (fun _ => v))

theorem flat_surjective (m : Embeddings C (Site d)) (a : Fin (r+1) → I) (i : Fin (r+1))
    (dir : Site δ → Site (δ+1)) (z : Config δ r d)
    (src : ∀ j, z.1.1 j∈(C (a j)).source)
    (sep : Injective (fun j => coord m.val (a j) (z.1.1 j)))
    (rad : 0<z.2.1.2) (unit : ‖dir z.2.2‖=1)
    (zero : equations (fun j => coord m.val (a j)) i dir z=0) :
    Surjective (variation m a i dir z) := by
  classical
  have neq (j) : coord m.val (a j) (z.1.1 j) ≠ z.2.1.1 := by
    have e := sub_eq_zero.mp (congrArg (fun w : Tests δ r => (w.1 j).1) zero)
    change ‖coord m.val (a j) (z.1.1 j)-z.2.1.1‖^2=z.2.1.2^2 at e
    rintro he
    rw [he,sub_self,norm_zero,zero_pow (by decide)] at e
    nlinarith
  intro t
  let v := dir z.2.2
  let e := innerSL ℝ v
  have ev : e v=1 := by simp [e,innerSL_apply_apply,unit,v]
  let L (w : Fin (δ+1) → ℝ) : Site (δ+1) →L[ℝ] ℝ := ∑ j, w j • EuclideanSpace.proj j
  have basis (w : Fin (δ+1) → ℝ) (j : Fin (δ+1)) : L w (EuclideanSpace.single j 1)=w j := by simp [L]
  choose g sg val grad row cubic using fun j => DegenerateJetRank.scalar_row_surjective
    (z.1.1 j) v e ev (t.1 j).1 t.2.2 (L (t.1 j).2) (L t.2.1)
  obtain ⟨Y,germ⟩ := sphere_germs m a z.1.1 src sep z.2.1.1 neq g sg
  refine ⟨Y,Prod.ext (funext fun j => Prod.ext ?_ (funext fun h => ?_))
    (Prod.ext (funext fun h => ?_) ?_)⟩
  · exact (germ j).eq_of_nhds.trans (val j)
  · change fderiv ℝ (fun w => 2*⟪coord m.val (a j) w-z.2.1.1,coord Y (a j) w⟫_ℝ)
      (z.1.1 j) (EuclideanSpace.single h 1)=(t.1 j).2 h
    rw [(germ j).fderiv_eq,grad j,basis]
  · change fderiv ℝ (fderiv ℝ (fun w => 2*⟪coord m.val (a i) w-z.2.1.1,coord Y (a i) w⟫_ℝ))
      (z.1.1 i) v (EuclideanSpace.single h 1)=t.2.1 h
    rw [((germ i).fderiv (𝕜:=ℝ)).fderiv_eq,row i,basis]
  · change iteratedFDeriv ℝ 3 (fun w => 2*⟪coord m.val (a i) w-z.2.1.1,coord Y (a i) w⟫_ℝ)
      (z.1.1 i) (fun _ => v)=t.2.2
    rw [((germ i).iteratedFDeriv ℝ 3).eq_of_nhds,cubic i]

theorem unit_direction (j : DirIndex δ) (t : Site δ) : ‖direction j t‖=1 := by
  simpa only [direction,Metric.mem_sphere,dist_zero_right] using ((SliceSphereGeometry.atlas δ).chart j t).property

end Crossings.GlobalIncidenceFieldsFlat
