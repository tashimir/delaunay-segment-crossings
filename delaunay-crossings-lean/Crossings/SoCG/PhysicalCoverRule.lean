-- Coverage of the sample hull in the geometric selection rule.
import Crossings.SoCG.ELL
import Crossings.StrictDelaunaySelection
import Crossings.CurveSampleDistinct

noncomputable section
namespace Crossings.SoCG.PhysicalCoverRule
open Set Function Metric MeasureTheory SphereSupport SupportSlopes SupportFamily
open WindowWalk MeasurableSimplices SegmentCount RegularPatches
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def onUniv {n : ℕ} (x : Fin n → E) : Fin n → (univ : Set E) :=
  fun j => ⟨x j, mem_univ _⟩

open Classical in
def indices (d n : ℕ) (x : Fin n → E) : Finset (Finset (Fin n)) :=
  if Injective x then (ELL.delaunayRule (univ : Set E) d).cells n (onUniv x) else ∅

private theorem mem_indices {d n : ℕ} {x : Fin n → E} {I : Finset (Fin n)} :
    I ∈ indices d n x ↔ Injective x ∧ I.card=d+1 ∧ ∃ g : E×ℝ, ELL.PlaneCond I x g := by
  classical
  have raw : SliceWalkUpper.points (onUniv x) = x := rfl
  by_cases h : Injective x <;> simp [indices,h,ELL.mem_cells_iff,ELL.lowerFace_iff,raw]

private theorem measurable_injective (n : ℕ) : MeasurableSet {x : Fin n → E | Injective x} := by
  have eq : {x : Fin n → E | Injective x} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {x : Fin n → E | x i ≠ x j} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h i j ne eq => ne (h eq), fun h i j eq => by_contra fun ne => h i j ne eq⟩
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet.compl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sphere_of_coeff {n : ℕ} {x : Fin n → E} {I : Finset (Fin n)}
    (nonempty : I.Nonempty) (pl : ∃ g : E×ℝ, ELL.PlaneCond I x g) : ∃ c r, 0 ≤ r ∧ Disjoint (range x) (ball c r) ∧
      (sampledVertices I x : Set E) ⊆ range x ∩ sphere c r := by
  classical
  obtain ⟨f,below,touch⟩ := (ELL.lowerFace_iff (onUniv x) I).2 pl
  change IsSupport (range x) height f at below
  change ∀ j ∈ I, x j ∈ contacts (range x) height f at touch
  obtain ⟨j,hj⟩ := nonempty
  have hsq := radiusSq_nonneg_of_cell (show x j ∈ cell (range x) height f from subset_convexHull ℝ _ (touch j hj))
  let r := Real.sqrt (radiusSq f)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hp : powerPlane (center f) (r^2) = f := by rw [show r^2=radiusSq f from Real.sq_sqrt hsq, recover_plane]
  refine ⟨center f,r,hr,(support_iff_empty_ball _ _ hr).mp (hp.symm ▸ below),?_⟩
  rw [← contacts_eq_sphere _ _ hr,hp,StrictDelaunaySelection.vertices_coe]
  rintro _ ⟨i,hi,rfl⟩
  exact touch i hi

open Classical in

def rule (V : Set E) (d : ℕ) : RegularTheorem.Selection V d where
  index := indices d
  cells n x := (indices d n x).image fun I => sampledVertices I x
  encodes := by intro n x _ s; exact Finset.mem_image
  decision := by
    intro n I
    have eq : {x : Fin n → E | I ∈ indices d n x} =
        {x | Injective x} ∩ ({_x | I.card = d+1} ∩ {x | ∃ g : E×ℝ, ELL.PlaneCond I x g}) := by
      ext x
      exact mem_indices
    exact measurable_subtype_coe (eq ▸ ((measurable_injective n).inter ((MeasurableSet.const _).inter (ELL.measurableSet_planeCond I))))
  distinct := by
    intro n x _ I hI J _ eq
    exact Finset.image_injective (mem_indices.mp hI).1 eq
  emptySpheres := by
    rintro n x _ s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨_,card,pl⟩ := mem_indices.mp hi
    exact sphere_of_coeff (Finset.card_pos.mp (by omega)) pl
  size := by
    rintro n x _ s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨inj,card,_⟩ := mem_indices.mp hi
    simpa only [sampledVertices,Finset.card_image_of_injective _ inj] using card

theorem covers_interior (V : Set E) {d n : ℕ} (hd : Module.finrank ℝ E = d)
    (x : Fin n → E) (inj : Injective x) (q : E) (hq : q ∈ interior (convexHull ℝ (range x))) :
    ∃ s ∈ (rule V d).cells n x, (interior (simplex s)).Nonempty ∧ q ∈ simplex s := by
  classical
  obtain ⟨I,hi,inside,hit⟩ := ELL.delaunayRule_covers (univ : Set E) hd n (onUniv x) q hq
  have hI : I ∈ indices d n x := by simpa [indices,inj] using hi
  exact ⟨sampledVertices I x,Finset.mem_image.mpr ⟨I,hI,rfl⟩,inside,hit⟩

theorem covers_hull (V : Set E) {d n : ℕ} (hd : Module.finrank ℝ E = d)
    (x : Fin n → E) (inj : Injective x) (full : (interior (convexHull ℝ (range x))).Nonempty) :
    ∀ q ∈ convexHull ℝ (range x), ∃ s ∈ (rule V d).cells n x, q ∈ simplex s := by
  classical
  let S := (rule V d).cells n x
  let U : Set E := ⋃ s ∈ (S : Set (Finset E)), simplex s
  have closed : IsClosed U := S.finite_toSet.isClosed_biUnion fun s _ =>
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have interior_sub : interior (convexHull ℝ (range x)) ⊆ U := by
    intro q hq
    obtain ⟨s,hs,_,hit⟩ := covers_interior V hd x inj q hq
    exact Set.mem_iUnion₂.mpr ⟨s,hs,hit⟩
  have sub := closure_minimal interior_sub closed
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior full] at sub
  intro q hq
  obtain ⟨s,hs,hit⟩ := Set.mem_iUnion₂.mp (sub (subset_closure hq))
  exact ⟨s,hs,hit⟩

theorem ae_covers_hull (V : Set E) {d : ℕ} (hd : Module.finrank ℝ E = d) (n : ℕ)
    (μ : Measure E) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂Occupancy.sampleLaw μ n, (interior (convexHull ℝ (range x))).Nonempty →
      ∀ q ∈ convexHull ℝ (range x), ∃ s ∈ (rule V d).cells n x, q ∈ simplex s := by
  filter_upwards [CurveSampleDistinct.sample_injective μ n] with x inj
  exact covers_hull V hd x inj

end Crossings.SoCG.PhysicalCoverRule
