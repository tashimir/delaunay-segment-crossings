-- A face-compatible choice of Delaunay cells.
import Crossings.SoCG.CoherentMeasurable
import Crossings.SoCG.CoherentTie

noncomputable section
namespace Crossings.SoCG.CoherentSelection
open Set Function Metric MeasureTheory WindowWalk MeasurableSimplices SegmentCount
open CoherentMeasurable
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem existsGood {d : ℕ} (hd : Module.finrank ℝ E = d) (x : Fin n → E) : ∃ k, Good d k x := by
  classical
  obtain ⟨k,hk⟩ := CoherentTie.exists_reciprocal x (original x) d hd
  refine ⟨k, fun I size ind lower => hk I size ?_ lower⟩
  let u (i : I) := x i
  have eq : range u = x '' (I : Set (Fin n)) := by
    ext t
    exact ⟨fun ⟨i,e⟩ => ⟨i,i.property,e⟩,fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩
  rw [← eq]
  exact ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa [hd] using size)

abbrev indices {d : ℕ} (hd : Module.finrank ℝ E = d) (x : Fin n → E) :=
  members d (existsGood hd) x

abbrev score {d : ℕ} (hd : Module.finrank ℝ E = d) (x : Fin n → E) :=
  weights (first d (existsGood hd) x) x

omit [MeasurableSpace E] [BorelSpace E] in
theorem stable {d : ℕ} {hd : Module.finrank ℝ E = d} {x : Fin n → E} {I : Finset (Fin n)}
    (hi : I ∈ indices hd x) :
    Lower x (original x) I ∧ ∀ j ∉ I, ¬Lower x (score hd x) (insert j I) := by
  obtain ⟨size,ind,low⟩ := (members_iff _ _ _ _).mp hi
  exact first_spec d (existsGood hd) x I size ind low

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exact_on {d : ℕ} {hd : Module.finrank ℝ E = d} {x : Fin n → E} {I : Finset (Fin n)}
    (hi : I ∈ indices hd x) : ∃ f : E →ᵃ[ℝ] ℝ, (∀ j, f (x j) ≤ score hd x j) ∧
       ∀ j, f (x j) = score hd x j ↔ j ∈ I := by
  classical
  obtain ⟨_,_,f,hf,eq⟩ := (members_iff _ _ _ _).mp hi
  refine ⟨f,hf,fun j => ⟨fun e => ?_,eq j⟩⟩
  by_contra outside
  apply (stable hi).2 j outside
  refine ⟨f,hf,fun i h => ?_⟩
  rcases Finset.mem_insert.mp h with rfl | h
  · exact e
  · exact eq i h

omit [MeasurableSpace E] [BorelSpace E] in

theorem indices_unique {d : ℕ} {hd : Module.finrank ℝ E = d} {x : Fin n → E} :
    InjOn (fun I => sampledVertices I x) (indices hd x : Set (Finset (Fin n))) := by
  classical
  intro I hI J hJ same
  obtain ⟨f,hf,fi⟩ := exact_on hI
  obtain ⟨g,hg,gj⟩ := exact_on hJ
  have subset (A B : Finset (Fin n)) (F G : E →ᵃ[ℝ] ℝ)
      (fbelow : ∀ i, F (x i) ≤ score hd x i) (gbelow : ∀ i, G (x i) ≤ score hd x i)
      (fa : ∀ i, F (x i) = score hd x i ↔ i ∈ A) (gb : ∀ i, G (x i) = score hd x i ↔ i ∈ B)
      (e : sampledVertices A x = sampledVertices B x) : A ⊆ B := by
    intro i ha
    have mem : x i ∈ sampledVertices A x := Finset.mem_image.mpr ⟨i,ha,rfl⟩
    rw [e] at mem
    obtain ⟨j,hj,samep⟩ := Finset.mem_image.mp mem
    have eqY : score hd x i = score hd x j := by
      apply le_antisymm
      · rw [←(fa i).2 ha,←samep]
        exact fbelow j
      · rw [←(gb j).2 hj,samep]
        exact gbelow i
    apply (gb i).1
    rw [←samep,eqY]
    exact (gb j).2 hj
  exact Finset.Subset.antisymm (subset I J f g hf hg fi gj same) (subset J I g f hg hf gj fi same.symm)

open Classical in

def rule (V : Set E) {d : ℕ} (hd : Module.finrank ℝ E = d) : RegularTheorem.Selection V d where
  index _ x := indices hd x
  cells _ x := (indices hd x).image fun I => sampledVertices I x
  encodes := by intro n x _ s; exact Finset.mem_image
  decision := by intro n I; exact measurable_subtype_coe (members_measurable _ _ _)
  distinct := by intro n x _; exact indices_unique
  emptySpheres := by
    rintro n x _ s hs
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hs
    have sz := ((members_iff _ _ _ _).mp hi).1
    exact PhysicalCoverRule.sphere_of_coeff (Finset.card_pos.mp (by omega)) (lower_iff.mp (stable hi).1)
  size := by
    rintro n x _ s hs
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨sz,ind,_⟩ := (members_iff _ _ _ _).mp hi
    have inj : Set.InjOn x (I : Set (Fin n)) := by
      intro i hi j hj eq
      exact congrArg Subtype.val (ind.injective (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) eq)
    simpa only [sampledVertices,Finset.card_image_of_injOn inj] using sz

end Crossings.SoCG.CoherentSelection
