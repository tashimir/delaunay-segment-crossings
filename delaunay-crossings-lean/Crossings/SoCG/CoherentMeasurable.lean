-- Measurability of the coherent choice of Delaunay cells.
import Crossings.SoCG.PhysicalCoverRule

noncomputable section
namespace Crossings.SoCG.CoherentMeasurable
open Set Function MeasureTheory Metric
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

def Lower (x : Fin n → E) (y : Fin n → ℝ) (I : Finset (Fin n)) : Prop :=
  ∃ f : E →ᵃ[ℝ] ℝ, (∀ i, f (x i) ≤ y i) ∧ ∀ i ∈ I, f (x i) = y i

def affine (g : E × ℝ) : E →ᵃ[ℝ] ℝ :=
  ((InnerProductSpace.toDual ℝ E g.1).toLinearMap.toAffineMap) + AffineMap.const ℝ E g.2

omit [MeasurableSpace E] [BorelSpace E] in
theorem eval_affine (g : E × ℝ) (p : E) : affine g p = ⟪g.1,p⟫_ℝ+g.2 := by rfl

def coeff (f : E →ᵃ[ℝ] ℝ) : E × ℝ :=
  ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap f.linear),f 0⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem coeff_eval (f : E →ᵃ[ℝ] ℝ) (p : E) : ⟪(coeff f).1,p⟫_ℝ+(coeff f).2=f p := by
  rw [coeff,InnerProductSpace.toDual_symm_apply]
  simpa using (f.map_vadd (0:E) p).symm

def condition (x : Fin n → E) (y : Fin n → ℝ) (I : Finset (Fin n)) (g : E × ℝ) : Prop :=
  (∀ i, ⟪g.1,x i⟫_ℝ+g.2 ≤ y i) ∧ ∀ i ∈ I, ⟪g.1,x i⟫_ℝ+g.2 = y i

omit [MeasurableSpace E] [BorelSpace E] in
theorem lower_iff {x : Fin n → E} {y : Fin n → ℝ} {I : Finset (Fin n)} :
    Lower x y I ↔ ∃ g, condition x y I g := by
  constructor
  · rintro ⟨f,le,eq⟩
    exact ⟨coeff f,fun i => coeff_eval f _ ▸ le i,fun i hi => coeff_eval f _ ▸ eq i hi⟩
  · rintro ⟨g,le,eq⟩
    exact ⟨affine g,le,eq⟩

theorem measurable_lower (y : (Fin n → E) → (Fin n → ℝ)) (hy : Continuous y)
    (I : Finset (Fin n)) : MeasurableSet {x | Lower x (y x) I} := by
  have cl : IsClosed {a : (Fin n → E) × (E × ℝ) | condition a.1 (y a.1) I a.2} := by
    change IsClosed ({a : (Fin n → E) × (E × ℝ) | ∀ i, _ ≤ _} ∩ {a | ∀ i ∈ I, _ = _})
    simp only [ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))
  have capped (m : ℕ) : IsClosed {x | ∃ g ∈ closedBall (0:E×ℝ) m, condition x (y x) I g} := by
    let : CompactSpace (closedBall (0:E×ℝ) m) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have restricted := cl.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
         Continuous fun a : (Fin n → E) × closedBall (0:E×ℝ) m => (a.1,(a.2:E×ℝ)))
    convert isClosedMap_fst_of_compactSpace _ restricted using 1
    ext x
    constructor
    · rintro ⟨g,inb,h⟩
      exact ⟨(x,⟨g,inb⟩),h,rfl⟩
    · rintro ⟨⟨z,g⟩,h,rfl⟩
      exact ⟨g,g.2,h⟩
  have cover : {x | Lower x (y x) I} = ⋃ m : ℕ, {x | ∃ g ∈ closedBall (0:E×ℝ) m, condition x (y x) I g} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,lower_iff]
    constructor
    · rintro ⟨g,hg⟩
      obtain ⟨m,hm⟩ := exists_nat_ge ‖g‖
      exact ⟨m,g,mem_closedBall_zero_iff.mpr hm,hg⟩
    · rintro ⟨m,g,_,hg⟩
      exact ⟨g,hg⟩
  rw [cover]
  exact MeasurableSet.iUnion fun m => (capped m).measurableSet

theorem measurable_independent (I : Finset (Fin n)) (hi : I.Nonempty) :
    MeasurableSet {x : Fin n → E | AffineIndependent ℝ (fun j : I => x j)} := by
  classical
  obtain ⟨j,hj⟩ := hi
  let p : I := ⟨j,hj⟩
  let D (x : Fin n → E) (a : {z : I // z ≠ p}) := x a.val - x p
  have cont : Continuous D := continuous_pi fun _ => (continuous_apply _).sub (continuous_apply _)
  have eq : {x : Fin n → E | AffineIndependent ℝ (fun j : I => x j)} =
      D ⁻¹' {v | LinearIndependent ℝ v} := by
    ext x
    exact affineIndependent_iff_linearIndependent_vsub ℝ _ p
  rw [eq]
  exact cont.measurable isOpen_setOfPred_linearIndependent.measurableSet

def original (x : Fin n → E) (i : Fin n) := ‖x i‖^2

namespace Weighted
variable (base : (Fin n → E) → Fin n → ℝ)

def weights (k : ℕ) (x : Fin n → E) (i : Fin n) :=
  base x i + (1 / ((k:ℝ)+1)) ^ (i.val+1)

def Good (d k : ℕ) (x : Fin n → E) : Prop :=
  ∀ I : Finset (Fin n), I.card=d+1 → AffineIndependent ℝ (fun i : I => x i) →
    Lower x (weights base k x) I →
      Lower x (base x) I ∧ ∀ j ∉ I, ¬ Lower x (weights base k x) (insert j I)

theorem good_measurable (cont : Continuous base) (d k : ℕ) : MeasurableSet {x : Fin n → E | Good base d k x} := by
  classical
  have ho := cont
  have hw : Continuous (weights base k : (Fin n → E) → Fin n → ℝ) :=
    continuous_pi fun i => ((continuous_apply i).comp cont).add continuous_const
  change MeasurableSet {x : Fin n → E | ∀ I : Finset (Fin n), _}
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro I
  by_cases size : I.card = d+1
  · simp only [size,true_implies]
    have hi : I.Nonempty := Finset.card_pos.mp (by omega)
    have extra : MeasurableSet {x : Fin n → E | ∀ j ∉ I, ¬ Lower x (weights base k x) (insert j I)} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurable_lower _ hw _).compl
    have h := (measurable_independent I hi).compl.union ((measurable_lower _ hw I).compl.union
      ((measurable_lower _ ho I).inter extra))
    convert h using 1
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff,Set.mem_inter_iff]
    tauto
  · simp [size]

open Classical in
def first (d : ℕ) (existsGood : ∀ x : Fin n → E, ∃ k, Good base d k x) (x : Fin n → E) : ℕ :=
  Nat.find (existsGood x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem first_spec (d : ℕ) (existsGood : ∀ x : Fin n → E, ∃ k, Good base d k x) (x : Fin n → E) :
    Good base d (first base d existsGood x) x := by classical exact Nat.find_spec (existsGood x)

theorem first_measurable (cont : Continuous base) (d : ℕ) (existsGood : ∀ x : Fin n → E, ∃ k, Good base d k x) :
    Measurable (first base d existsGood) := by
  classical
  apply measurable_to_countable'
  intro k
  have eq : (first base d existsGood) ⁻¹' {k} =
      {x | Good base d k x} ∩ ⋂ j : ℕ, ⋂ (_ : j < k), {x : Fin n → E | ¬Good base d j x} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,first,Nat.find_eq_iff,mem_inter_iff,mem_iInter,mem_ofPred_eq]
  rw [eq]
  exact (good_measurable base cont d k).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (good_measurable base cont d j).compl)

open Classical in
def members (d : ℕ) (existsGood : ∀ x : Fin n → E, ∃ k, Good base d k x) (x : Fin n → E) :
    Finset (Finset (Fin n)) := Finset.univ.filter fun I => I.card=d+1 ∧
      AffineIndependent ℝ (fun i : I => x i) ∧ Lower x (weights base (first base d existsGood x) x) I

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem members_iff (d : ℕ) (existsGood : ∀ x : Fin n → E, ∃ k, Good base d k x)
    (x : Fin n → E) (I : Finset (Fin n)) : I ∈ members base d existsGood x ↔ I.card=d+1 ∧
      AffineIndependent ℝ (fun i : I => x i) ∧ Lower x (weights base (first base d existsGood x) x) I := by
  classical
  simp [members]

theorem members_measurable (cont : Continuous base) (d : ℕ) (existsGood : ∀ x : Fin n → E, ∃ k, Good base d k x)
    (I : Finset (Fin n)) : MeasurableSet {x | I ∈ members base d existsGood x} := by
  classical
  by_cases sz : I.card=d+1
  · have hi : I.Nonempty := Finset.card_pos.mp (by omega)
    have hw (k : ℕ) : Continuous (weights base k : (Fin n → E) → Fin n → ℝ) :=
      continuous_pi fun i => ((continuous_apply i).comp cont).add continuous_const
    have eq : {x | I ∈ members base d existsGood x} =
        {x : Fin n → E | AffineIndependent ℝ (fun i : I => x i)} ∩
        ⋃ k : ℕ, ((first base d existsGood) ⁻¹' {k} ∩ {x | Lower x (weights base k x) I}) := by
      ext x
      simp only [mem_inter_iff,mem_iUnion,mem_preimage,mem_singleton_iff,mem_ofPred_eq,members_iff,sz,true_and]
      constructor
      · rintro ⟨a,h⟩
        exact ⟨a,_,rfl,h⟩
      · rintro ⟨a,k,rfl,h⟩
        exact ⟨a,h⟩
    rw [eq]
    exact (measurable_independent I hi).inter (MeasurableSet.iUnion fun k =>
      ((first_measurable base cont d existsGood) (measurableSet_singleton k)).inter (measurable_lower _ (hw k) I))
  · simp [members_iff,sz]

end Weighted

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem original_continuous : Continuous (original : (Fin n → E) → Fin n → ℝ) :=
  continuous_pi fun i => (continuous_apply i).norm.pow 2

abbrev weights (k : ℕ) (x : Fin n → E) := Weighted.weights original k x
abbrev Good (d k : ℕ) (x : Fin n → E) := Weighted.Good original d k x
abbrev first (d : ℕ) (h : ∀ x : Fin n → E, ∃ k, Good d k x) := Weighted.first original d h
abbrev members (d : ℕ) (h : ∀ x : Fin n → E, ∃ k, Good d k x) := Weighted.members original d h
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem first_spec (d : ℕ) (h : ∀ x : Fin n → E, ∃ k, Good d k x) (x : Fin n → E) : Good d (first d h x) x :=
  Weighted.first_spec original d h x
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem members_iff (d : ℕ) (h : ∀ x : Fin n → E, ∃ k, Good d k x) (x : Fin n → E) (I : Finset (Fin n)) : I ∈ members d h x ↔ I.card=d+1 ∧ AffineIndependent ℝ (fun j : I => x j) ∧ Lower x (weights (first d h x) x) I :=
  Weighted.members_iff original d h x I
theorem members_measurable (d : ℕ) (h : ∀ x : Fin n → E, ∃ k, Good d k x) (I : Finset (Fin n)) : MeasurableSet {x | I ∈ members d h x} :=
  Weighted.members_measurable original original_continuous d h I

end Crossings.SoCG.CoherentMeasurable
