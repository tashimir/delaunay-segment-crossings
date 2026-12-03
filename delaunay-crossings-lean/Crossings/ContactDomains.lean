-- Open configuration domains for the four physical contact incidences.
import Crossings.FixedEmbeddingTests
import Crossings.SmoothEmbeddingSpace

noncomputable section
namespace Crossings.ContactDomains

open Set Function Filter Secant RegularManifold SmoothEmbeddingSpace
open scoped Topology ContDiff

variable {ι X Z : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z] {δ k r : ℕ}

def marked {J D : Type*} [TopologicalSpace D] (C : J → OpenPartialHomeomorph D X)
    (u : Z → J → D) : Set Z :=
  {z | (∀ i, u z i∈(C i).source) ∧ Injective (fun i => C i (u z i))}

theorem marked_open {J D : Type*} [Finite J] [TopologicalSpace D]
    (C : J → OpenPartialHomeomorph D X) (u : Z → J → D) (cu : ∀ i, Continuous (fun z => u z i)) :
    IsOpen (marked C u) := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have src : ∀ᶠ y in 𝓝 z, ∀ i, u y i∈(C i).source :=
    eventually_all.mpr (fun i => (cu i).continuousAt.preimage_mem_nhds ((C i).open_source.mem_nhds (hz.1 i)))
  have cont i : ContinuousAt (fun y => C i (u y i)) z :=
    ((C i).continuousAt (hz.1 i)).comp (f:=fun y => u y i) (cu i).continuousAt
  have ne (i j : J) : ∀ᶠ y in 𝓝 z, i≠j → C i (u y i) ≠ C j (u y j) := by
    by_cases e : i=j
    · exact Eventually.of_forall fun y h => (h e).elim
    · exact (((cont i).ne_iff_eventually_ne (cont j)).mp (fun h => e (hz.2 h))).mono fun y h _ => h
  filter_upwards [src,eventually_all.mpr (fun i => eventually_all.mpr (ne i))] with y hy hn
  exact ⟨hy,fun i j eq => by_contra fun neq => hn i j neq eq⟩

variable (C : ι → OpenPartialHomeomorph (Site δ) X)

def imageAtlas {d : ℕ} (cover : ∀ x, ∃ i, x∈(C i).target) (p : Embeddings C (Site d)) :
    EmbeddedAtlas (Site δ) (range p.val.f) ι where
  chart i := (C i).transHomeomorph p.property.1.toHomeomorph
  cover y := by
    obtain ⟨i,hi⟩ := cover (p.property.1.toHomeomorph.symm y)
    exact ⟨i,hi⟩
  smooth i := (p.val.smooth i).of_le (by simp)
  immersion := p.property.2.2

def base (a : Fin (r+1) → ι) : Set (SubcriticalSecantsConstraints.Config δ r (k+1)) :=
  marked (fun i => C (a i)) (fun z => z.1.1)

def two (a : Fin (r+1) → ι) (b : Fin 2 → ι) : Set (ExtraContacts.Two δ r (k+1)) :=
  marked (Sum.elim (fun i => C (a i)) (fun j => C (b j))) (fun z => Sum.elim z.1.1 z.2.1)

def coplanar (a : Fin (r+1) → ι) (b : ι) : Set (ExtraContacts.Coplanar δ r (k+1)) :=
  marked (Sum.elim (fun i => C (a i)) (fun _ : Unit => C b)) (fun z => Sum.elim z.1.1 (fun _ => z.2.1))

def flat (C : ι → OpenPartialHomeomorph (Site (δ+1)) X) (a : Fin (r+1) → ι)
    (j : FlatContactPhysical.DirIndex δ) : Set (FlatContactIncidence.Config δ r (k+1)) :=
  marked (fun i => C (a i)) (fun z => z.1.1) ∩
    {z | z.2.2∈((SliceSphereGeometry.atlas δ).chart j).source ∧ 0<z.2.1.2}

theorem base_open (a : Fin (r+1) → ι) : IsOpen (base (k:=k) C a) :=
  marked_open _ _ (fun _ => by fun_prop)

theorem two_open (a : Fin (r+1) → ι) (b : Fin 2 → ι) : IsOpen (two (k:=k) C a b) :=
  marked_open _ _ (fun i => by cases i <;> dsimp <;> fun_prop)

theorem coplanar_open (a : Fin (r+1) → ι) (b : ι) : IsOpen (coplanar (k:=k) C a b) :=
  marked_open _ _ (fun i => by cases i <;> dsimp <;> fun_prop)

theorem flat_open (C : ι → OpenPartialHomeomorph (Site (δ+1)) X) (a : Fin (r+1) → ι)
    (j : FlatContactPhysical.DirIndex δ) : IsOpen (flat (k:=k) C a j) := by
  apply IsOpen.inter (marked_open _ _ (fun _ => by fun_prop))
  let u := fun z : FlatContactIncidence.Config δ r (k+1) => z.2.2
  let rad := fun z : FlatContactIncidence.Config δ r (k+1) => z.2.1.2
  exact (((SliceSphereGeometry.atlas δ).chart j).open_source.preimage (show Continuous u by dsimp [u]; fun_prop)).inter
    (isOpen_lt continuous_const (show Continuous rad by dsimp [rad]; fun_prop))

omit [T2Space X] [TopologicalSpace Z] in

theorem sum_marks {A B D : Type*} [TopologicalSpace D]
    (ca : A → OpenPartialHomeomorph D X) (cb : B → OpenPartialHomeomorph D X)
    (u : Z → A → D) (v : Z → B → D) (z : Z) :
    z∈marked (Sum.elim ca cb) (fun y => Sum.elim (u y) (v y)) ↔
    (∀ i, u z i∈(ca i).source) ∧ (∀ j, v z j∈(cb j).source) ∧
    Injective (fun i => ca i (u z i)) ∧ Injective (fun j => cb j (v z j)) ∧
    ∀ j i, cb j (v z j)≠ca i (u z i) := by
  change ((∀ i : A ⊕ B, Sum.elim (u z) (v z) i∈(Sum.elim ca cb i).source) ∧ _) ↔ _
  have e : (fun i : A ⊕ B => (Sum.elim ca cb i) (Sum.elim (u z) (v z) i)) =
      Sum.elim (fun i => ca i (u z i)) (fun j => cb j (v z j)) := by funext i; cases i <;> rfl
  rw [e,Sum.elim_injective]
  constructor
  · rintro ⟨h,hu,hv,ne⟩
    exact ⟨fun i => h (.inl i), fun j => h (.inr j), hu, hv, fun j i => (ne i j).symm⟩
  · rintro ⟨hu,hv,iu,iv,ne⟩
    exact ⟨fun i => by cases i with | inl a => exact hu a | inr b => exact hv b,
      iu,iv,fun i j => (ne j i).symm⟩

variable (cover : ∀ x, ∃ i, x∈(C i).target) (p : Embeddings C (Site (k+1)))

omit [T2Space X] in
private theorem separated_iff {J : Type*} (x : J → X) :
    Injective (p.val.f ∘ x) ↔ Injective x :=
  ⟨fun h _ _ hx => h (congrArg p.val.f hx), fun h => p.property.1.injective.comp h⟩

omit [T2Space X] in
theorem two_incidence (a : Fin (r+1) → ι) (b : Fin 2 → ι) (z : ExtraContacts.Two δ r (k+1)) :
    z∈ExtraContactsPhysical.incidence (imageAtlas C cover p) a b ↔ z∈two C a b ∧
      ExtraContacts.twoTests (fun i u => p.val.f (C (a i) u)) (fun i u => p.val.f (C (b i) u)) z=0 := by
  unfold two
  rw [sum_marks]
  change ((∀ i, z.1.1 i∈(C (a i)).source) ∧ (∀ i, z.2.1 i∈(C (b i)).source) ∧
    Injective (p.val.f ∘ (fun i => C (a i) (z.1.1 i))) ∧
    Injective (p.val.f ∘ (fun i => C (b i) (z.2.1 i))) ∧
    (∀ i j, p.val.f (C (b i) (z.2.1 i)) ≠ p.val.f (C (a j) (z.1.1 j))) ∧ _) ↔ _
  simp only [separated_iff,p.property.1.injective.ne_iff]
  tauto

omit [T2Space X] in
theorem base_incidence (a : Fin (r+1) → ι) (j : Fin (k+1)) (z : SubcriticalSecantsConstraints.Config δ r (k+1)) :
    z∈SubcriticalSecantsPhysical.incidence (imageAtlas C cover p) a j ↔ z∈base C a ∧
      SubcriticalSecantsConstraints.equations (fun i u => p.val.f (C (a i) u)) (SubcriticalSecantsCharts.chart j) z=0 := by
  change (_ ∧ Injective (p.val.f ∘ (fun i => C (a i) (z.1.1 i))) ∧ _) ↔ ((_ ∧ _) ∧ _)
  rw [separated_iff]
  tauto

omit [T2Space X] in
theorem coplanar_incidence (a : Fin (r+1) → ι) (b : ι) (j : Fin (k+1)) (z : ExtraContacts.Coplanar δ r (k+1)) :
    z∈CoplanarContactPhysical.incidence (imageAtlas C cover p) a b j ↔ z∈coplanar C a b ∧
      ExtraContacts.planeTests (fun i u => p.val.f (C (a i) u)) (fun u => p.val.f (C b u))
        (CoplanarContactPhysical.normal j) (CoplanarContactPhysical.offset j) z=0 := by
  unfold coplanar
  rw [sum_marks]
  change ((∀ i, z.1.1 i∈(C (a i)).source) ∧ z.2.1∈(C b).source ∧
    Injective (p.val.f ∘ (fun i => C (a i) (z.1.1 i))) ∧
    (∀ i, p.val.f (C b z.2.1) ≠ p.val.f (C (a i) (z.1.1 i))) ∧ _) ↔ _
  simp only [separated_iff,p.property.1.injective.ne_iff,forall_const]
  have hu : Injective (fun _ : Unit => C b z.2.1) := fun _ _ _ => Subsingleton.elim _ _
  tauto

omit [T2Space X] in
theorem flat_incidence (C : ι → OpenPartialHomeomorph (Site (δ+1)) X)
    (cover : ∀ x, ∃ i, x∈(C i).target) (p : Embeddings C (Site (k+1)))
    (a : Fin (r+1) → ι) (m : Fin (r+1)) (j : FlatContactPhysical.DirIndex δ)
    (z : FlatContactIncidence.Config δ r (k+1)) :
    z∈FlatContactPhysical.incidence (imageAtlas C cover p) a m j ↔ z∈flat C a j ∧
      FlatContactIncidence.equations (fun i u => p.val.f (C (a i) u)) m (FlatContactPhysical.direction j) z=0 := by
  change (_ ∧ Injective (p.val.f ∘ (fun i => C (a i) (z.1.1 i))) ∧ _ ∧ _ ∧ _) ↔ (((_ ∧ _) ∧ _ ∧ _) ∧ _)
  rw [separated_iff]
  tauto

end Crossings.ContactDomains
