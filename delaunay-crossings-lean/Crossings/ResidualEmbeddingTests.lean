-- Residual regularity tests for the concrete space of smooth embeddings.
import Crossings.CompactJetPerturbations
import Crossings.SmoothEmbeddingSpace
import Crossings.ResidualIncidence

noncomputable section
namespace Crossings.ResidualEmbeddingTests

open Set Function Filter Topology MeasureTheory MeasureTheory.Measure SmoothEmbeddingSpace
open scoped Topology ContDiff

section Localization

variable {M Z F : Type*} [TopologicalSpace M] [TopologicalSpace Z]
    [TopologicalSpace F] [T1Space F] [Zero F]

def zeros (f : M → Z → F) (K : Set Z) (W : Set (M × Z)) (m : M) : Set Z :=
  {z | z∈K ∧ (m,z)∈W ∧ f m z=0}

theorem localize (K : Set Z) (hK : IsCompact K) (W : Set (M × Z)) (hW : IsClosed W)
    (f : M → Z → F) (hval : Continuous (fun z : M × K => f z.1 z.2)) (m : M) :
    IsCompact (zeros f K W m) ∧ ∀ U : Set Z, IsOpen U → zeros f K W m ⊆ U →
      ∃ B : Set M, IsOpen B ∧ m∈B ∧ ∀ p∈B, zeros f K W p ⊆ U := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (M × K) := {u | (u.1,(u.2:Z))∈W ∧ f u.1 u.2=0}
  have hc : IsClosed S := (hW.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).inter
    (isClosed_singleton.preimage hval)
  constructor
  · have cinit : IsClosed ((fun x : K => (m,x)) ⁻¹' S) :=
      hc.preimage (continuous_const.prodMk continuous_id)
    have heq : zeros f K W m = Subtype.val '' ((fun x : K => (m,x)) ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨hk,hw,hz⟩
        exact ⟨⟨x,hk⟩,⟨hw,hz⟩,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.property,hx.1,hx.2⟩
    rw [heq]
    exact cinit.isCompact.image continuous_subtype_val
  · intro U hu hsub
    let T := S ∩ ((fun z : M × K => (z.2:Z)) ⁻¹' Uᶜ)
    have hT : IsClosed T := hc.inter (hu.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
    refine ⟨(Prod.fst '' T)ᶜ,(isClosedMap_fst_of_compactSpace _ hT).isOpen_compl,?_,?_⟩
    · rintro ⟨⟨p,z⟩,⟨hs,hout⟩,rfl⟩
      exact hout (hsub ⟨z.property,hs.1,hs.2⟩)
    · intro p hp z hz
      by_contra hout
      exact hp ⟨(p,⟨z,hz.1⟩),⟨hz.2,hout⟩,rfl⟩

end Localization

variable {D X ι E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : ι → OpenPartialHomeomorph D X}
variable {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

structure Test (C : ι → OpenPartialHomeomorph D X) (E Z F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F] where
  K : Set Z
  compact : IsCompact K
  W : Set (Embeddings C E × Z)
  closed : IsClosed W
  eval : Map C E → Z → F
  values : Continuous (fun z : Embeddings C E × K => eval z.1.val z.2)
  derivatives : Continuous (fun z : Embeddings C E × K => fderiv ℝ (eval z.1.val) z.2)
  variation : Embeddings C E × Z → Map C E → F
  continuous_field : ∀ m z, z∈zeros (fun p : Embeddings C E => eval p.val) K W m →
    ∀ Y, ContinuousAt (fun u => variation u Y) (m,z)
  realizes : ∀ m z, z∈zeros (fun p : Embeddings C E => eval p.val) K W m →
    Surjective (variation (m,z))
  along : ∀ (m : Embeddings C E) {N : ℕ} (Y : Fin N → Map C E) (a : Fin N → ℝ)
    (p : Embeddings C E), p.val = perturb m.val Y a →
    ∀ z∈zeros (fun q : Embeddings C E => eval q.val) K W p,
      let G := fun u : (Fin N → ℝ) × Z => eval (perturb m.val Y u.1) u.2
      ContDiffAt ℝ ∞ G (a,z) ∧ ∀ c : Fin N → ℝ,
        fderiv ℝ G (a,z) (c,0) = ∑ i, c i • variation (p,z) (Y i)

abbrev regular (T : Test C E Z F) : Set (Embeddings C E) :=
  ResidualIncidence.good (fun m : Embeddings C E => T.eval m.val) T.K T.W

theorem open_dense (cover : ∀ x, ∃ i, x∈(C i).target) (T : Test C E Z F) :
    IsOpen (regular T) ∧ Dense (regular T) := by
  refine ⟨ResidualIncidence.good_open _ _ T.compact _ T.closed T.values T.derivatives,?_⟩
  apply dense_iff_inter_open.mpr
  rintro O hO ⟨m,hm⟩
  let f := fun p : Embeddings C E => T.eval p.val
  obtain ⟨cZ,loc⟩ := localize T.K T.compact T.W T.closed f T.values m
  obtain ⟨N,Y,B,U,hB,hmB,hU,hsub,hspan⟩ := CompactJetPerturbations.uniform_parameters
    cZ m T.variation (T.continuous_field m) (T.realizes m)
  obtain ⟨V,hV,hmV,persist⟩ := loc U hU hsub
  obtain ⟨b,b0,cb,beq⟩ := SmoothEmbeddingSpace.family cover m Y
  let A : Set (Fin N → ℝ) := {a | b a∈O ∧ b a∈B ∧ b a∈V ∧ (b a).val=perturb m.val Y a}
  have nbhd : A ∈ 𝓝 (0 : Fin N → ℝ) :=
    inter_mem (cb (hO.mem_nhds (b0 ▸ hm))) (inter_mem (cb (hB.mem_nhds (b0 ▸ hmB)))
      (inter_mem (cb (hV.mem_nhds (b0 ▸ hmV))) beq))
  let G (u : (Fin N → ℝ) × Z) := T.eval (perturb m.val Y u.1) u.2
  let S : Set ((Fin N → ℝ) × Z) := {u | u.1∈A ∧ u.2∈zeros f T.K T.W (b u.1)}
  have level : ∀ u∈S, G u=0 := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    change T.eval (perturb m.val Y a) z=0
    rw [← ha.2.2.2]
    exact hz.2.2
  have smooth : ∀ u∈S, ContDiffAt ℝ ∞ G u ∧ Surjective (fderiv ℝ G u) := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    obtain ⟨sm,id⟩ := T.along m Y a (b a) ha.2.2.2 z hz
    refine ⟨sm,?_⟩
    intro v
    obtain ⟨c,hc⟩ := hspan (b a) ha.2.1 z (persist _ ha.2.2.1 hz) v
    exact ⟨(c,0),(id c).trans hc⟩
  have sard := SubcriticalSecantsIncidence.ae_regular_slices (S:=S) (f:=G) level smooth volume
  obtain ⟨a,ha,transv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_pos_of_mem_nhds (volume : Measure (Fin N → ℝ)) nbhd).ne' (ae_restrict_of_ae sard)
  refine ⟨b a,ha.1,?_⟩
  intro z hz hw hv
  have surj := transv z ⟨ha,hz,hw,hv⟩
  change Surjective (fderiv ℝ (T.eval (perturb m.val Y a)) z) at surj
  rwa [← ha.2.2.2] at surj

theorem residual_tests {J : Type*} [Countable J] {Z' F' : J → Type*}
    [∀ j, NormedAddCommGroup (Z' j)] [∀ j, NormedSpace ℝ (Z' j)] [∀ j, FiniteDimensional ℝ (Z' j)]
    [∀ j, NormedAddCommGroup (F' j)] [∀ j, NormedSpace ℝ (F' j)] [∀ j, FiniteDimensional ℝ (F' j)]
    (cover : ∀ x, ∃ i, x∈(C i).target) (tests : ∀ j, Test C E (Z' j) (F' j)) :
    (⋂ j, regular (tests j)) ∈ residual (Embeddings C E) :=
  ResidualIncidence.simultaneously _ (fun j => (open_dense cover (tests j)).1)
    (fun j => (open_dense cover (tests j)).2)

end Crossings.ResidualEmbeddingTests
