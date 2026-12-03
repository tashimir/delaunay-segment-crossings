-- Smooth maps in a fixed atlas, with compact-open convergence of all chart derivatives.
import Crossings.EmbeddingVariations
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
namespace Crossings.SmoothEmbeddingSpace

open Set Filter Function Topology
open scoped ContDiff Topology

variable {D X ι E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Map (C : ι → OpenPartialHomeomorph D X) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  f : X → E
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z => f (C i z)) (C i).source

variable {C : ι → OpenPartialHomeomorph D X}

def jet (f : Map C E) (i : ι) (r : ℕ) : C((C i).source, D [×r]→L[ℝ] E) where
  toFun z := iteratedFDeriv ℝ r (fun w => f.f (C i w)) z
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (ContinuousOn.continuousOn_iteratedFDeriv (f.smooth i) (C i).open_source (by simp))

instance mapTopology : TopologicalSpace (Map C E) :=
  ⨅ i, ⨅ r : ℕ, TopologicalSpace.induced (fun f : Map C E => jet f i r) inferInstance

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem map_continuous_iff {P : Type*} [TopologicalSpace P] (f : P → Map C E) :
    Continuous f ↔ ∀ i r, Continuous (fun p => jet (f p) i r) := by
  change Continuous[_, ⨅ i, ⨅ r : ℕ,
    TopologicalSpace.induced (fun f : Map C E => jet f i r) inferInstance] f ↔ _
  simp only [continuous_iInf_rng,continuous_induced_rng,comp_def]

omit [FiniteDimensional ℝ E] in

theorem eval_jet (i : ι) (r : ℕ) :
    Continuous (fun z : Map C E × (C i).source => jet z.1 i r z.2) := by
  let _ : LocallyCompactSpace (C i).source := (C i).open_source.locallyCompactSpace
  have cj := ((map_continuous_iff (E:=E) (C:=C) id).mp continuous_id) i r
  exact continuous_eval.comp ((cj.comp continuous_fst).prodMk continuous_snd)

def perturb (f : Map C E) {N : ℕ} (Y : Fin N → Map C E) (b : Fin N → ℝ) : Map C E where
  f x := f.f x + ∑ j, b j • (Y j).f x
  smooth i := (f.smooth i).add <| ContDiffOn.sum fun j _ => contDiffOn_const.smul ((Y j).smooth i)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
private theorem perturb_jet (f : Map C E) {N : ℕ} (Y : Fin N → Map C E)
    (i : ι) (r : ℕ) (b : Fin N → ℝ) (z : (C i).source) :
    jet (perturb f Y b) i r z = jet f i r z + ∑ j, b j • jet (Y j) i r z := by
  have one (g : Map C E) : ContDiffAt ℝ r (fun w => g.f (C i w)) z.val :=
    ((g.smooth i).of_le (by simp)).contDiffAt ((C i).open_source.mem_nhds z.property)
  have term (j : Fin N) : ContDiffAt ℝ r (fun w => b j • (Y j).f (C i w)) z.val :=
    contDiffAt_const.smul (one _)
  change iteratedFDeriv ℝ r (fun w => f.f (C i w)+∑ j, b j • (Y j).f (C i w)) z.val = _
  rw [fun_iteratedFDeriv_add_apply (one f) (ContDiffAt.sum fun j _ => term j),
    iteratedFDeriv_fun_sum_apply (fun j _ => term j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact iteratedFDeriv_const_smul_apply' (one (Y j))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem perturb_continuous (f : Map C E) {N : ℕ} (Y : Fin N → Map C E) :
    Continuous (perturb f Y) := by
  apply (map_continuous_iff _).mpr
  intro i r
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (Fin N → ℝ) × (C i).source => jet (perturb f Y z.1) i r z.2)
  simp_rw [perturb_jet]
  exact ((jet f i r).continuous.comp continuous_snd).add (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_fst).smul ((jet (Y j) i r).continuous.comp continuous_snd))

def Admissible (f : Map C E) : Prop :=
  IsEmbedding f.f ∧ affineSpan ℝ (range f.f)=⊤ ∧
  ∀ i z, z∈(C i).source → Injective (fderiv ℝ (fun w => f.f (C i w)) z)

abbrev Embeddings (C : ι → OpenPartialHomeomorph D X) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] := {f : Map C E // Admissible f}

theorem stable [CompactSpace X] (cover : ∀ x, ∃ i, x∈(C i).target)
    (f : Embeddings C E) {N : ℕ} (Y : Fin N → Map C E) :
    ∀ᶠ b in 𝓝 (0:Fin N → ℝ), Admissible (perturb f.val Y b) := by
  classical
  let g := f.val.f
  let V := range g
  have emb : IsEmbedding g := f.property.1
  let e : X ≃ₜ V := emb.toHomeomorph
  have coe (x : X) : (e x:E)=g x := rfl
  let A : Crossings.RegularManifold.EmbeddedAtlas D V ι := {
    chart := fun i => (C i).transHomeomorph e
    cover := fun p => by
      obtain ⟨i,hi⟩ := cover (e.symm p)
      exact ⟨i,hi⟩
    smooth := fun i => (f.val.smooth i).of_le (by simp)
    immersion := f.property.2.2 }
  let Z (i : Fin N) (x:V) := (Y i).f (e.symm x)
  have fields (i : Fin N) (j : ι) :
      ContDiffOn ℝ 1 (fun w => Z i (A.chart j w)) (A.chart j).source := by
    change ContDiffOn ℝ 1 (fun w => (Y i).f (e.symm (e (C j w)))) (C j).source
    simpa only [e.symm_apply_apply] using ((Y i).smooth j).of_le (show (1:WithTop ℕ∞)≤∞ by simp)
  have comp : IsCompact V := isCompact_range emb.continuous
  filter_upwards [EmbeddingVariations.small_parameters A comp f.property.2.1 Z fields] with b hb
  let F (x : V) := (x:E)+∑ i, b i • Z i x
  have eq : (perturb f.val Y b).f = F ∘ e := by
    funext x
    simp only [perturb,F,Z,comp_apply,e.symm_apply_apply,coe,g]
  refine ⟨eq ▸ hb.1.comp e.isEmbedding,?_,?_⟩
  · rw [eq,range_comp,e.surjective.range_eq,image_univ]
    exact hb.2.1
  · intro j z hz
    have he : (fun w => (perturb f.val Y b).f (C j w)) = fun w => F (A.chart j w) := by
      rw [eq]
      rfl
    rw [he]
    exact hb.2.2 j z hz

theorem family [CompactSpace X] (cover : ∀ x, ∃ i, x∈(C i).target)
    (f : Embeddings C E) {N : ℕ} (Y : Fin N → Map C E) :
    ∃ b : (Fin N → ℝ) → Embeddings C E, b 0=f ∧ ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 (0:Fin N → ℝ), (b a).val=perturb f.val Y a := by
  classical
  let b (a : Fin N → ℝ) : Embeddings C E :=
    if h : Admissible (perturb f.val Y a) then ⟨_,h⟩ else f
  have eq : ∀ᶠ a in 𝓝 (0:Fin N → ℝ), (b a).val=perturb f.val Y a := by
    filter_upwards [stable cover f Y] with a ha
    simp [b,ha]
  have at0 : perturb f.val Y 0=f.val := by
    cases f with | mk f hf =>
      cases f
      simp [perturb]
  refine ⟨b,Subtype.ext ((mem_of_mem_nhds eq).trans at0),?_,eq⟩
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  exact (perturb_continuous f.val Y).continuousAt.congr_of_eventuallyEq eq

end Crossings.SmoothEmbeddingSpace
