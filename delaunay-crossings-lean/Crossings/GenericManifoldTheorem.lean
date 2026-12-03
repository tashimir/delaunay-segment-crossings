-- The generic crossing estimate on a compact smooth manifold without boundary.
import Crossings.GenericCrossings
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
namespace Crossings.GenericManifoldTheorem

open Set Filter Function Topology Secant SmoothEmbeddingSpace PhysicalResidual
open scoped Topology ContDiff Manifold

variable {δ d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Site δ) X]

theorem exists_chart_cover [CompactSpace X] :
    ∃ S : Finset X, ∀ x : X, ∃ i : S, x∈(chartAt (Site δ) i.val).source := by
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (chartAt (Site δ) x).source)
      (fun x => (chartAt (Site δ) x).open_source)
      (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩)
  exact ⟨S,fun x => by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩⟩

def chart {S : Finset X} (i : S) : OpenPartialHomeomorph (Site δ) X :=
  (chartAt (Site δ) (i:X)).symm

variable [IsManifold 𝓘(ℝ,Site δ) ∞ X]

theorem smooth_iff {S : Finset X} (cov : ∀ x : X, ∃ i : S, x∈(chartAt (Site δ) i.val).source)
    (f : X → Site d) :
    ContMDiff 𝓘(ℝ,Site δ) 𝓘(ℝ,Site d) ∞ f ↔
    ∀ i : S, ContDiffOn ℝ ∞ (fun w => f (chart (δ:=δ) i w)) (chart (δ:=δ) i).source := by
  constructor
  · intro hf i
    apply contMDiffOn_iff_contDiffOn.mp
    exact hf.comp_contMDiffOn (contMDiffOn_chart_symm (I:=𝓘(ℝ,Site δ)) (x:=i.val))
  · intro h x
    obtain ⟨i,hi⟩ := cov x
    let e := chartAt (Site δ) i.val
    have A : ContMDiffAt 𝓘(ℝ,Site δ) 𝓘(ℝ,Site d) ∞ (fun y => f (e.symm y)) (e x) :=
      contMDiffAt_iff_contDiffAt.mpr ((h i).contDiffAt (e.open_target.mem_nhds (e.map_source hi)))
    have B : ContMDiffAt 𝓘(ℝ,Site δ) 𝓘(ℝ,Site δ) ∞ e x :=
      (contMDiffOn_chart (I:=𝓘(ℝ,Site δ)) (x:=i.val)).contMDiffAt (e.open_source.mem_nhds hi)
    apply (A.comp x B).congr_of_eventuallyEq
    exact (e.eventually_left_inverse hi).mono (fun y hy => (congrArg f hy).symm)

private theorem chart_bijective (i : X) {u : Site δ} (hu : u∈(chartAt (Site δ) i).target) :
    Bijective (mfderiv 𝓘(ℝ,Site δ) 𝓘(ℝ,Site δ) (chartAt (Site δ) i).symm u) := by
  let I := 𝓘(ℝ,Site δ)
  have t : u∈(extChartAt I i).target := by
    rw [extChartAt,OpenPartialHomeomorph.extend_target,I.range_eq_univ,inter_univ]
    exact hu
  have hi := (isInvertible_mfderivWithin_extChartAt_symm (I:=I) t).bijective
  rw [I.range_eq_univ,mfderivWithin_univ] at hi
  exact hi

private theorem injective_at_chart (f : X → Site d)
    (hf : ContMDiff 𝓘(ℝ,Site δ) 𝓘(ℝ,Site d) ∞ f) (i : X) {u : Site δ}
    (hu : u∈(chartAt (Site δ) i).target) :
    Injective (fderiv ℝ (fun w => f ((chartAt (Site δ) i).symm w)) u) ↔
    Injective (mfderiv 𝓘(ℝ,Site δ) 𝓘(ℝ,Site d) f ((chartAt (Site δ) i).symm u)) := by
  let I := 𝓘(ℝ,Site δ)
  let e := chartAt (Site δ) i
  have diff : MDifferentiableAt I I e.symm u :=
    ((contMDiffOn_chart_symm (I:=I) (n:=∞) (x:=i)).contMDiffAt (e.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
  have J := chart_bijective i hu
  have eq : fderiv ℝ (fun w => f (e.symm w)) u =
      (mfderiv I 𝓘(ℝ,Site d) f (e.symm u)).comp (mfderiv I I e.symm u) :=
    by
      have hd := (hf (e.symm u)).mdifferentiableAt (by simp)
      rw [← mfderiv_comp u hd diff]
      rw [mfderiv,ite_eq_left (hd.comp u diff),I.range_eq_univ,fderivWithin_univ]
      rfl
  rw [eq]
  constructor
  · intro inj v w eq
    obtain ⟨a,rfl⟩ := J.2 v
    obtain ⟨b,rfl⟩ := J.2 w
    exact congrArg _ (inj eq)
  · intro inj
    exact inj.comp J.1

theorem immersion_iff {S : Finset X} (cov : ∀ x : X, ∃ i : S, x∈(chartAt (Site δ) i.val).source)
    (f : X → Site d) (hf : ContMDiff 𝓘(ℝ,Site δ) 𝓘(ℝ,Site d) ∞ f) :
    (∀ x, Injective (mfderiv 𝓘(ℝ,Site δ) 𝓘(ℝ,Site d) f x)) ↔
    ∀ (i : S) u, u∈(chart (δ:=δ) i).source → Injective (fderiv ℝ (fun y => f (chart (δ:=δ) i y)) u) := by
  constructor
  · intro h i u hu
    exact (injective_at_chart f hf i.val hu).mpr (h _)
  · intro h x
    obtain ⟨i,hi⟩ := cov x
    let e := chartAt (Site δ) i.val
    have inj := (injective_at_chart f hf i.val (e.map_source hi)).mp (h i (e x) (e.map_source hi))
    change Injective (mfderiv 𝓘(ℝ,Site δ) 𝓘(ℝ,Site d) f (e.symm (e x))) at inj
    rwa [e.left_inv hi] at inj

def centers (δ : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Site δ) X] [CompactSpace X] :
    Finset X := Classical.choose (exists_chart_cover (δ:=δ) (X:=X))

omit [IsManifold 𝓘(ℝ,Site δ) ∞ X] in
theorem covers [CompactSpace X] (x : X) :
    ∃ i : centers δ X, x∈(chartAt (Site δ) i.val).source :=
  Classical.choose_spec (exists_chart_cover (δ:=δ) (X:=X)) x

structure SmoothEmbedding (δ d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Site δ) X] where
  f : X → Site d
  smooth : ContMDiff 𝓘(ℝ,Site δ) 𝓘(ℝ,Site d) ∞ f
  embedding : IsEmbedding f
  full : affineSpan ℝ (range f)=⊤
  immersion : ∀ x, Injective (mfderiv 𝓘(ℝ,Site δ) 𝓘(ℝ,Site d) f x)

variable [CompactSpace X]

def coordinates : SmoothEmbedding δ d X ≃ Embeddings (chart (δ:=δ) (S:=centers δ X)) (Site d) where
  toFun p := ⟨⟨p.f,(smooth_iff (covers (δ:=δ)) p.f).mp p.smooth⟩,
     p.embedding,p.full,(immersion_iff (covers (δ:=δ)) p.f p.smooth).mp p.immersion⟩
  invFun p :=
    let sm := (smooth_iff (covers (δ:=δ)) p.val.f).mpr p.val.smooth
    ⟨p.val.f,sm,p.property.1,p.property.2.1,(immersion_iff (covers (δ:=δ)) p.val.f sm).mpr p.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance embeddingTopology : TopologicalSpace (SmoothEmbedding δ d X) :=
  TopologicalSpace.induced (coordinates (δ:=δ) (d:=d) (X:=X)) inferInstance

def coordinateHomeomorph : SmoothEmbedding δ d X ≃ₜ Embeddings (chart (δ:=δ) (S:=centers δ X)) (Site d) :=
  coordinates.toHomeomorphOfIsInducing ⟨rfl⟩

private theorem pull_residual {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) {P : B → Prop} (h : ∀ᶠ q in residual B, P q) : ∀ᶠ p in residual A, P (e p) := by
  obtain ⟨S,op,de,count,sub⟩ := mem_residual_iff.mp h
  let _ : Countable S := count
  have all : ∀ᶠ p in residual A, ∀ t : S, e p∈t.val := eventually_countable_forall.mpr
    (fun t => residual_of_dense_open ((op _ t.property).preimage e.continuous)
      ((de _ t.property).preimage e.isOpenMap))
  filter_upwards [all] with p hp
  exact sub (fun t ht => hp ⟨t,ht⟩)

section Principal

variable {l k : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (Site (l+1)) Y] [IsManifold 𝓘(ℝ,Site (l+1)) ∞ Y]

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ,Site (l+1)) ∞ Y] in
private theorem source_nonempty (base : SmoothEmbedding (l+1) (k+1) Y) : Nonempty Y := by
  classical
  by_contra empty
  have no : range base.f=∅ := eq_empty_iff_forall_notMem.mpr (fun _ ⟨y,_⟩ => empty ⟨y⟩)
  have full := base.full
  rw [no,AffineSubspace.span_empty] at full
  exact bot_ne_top full

theorem manifold_generic (dim : l+1 < k+1) (base : SmoothEmbedding (l+1) (k+1) Y) :
    ∀ᶠ p in residual (SmoothEmbedding (l+1) (k+1) Y),
      FixedEmbeddingTests.CommonWalk (range p.f) (l+1) := by
  classical
  let _ := source_nonempty base
  let C := chart (δ:=l+1) (S:=centers (l+1) Y)
  have result := GenericCrossings.generic C (covers (δ:=l+1)) dim
  exact pull_residual coordinateHomeomorph result

end Principal

open MeasureTheory MeasureTheory.Measure Metric

theorem theorem_1_1 {D h : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Site h) M] [IsManifold 𝓘(ℝ,Site h) ∞ M] (positive : 0<h) (dim : h<D)
    (base : SmoothEmbedding h D M) :
    ∀ᶠ p in residual (SmoothEmbedding h D M),
    let V := range p.f
    ∃ G : Set (Site D), IsOpen G ∧ G ⊆ interior (convexHull ℝ V) ∧
      (∀ ε : ℝ, 0<ε → ∃ c : ℕ → Site D, ∃ r : ℕ → ℝ,
        (∀ i, 0<r i) ∧ interior (convexHull ℝ V) \ G ⊆ ⋃ i, ball (c i) (r i) ∧
        Summable (fun i => r i^(D-1)) ∧ (∑' i, r i^(D-1))<ε) ∧
      (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0<m → 0<M →
        ∃ B > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection V D)
          (μ : Measure (Site D)) [IsProbabilityMeasure μ], SamplingLaw.OnSupport V h μ m M →
          ∀ n ≥ N, ∀ a b : Site D, segment ℝ a b ⊆ Q →
          RegularTheorem.expected rule μ n a b ≤ B*(1+dist a b*(n:ℝ)^(1/(h:ℝ)))) ∧
      ∀ᵐ q : Site D × Site D ∂(volume.prod volume),
        q.1∈interior (convexHull ℝ V) → q.2∈interior (convexHull ℝ V) →
        segment ℝ q.1 q.2 ⊆ G ∧ GeometricInterfaceWalk.PairEstimate V h q.1 q.2 := by
  cases h with
  | zero => omega
  | succ l =>
    cases D with
    | zero => omega
    | succ k =>
      let _ := source_nonempty base
      let C := chart (δ:=l+1) (S:=centers (l+1) M)
      exact pull_residual coordinateHomeomorph (GenericCrossings.generic_with_covers C (covers (δ:=l+1)) dim)

end Crossings.GenericManifoldTheorem
