-- Smooth perturbations of an embedding into a vector space can be localized independently at finitely many distinct points of the source.
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Separation.Hausdorff

noncomputable section

namespace Crossings.SmoothPerturbationGerms

open Set Filter Function
open scoped Topology Manifold ContDiff

variable {D H M F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace H] (I : ModelWithCorners ℝ D H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem localize (p : M) {U : Set M} (hU : IsOpen U) (hp : p∈U)
    (Y : M → F) (hY : ContMDiffOn I 𝓘(ℝ,F) ∞ Y U) :
    ∃ Z : M → F, ContMDiff I 𝓘(ℝ,F) ∞ Z ∧ Z =ᶠ[𝓝 p] Y ∧ tsupport Z ⊆ U := by
  have hd : Disjoint Uᶜ ({p} : Set M) := Set.disjoint_singleton_right.mpr (fun h => h hp)
  obtain ⟨χ,zero,one,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    hU.isClosed_compl isClosed_singleton hd (n:=(⊤ : ℕ∞))
  have near1 : ∀ᶠ z in 𝓝 p, χ z=1 := by simpa only [nhdsSet_singleton] using one
  have near0 (z : M) (hz : z∉U) : (fun w => χ w • Y w) =ᶠ[𝓝 z] 0 := by
    filter_upwards [zero.filter_mono (nhds_le_nhdsSet (show z∈Uᶜ from hz))] with w hw
    simp [hw]
  refine ⟨fun w => χ w • Y w,?_,near1.mono (fun w hw => by simp [hw]),?_⟩
  · intro z
    by_cases hz : z∈U
    · exact (χ.contMDiff.contMDiffAt).smul ((hY z hz).contMDiffAt (hU.mem_nhds hz))
    · exact contMDiffAt_const.congr_of_eventuallyEq (near0 z hz)
  · intro z hz
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.mpr (near0 z h)) hz

theorem finite_localize {ι : Type*} [Fintype ι] (p : ι → M) (distinct : Injective p)
    (U : ι → Set M) (openU : ∀ i, IsOpen (U i)) (inU : ∀ i, p i ∈ U i)
    (Y : ι → M → F) (smooth : ∀ i, ContMDiffOn I 𝓘(ℝ,F) ∞ (Y i) (U i)) :
    ∃ Z : ι → M → F, (∀ i, ContMDiff I 𝓘(ℝ,F) ∞ (Z i) ∧ Z i =ᶠ[𝓝 (p i)] Y i ∧
      tsupport (Z i) ⊆ U i) ∧ Pairwise (fun i j => Disjoint (tsupport (Z i)) (tsupport (Z j))) ∧
      ContMDiff I 𝓘(ℝ,F) ∞ (fun z => ∑ i, Z i z) ∧
      ∀ i, (fun z => ∑ j, Z j z) =ᶠ[𝓝 (p i)] Y i := by
  classical
  obtain ⟨O,hO,dis⟩ := (Set.finite_range p).t2_separation
  let T i := U i ∩ O (p i)
  have ht i : IsOpen (T i) := (openU i).inter (hO (p i)).2
  have pt i : p i ∈ T i := ⟨inU i,(hO (p i)).1⟩
  choose Z hZ agree incl using fun i =>
    localize I (p i) (ht i) (pt i) (Y i) ((smooth i).mono (inter_subset_left : T i ⊆ U i))
  have disj {i j : ι} (hij : i≠j) : Disjoint (T i) (T j) :=
    (dis (mem_range_self _) (mem_range_self _) (distinct.ne hij)).mono inter_subset_right inter_subset_right
  refine ⟨Z,fun i => ⟨hZ i,agree i,(incl i).trans inter_subset_left⟩,
    fun i j hij => (disj hij).mono (incl i) (incl j),contMDiff_finsetSum (fun i _ => hZ i),?_⟩
  intro i
  have other (j : ι) : ∀ᶠ z in 𝓝 (p i), j≠i → Z j z=0 := by
    by_cases h : j=i
    · exact Eventually.of_forall (fun _ hn => False.elim (hn h))
    · have off : p i ∉ tsupport (Z j) :=
        fun hmem => Set.disjoint_left.mp (disj (Ne.symm h)) (pt i) (incl j hmem)
      exact (notMem_tsupport_iff_eventuallyEq.mp off).mono fun z hz _ => hz
  filter_upwards [eventually_all.mpr other,agree i] with z hz hzi
  rw [Finset.sum_eq_single i]
  · exact hzi
  · exact fun j _ hji => hz j hji
  · simp

end Crossings.SmoothPerturbationGerms
