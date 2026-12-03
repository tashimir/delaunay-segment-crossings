-- Smooth gluing of finitely many local radial graphs.
import Crossings.SmoothPerturbationGerms

noncomputable section
namespace Crossings.SmoothPolarGluing
open Set Function Filter
open scoped Topology Manifold ContDiff

variable {D H M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace H] (I : ModelWithCorners ℝ D H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι]

private theorem weight (p : M) (U : Set M) (op : IsOpen U) (inside : p∈U) :
    ∃ χ : M→ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ χ ∧ (∀ x, χ x∈Icc 0 1) ∧
      χ =ᶠ[𝓝 p] 1 ∧ tsupport χ⊆U := by
  have dis : Disjoint Uᶜ ({p}:Set M) := disjoint_singleton_right.mpr (fun h => h inside)
  obtain ⟨χ,zero,one,rng⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    op.isClosed_compl isClosed_singleton dis (n:=(⊤:ℕ∞))
  refine ⟨χ,χ.contMDiff,rng,?_,?_⟩
  · change ∀ᶠ z in 𝓝 p, χ z=1
    simpa only [nhdsSet_singleton] using one
  · intro z hz
    by_contra outside
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (zero.filter_mono (nhds_le_nhdsSet (show z∈Uᶜ from outside)))) hz

theorem glue (p : ι→M) (U : ι→Set M) (r : ι→M→ℝ)
    (op : ∀ i, IsOpen (U i)) (inside : ∀ i, p i∈U i)
    (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (smooth : ∀ i, ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (r i) (U i))
    (atContact : ∀ i, r i (p i)=2)
    (strict : ∀ i x, x∈U i → x≠p i → 2<r i x) :
    ∃ (χ : ι→M→ℝ) (R : M→ℝ),
      (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (χ i) ∧ (∀ x,χ i x∈Icc 0 1) ∧
        χ i =ᶠ[𝓝 (p i)] 1 ∧ tsupport (χ i) ⊆ U i) ∧
      R=(fun x => 3+∑ i, χ i x*(r i x-3)) ∧ ContMDiff I 𝓘(ℝ,ℝ) ∞ R ∧
      (∀ i, R =ᶠ[𝓝 (p i)] r i) ∧ (∀ x, x∉⋃ i,U i → R x=3) ∧
      (∀ x, 2≤R x) ∧ (∀ x, R x=2 ↔ x∈range p) ∧ ∀ x, x∉range p → 2<R x := by
  classical
  choose χ hs ran one sub using fun i => weight I (p i) (U i) (op i) (inside i)
  let Z (i : ι) (x : M) := χ i x*(r i x-3)
  let R (x : M) : ℝ := 3+∑ i,Z i x
  have cz (i : ι) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (Z i) := by
    intro x
    by_cases hx : x∈U i
    · exact (hs i x).mul (((smooth i x hx).contMDiffAt ((op i).mem_nhds hx)).sub contMDiffAt_const)
    · have off : x∉tsupport (χ i) := fun h => hx (sub i h)
      apply contMDiffAt_const.congr_of_eventuallyEq (f:=fun _ => (0:ℝ))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with y hy
      simp [Z,hy]
  have vanished (i : ι) {x : M} (hx : x∉U i) : Z i x=0 := by
    have off : x∉tsupport (χ i) := fun h => hx (sub i h)
    have val := (notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds
    simp [Z,val]
  have single (i : ι) {x : M} (hx : x∈U i) : R x=3+χ i x*(r i x-3) := by
    dsimp [R]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      exact vanished j (fun hj => disjoint_left.mp (apart hji) hj hx)
    · simp
  have agree (i : ι) : R =ᶠ[𝓝 (p i)] r i := by
    filter_upwards [(op i).mem_nhds (inside i),one i] with x hx active
    rw [single i hx,show χ i x=1 from active]
    ring
  have outside (x : M) (hx : x∉⋃ i,U i) : R x=3 := by
    simp [R, Finset.sum_eq_zero (fun i _ => vanished i (fun h => hx (mem_iUnion.mpr ⟨i,h⟩)))]
  have free (x : M) (ne : x∉range p) : 2<R x := by
    by_cases hit : x∈⋃ i,U i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hit
      have above := strict i x hi (fun eq => ne ⟨i,eq.symm⟩)
      rw [single i hi]
      by_cases z : χ i x=0
      · rw [z]; norm_num
      · have pos := lt_of_le_of_ne (ran i x).1 (Ne.symm z)
        nlinarith [(ran i x).2,mul_pos pos (sub_pos.mpr above)]
    · rw [outside x hit]; norm_num
  have boundary (x : M) (mem : x∈range p) : R x=2 := by
    obtain ⟨i,rfl⟩ := mem
    exact (agree i).eq_of_nhds.trans (atContact i)
  refine ⟨χ,R,fun i => ⟨hs i,ran i,one i,sub i⟩,rfl,
    contMDiff_const.add (contMDiff_finsetSum (fun i _ => cz i)),agree,outside,?_,?_,free⟩
  · intro x
    by_cases hx : x∈range p
    · exact (boundary x hx).ge
    · exact (free x hx).le
  · intro x
    exact ⟨fun eq => by_contra fun hx => (free x hx).ne' eq, boundary x⟩

end Crossings.SmoothPolarGluing
