-- Measurability of the actual simplex hit counts for a measurable indexed triangulation rule on the supported samples.
import Crossings.InterfaceCone
import Crossings.WindowWalk

noncomputable section

namespace Crossings.MeasurableSimplices

open Set Metric MeasureTheory Crossings.SegmentCount Crossings.WindowWalk
open scoped Topology Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sampledVertices {n : ℕ} (I : Finset (Fin n)) (ω : Fin n → E) : Finset E := by
  classical
  exact I.image ω

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem mem_sampledVertices {n : ℕ} {I : Finset (Fin n)} {ω : Fin n → E} {x : E} :
    x ∈ sampledVertices I ω ↔ ∃ i ∈ I, ω i = x := by
  classical
  exact Finset.mem_image

theorem isOpen_closed_simplex_hits {n : ℕ} (I : Finset (Fin n)) {D : Set E} (hD : IsOpen D) :
    IsOpen {ω : Fin n → E | (simplex (sampledVertices I ω) ∩ D).Nonempty} := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro ω ⟨x,hx,hxD⟩
  obtain ⟨ι, _, w, z, hw, hsum, hz, hbary⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose i hi heq using fun j => mem_sampledVertices.mp (hz j)
  let f (u : Fin n → E) := ∑ j, w j • u (i j)
  have hf : Continuous f := continuous_finsetSum _ (fun j _ => continuous_const.smul (continuous_apply _))
  have hfx : f ω = x := by simpa only [f,heq] using hbary
  apply Filter.mem_of_superset (hf.continuousAt.preimage_mem_nhds (hD.mem_nhds (hfx ▸ hxD)))
  intro u hu
  exact ⟨f u, (convex_convexHull ℝ _).sum_mem (fun j _ => hw j) hsum
    (fun j _ => subset_convexHull ℝ _ (mem_sampledVertices.mpr ⟨i j,hi j,rfl⟩)), hu⟩

private theorem ball_perturbed_about {S T : Set E} {x : E} {r ε : ℝ}
    (hr : 0 < r) (hT : T.Finite) (hball : closedBall x r ⊆ convexHull ℝ S)
    (hpert : ∀ a ∈ S, ∃ b ∈ T, ‖a-b‖ ≤ ε) :
    closedBall x (r-ε) ⊆ convexHull ℝ T := by
  have hs : closedBall (0:E) r ⊆ convexHull ℝ ((-x) +ᵥ S) := by
    rw [convexHull_vadd]
    intro y hy
    refine ⟨x+y, hball ?_, ?_⟩
    · simpa [mem_closedBall,dist_eq_norm] using hy
    · change -x+(x+y) = y
      abel
  have hp : ∀ a ∈ (-x) +ᵥ S, ∃ b ∈ (-x) +ᵥ T, ‖a-b‖ ≤ ε := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,hd⟩ := hpert a ha
    exact ⟨-x+b, ⟨b,hb,rfl⟩, by simpa [vadd_eq_add] using hd⟩
  have h := closedBall_subset_convexHull_of_perturbation hr (hT.image _) hs hp
  change closedBall (0:E) (r-ε) ⊆ convexHull ℝ ((-x) +ᵥ T) at h
  rw [convexHull_vadd] at h
  intro y hy
  have hxy : -x + y ∈ closedBall (0:E) (r-ε) := by
    simpa [mem_closedBall,dist_eq_norm,sub_eq_add_neg,add_comm] using hy
  obtain ⟨z,hz,heq⟩ := h hxy
  exact (add_left_cancel (show -x+z = -x+y from heq)) ▸ hz

theorem isOpen_interior_simplex_hits {n : ℕ} (I : Finset (Fin n)) (D : Set E) :
    IsOpen {ω : Fin n → E | (interior (simplex (sampledVertices I ω)) ∩ D).Nonempty} := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro ω ⟨x,hx,hxD⟩
  obtain ⟨r,hr,hin⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hcoord (i : Fin n) : ∀ᶠ u in 𝓝 ω, dist (u i) (ω i) < r/2 :=
    (Metric.tendsto_nhds.mp (show Filter.Tendsto (fun u : Fin n → E => u i) (𝓝 ω) (𝓝 (ω i))
      from (continuous_apply i).continuousAt)) _ (half_pos hr)
  filter_upwards [Filter.eventually_all.mpr hcoord] with u hu
  have hp : ∀ a ∈ (sampledVertices I ω : Set E), ∃ b ∈ (sampledVertices I u : Set E), ‖a-b‖ ≤ r/2 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_sampledVertices.mp ha
    exact ⟨u i,mem_sampledVertices.mpr ⟨i,hi,rfl⟩,by simpa [← dist_eq_norm,dist_comm] using (hu i).le⟩
  exact ⟨x,mem_interior_iff_mem_nhds.mpr (Metric.nhds_basis_closedBall.mem_iff.mpr
    ⟨r-r/2, by linarith, ball_perturbed_about hr (sampledVertices I u).finite_toSet hin hp⟩),hxD⟩

variable [MeasurableSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in

theorem measurable_indexed_hit_count {ι : Type*} [Fintype ι] {n : ℕ} {V : Set E}
    (I : ι → Finset (Fin n)) (selected : (Fin n → E) → Finset ι)
    (cells : (Fin n → E) → Finset (Finset E))
    (hm : ∀ i, MeasurableSet {ω : samplesIn V n | i ∈ selected ω.1})
    (representation : ∀ ω ∈ samplesIn V n, ∀ s, s ∈ cells ω ↔
      ∃ i ∈ selected ω, sampledVertices (I i) ω = s)
    (distinct : ∀ ω ∈ samplesIn V n, Set.InjOn (fun i => sampledVertices (I i) ω) (selected ω : Set ι))
    (region : Finset E → Set E) (D : Set E)
    (test : ∀ i, MeasurableSet {ω : Fin n → E | (region (sampledVertices (I i) ω) ∩ D).Nonempty}) :
    Measurable (fun ω : samplesIn V n => ((hits (cells ω.1) region D).card : ℝ)) := by
  classical
  let s (i : ι) : Set (samplesIn V n) :=
    {ω | i ∈ selected ω.1 ∧ (region (sampledVertices (I i) ω.1) ∩ D).Nonempty}
  have hs (i : ι) : MeasurableSet (s i) := (hm i).inter ((test i).preimage measurable_subtype_coe)
  have heq (ω : samplesIn V n) :
      ((hits (cells ω.1) region D).card : ℝ) = ∑ i, (s i).indicator (fun _ => (1:ℝ)) ω := by
    let f := fun i => sampledVertices (I i) ω.1
    let L := Finset.univ.filter (fun i => ω ∈ s i)
    have hset : hits (cells ω.1) region D = L.image f := by
      ext v
      constructor
      · intro hv
        obtain ⟨hc,hh⟩ := Finset.mem_filter.mp hv
        obtain ⟨i,hi,rfl⟩ := (representation _ ω.2 _).mp hc
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hh⟩,rfl⟩
      · intro hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hi',hh⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨(representation _ ω.2 _).mpr ⟨i,hi',rfl⟩,hh⟩
    rw [hset,Finset.card_image_of_injOn (distinct _ ω.2 |>.mono
      (show (L : Set ι) ⊆ selected ω.1 from fun i hi => ((Finset.mem_filter.mp hi).2).1))]
    simpa only [Set.indicator,L] using Finset.natCast_card_filter (R:=ℝ) (fun i => ω ∈ s i) Finset.univ
  simp_rw [heq]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (hs i))

theorem measurable_ball_and_segment_counts [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} [Fintype ι] {n : ℕ} {V : Set E}
    (I : ι → Finset (Fin n)) (selected : (Fin n → E) → Finset ι)
    (cells : (Fin n → E) → Finset (Finset E))
    (hm : ∀ i, MeasurableSet {ω : samplesIn V n | i ∈ selected ω.1})
    (representation : ∀ ω ∈ samplesIn V n, ∀ s, s ∈ cells ω ↔
      ∃ i ∈ selected ω, sampledVertices (I i) ω = s)
    (distinct : ∀ ω ∈ samplesIn V n, Set.InjOn (fun i => sampledVertices (I i) ω) (selected ω : Set ι)) :
    (∀ y r, Measurable (fun ω : samplesIn V n => ((hits (cells ω.1) simplex (ball y r)).card : ℝ))) ∧
    ∀ a b, Measurable (fun ω : samplesIn V n =>
      ((hits (cells ω.1) (fun s => interior (simplex s)) (segment ℝ a b)).card : ℝ)) := by
  constructor
  · intro y r
    exact measurable_indexed_hit_count I selected cells hm representation distinct _ _ fun i =>
      (isOpen_closed_simplex_hits (I i) isOpen_ball).measurableSet
  · intro a b
    exact measurable_indexed_hit_count I selected cells hm representation distinct _ _ fun i =>
      (isOpen_interior_simplex_hits (I i) (segment ℝ a b)).measurableSet

end Crossings.MeasurableSimplices
