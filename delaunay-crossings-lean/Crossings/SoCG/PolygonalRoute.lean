-- Distinct simplices crossed by a fixed polygonal walk on one triangulation.
import Crossings.SoCG.GEN

noncomputable section
namespace Crossings.SoCG.PolygonalRoute
open Set Filter MeasureTheory MeasureTheory.Measure
open Secant (Site)
open GenericManifoldTheorem (SmoothEmbedding)
open SegmentCount WindowWalk MeasurableSimplices Occupancy
open scoped Manifold Topology ContDiff

def cells {d k : ℕ} (S : Finset (Finset (Site d))) (a b : Fin k → Site d) :=
  hits S (fun s => interior (simplex s)) (⋃ i, segment ℝ (a i) (b i))

theorem card_le_visits {d k : ℕ} (S : Finset (Finset (Site d))) (a b : Fin k → Site d) :
    (cells S a b).card ≤ ∑ i, (hits S (fun s => interior (simplex s)) (segment ℝ (a i) (b i))).card := by
  classical
  have eq : cells S a b = Finset.univ.biUnion (fun i => hits S
      (fun s => interior (simplex s)) (segment ℝ (a i) (b i))) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨hs,y,hy,hy'⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy'
      exact Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hs,y,hy,hi⟩⟩
    · intro hx
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hs,y,hy,hy'⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hs,y,hy,mem_iUnion.mpr ⟨i,hy'⟩⟩
  rw [eq]
  exact Finset.card_biUnion_le

theorem distinct_le_repeated {d k : ℕ} {V : Set (Site d)} (hV : MeasurableSet V)
    (rule : RegularTheorem.Selection V d) (μ : Measure (Site d)) [IsProbabilityMeasure μ]
    (support : μ Vᶜ=0) (n : ℕ) (a b : Fin k → Site d) :
    let unique := fun w => ((cells (rule.cells n w) a b).card:ℝ)
    let visits := fun (i : Fin k) w => ((hits (rule.cells n w)
      (fun s => interior (simplex s)) (segment ℝ (a i) (b i))).card:ℝ)
    Integrable unique (sampleLaw μ n) ∧
    (∫ w, unique w ∂sampleLaw μ n) ≤ (∫ w, ∑ i, visits i w ∂sampleLaw μ n) ∧
    (∫ w, ∑ i, visits i w ∂sampleLaw μ n) = ∑ i, RegularTheorem.expected rule μ n (a i) (b i) := by
  classical
  intro unique visits
  have vi i : Integrable (visits i) (sampleLaw μ n) :=
    GEN.integrable_count hV rule μ support n (a i) (b i)
  have vis := integrable_finsetSum Finset.univ (fun i _ => vi i)
  have subm := measurable_indexed_hit_count (fun I : Finset (Fin n) => I)
    (rule.index n) (rule.cells n) (rule.decision n) (rule.encodes n) (rule.distinct n)
    (fun s => interior (simplex s)) (⋃ i,segment ℝ (a i) (b i))
    (fun i => (isOpen_interior_simplex_hits i _).measurableSet)
  have m := (aemeasurable_restrict_of_measurable_subtype (f:=unique) (μ:=sampleLaw μ n)
    (measurableSet_samplesIn hV n) subm).aestronglyMeasurable
  rw [restrict_eq_self_of_ae_mem (ae_samplesIn μ support n)] at m
  have leq (w) : unique w ≤ ∑ i,visits i w := by
    dsimp [unique,visits]
    exact_mod_cast card_le_visits (rule.cells n w) a b
  have iu : Integrable unique (sampleLaw μ n) :=
    vis.mono' m (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact leq w)
  exact ⟨iu,integral_mono iu vis leq,integral_finsetSum _ (fun i _ => vi i)⟩

theorem generic_distinct_route {d δ : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Site δ) X] [IsManifold 𝓘(ℝ, Site δ) ∞ X]
    (hδ : 1≤δ) (hδd : δ<d) (base : SmoothEmbedding δ d X) :
    ∀ᶠ p in residual (SmoothEmbedding δ d X),
      ∃ G : Set (Site d), IsOpen G ∧ G ⊆ interior (convexHull ℝ (range p.f)) ∧
        μH[((d-1:ℕ):ℝ)] (interior (convexHull ℝ (range p.f)) \ G)=0 ∧
        ∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0<m → 0<M →
          ∃ C>(0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection (range p.f) d)
            (μ : Measure (Site d)) [IsProbabilityMeasure μ], SamplingLaw.OnSupport (range p.f) δ μ m M →
            ∀ n≥N, ∀ (k : ℕ) (a b : Fin k → Site d), (∀ i, segment ℝ (a i) (b i) ⊆ Q) →
            let count := fun w => ((cells (rule.cells n w) a b).card : ℝ)
            Integrable count (sampleLaw μ n) ∧
            (∫ w, count w ∂sampleLaw μ n) ≤ ∑ i, RegularTheorem.expected rule μ n (a i) (b i) ∧
            ∑ i, RegularTheorem.expected rule μ n (a i) (b i) ≤
              C*((k:ℝ)+(∑ i,dist (a i) (b i))*(n:ℝ)^(1/(δ:ℝ))) := by
  filter_upwards [perspective_polygonal_route hδ hδd base] with p hp
  obtain ⟨G,hG,hK,hnull,h⟩ := hp
  refine ⟨G,hG,hK,hnull,?_⟩
  intro Q sub compact m M hm hM
  obtain ⟨C,hC,N,est⟩ := h Q sub compact m M hm hM
  refine ⟨C,hC,N,?_⟩
  intro rule μ _ law n hn k a b ab count
  have V : MeasurableSet (range p.f) := (isCompact_range p.embedding.continuous).isClosed.measurableSet
  obtain ⟨iu,leq,eq⟩ := distinct_le_repeated V rule μ law.1 n a b
  exact ⟨iu,leq.trans_eq eq,est rule μ law n hn k a b ab⟩
end Crossings.SoCG.PolygonalRoute
