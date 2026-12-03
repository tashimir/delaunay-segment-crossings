-- Segment estimates on the union of the regular domain and the open neighbourhoods covered by ordinary two-sided windows.
import Crossings.MixedWindowWalk
import Crossings.InterfaceTheorem

noncomputable section

namespace Crossings.GenericInterfaceWalk

open Set MeasureTheory MeasureTheory.Measure Crossings.Secant Crossings.RegularManifold
open Crossings.InterfaceTheorem Crossings.RegularTheorem Crossings.SamplingLaw
open scoped Topology

variable {δ d : ℕ} {V : Set (Site d)}

theorem good_of_localWindow {q : Site d} {m M : ℝ} (H : LocalWindow V q δ m M) :
    q ∈ MixedWindowWalk.good V d δ m M := by
  obtain ⟨U,ho,hq,_,β,hβ,A,hA,bound⟩ := H
  exact MixedWindowWalk.of_uniform_window ho hβ hA bound hq

def domain {ι : Type*} (atlas : EmbeddedAtlas (Site δ) V ι) (m M : ℝ) :=
  regular atlas ∪ {q | LocalWindow V q δ m M}

theorem domain_isOpen {ι : Type*} (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (m M : ℝ) : IsOpen (domain atlas m M) := by
  refine (isOpen_regular atlas hV).union (isOpen_iff_mem_nhds.mpr ?_)
  intro x hx
  obtain ⟨U,ho,hx,hin,H⟩ := hx
  exact Filter.mem_of_superset (ho.mem_nhds hx) fun y hy => ⟨U,ho,hy,hin,H⟩

theorem domain_subset_good {ι : Type*} [Nonempty V] (atlas : EmbeddedAtlas (Site δ) V ι)
    (hV : IsCompact V) (hδ : 0 < δ) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    domain atlas m M ⊆ MixedWindowWalk.good V d δ m M := by
  refine union_subset ?_ (fun _ => good_of_localWindow)
  simpa only [Site,finrank_euclideanSpace_fin] using MixedWindowWalk.regular_subset_good atlas hV
    (by simpa only [Site,finrank_euclideanSpace_fin] using hδ) hm hM

theorem compact_bound {ι : Type*} [Nonempty V] (atlas : EmbeddedAtlas (Site δ) V ι)
    (hV : IsCompact V) (hδ : 0 < δ) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    {Q : Set (Site d)} (hQ : IsCompact Q) (hG : Q ⊆ domain atlas m M) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V d) (μ : Measure (Site d)) [IsProbabilityMeasure μ],
      OnSupport V δ μ m M → ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ Q →
      expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ))) :=
  MixedWindowWalk.compact_estimate hV.isClosed.measurableSet hQ
    (hG.trans (domain_subset_good atlas hV hδ hm hM))

theorem ae_segment_bound {k : ℕ} {V : Set (Site (k+1))} [Nonempty V] {ι : Type*}
    (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V) (hδ : 0 < δ)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hnull : μH[(k:ℝ)] (interior (convexHull ℝ V) \ domain atlas m M) = 0) :
    ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      p.1 ∈ interior (convexHull ℝ V) → p.2 ∈ interior (convexHull ℝ V) →
      ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (k+1)) (μ : Measure (Site (k+1)))
      [IsProbabilityMeasure μ], OnSupport V δ μ m M → ∀ n ≥ N,
        expected rule μ n p.1 p.2 ≤ C*(1+dist p.1 p.2*(n:ℝ)^(1/(δ:ℝ))) := by
  apply MixedWindowWalk.ae_segment_estimate hV.isClosed.measurableSet isOpen_interior
    (convex_convexHull ℝ V).interior
  exact measure_mono_null (sdiff_subset_sdiff_right (domain_subset_good atlas hV hδ hm hM)) hnull

end Crossings.GenericInterfaceWalk
