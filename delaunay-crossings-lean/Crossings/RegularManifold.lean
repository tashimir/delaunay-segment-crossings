-- Used in window estimates for regular contacts.
import Crossings.OrdinaryLocus
import Crossings.RegularLocus
import Crossings.SignedAtlas

noncomputable section

namespace Crossings.RegularManifold

open Set Metric Crossings.SupportFamily Crossings.RegularContacts Crossings.TangentIncidence

variable {D E ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Set E}

abbrev tangent (V : Set E) (x : E) := Submodule.span ℝ (tangentConeAt ℝ V x)

structure EmbeddedAtlas (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (V : Set E) (ι : Type*) where
  chart : ι → OpenPartialHomeomorph D V
  cover : ∀ x : V, ∃ i, x ∈ (chart i).target
  smooth : ∀ i, ContDiffOn ℝ 2 (fun z => (chart i z : E)) (chart i).source
  immersion : ∀ i z, z ∈ (chart i).source →
    Function.Injective (fderiv ℝ (fun y => (chart i y : E)) z)

def regular (a : EmbeddedAtlas D V ι) : Set E :=
  {q | q ∈ interior (convexHull ℝ V) ∧ q ∉ V ∧
    ∀ c r, (q,c,r) ∈ family V univ →
      (∀ p : V, (p:E) ∈ sphere c r → OrdinaryLocus.Ordinary a.chart (c,r) p) ∧
      ∀ F : Finset E, ↑F ⊆ V ∩ sphere c r → MinimalRep q F → contactSpan (tangent V) F = ⊤}

theorem canonical_atlas (a : EmbeddedAtlas D V ι) : RegularTangentAtlas D V (tangent V) := by
  apply regularAtlas_of_injective_parametrizations
  intro x
  obtain ⟨i,hi⟩ := a.cover x
  have hz := (a.chart i).map_target hi
  exact ⟨_,hi,((a.smooth i).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt
    ((a.chart i).open_source.mem_nhds hz),a.immersion i _ hz⟩

theorem isOpen_regular (a : EmbeddedAtlas D V ι) (hV : IsCompact V) : IsOpen (regular a) := by
  classical
  obtain ⟨hT,hd⟩ := isClosed_tangent_incidence hV.isClosed _ (canonical_atlas a)
  have h₁ := OrdinaryLocus.isOpen_ordinary_domain a.chart a.smooth hV
  have h₂ := RegularLocus.isOpen_spanning_domain hV (tangent V) hT (Module.finrank ℝ D) hd
  have eqn : regular a = Vᶜ ∩ ((interior (convexHull ℝ V) \ OrdinaryLocus.exceptional a.chart univ) ∩
      (interior (convexHull ℝ V) \ RegularLocus.exceptional V univ (tangent V))) := by
    ext q
    constructor
    · rintro ⟨hq,hv,hw⟩
      refine ⟨hv,⟨hq,?_⟩,hq,?_⟩
      · rintro ⟨c,r,hf,p,hp,hn⟩
        exact hn ((hw c r hf).1 p hp)
      · rintro ⟨c,r,hf,F,hF,hm,hn⟩
        exact hn ((hw c r hf).2 F hF hm)
    · rintro ⟨hv,⟨hq,h₁⟩,_,h₂⟩
      refine ⟨hq,hv,fun c r hf => ⟨?_,?_⟩⟩
      · intro p hp
        by_contra hn
        exact h₁ ⟨c,r,hf,p,hp,hn⟩
      · intro F hF hm
        by_contra hn
        exact h₂ ⟨c,r,hf,F,hF,hm,hn⟩
  rw [eqn]
  exact hV.isClosed.isOpen_compl.inter (h₁.inter h₂)

end Crossings.RegularManifold
