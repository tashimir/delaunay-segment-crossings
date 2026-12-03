-- Countable compact tests on open configuration domains of a fixed source.
import Crossings.ResidualEmbeddingTests

noncomputable section
namespace Crossings.ResidualChartBlocks

open Set Filter Function SmoothEmbeddingSpace
open scoped Topology ContDiff

variable {D X ι E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C : ι → OpenPartialHomeomorph D X}
variable {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

structure Analysis (U : Set Z) (f : Map C E → Z → F) where
  values : ∀ (p : Embeddings C E) z, z∈U →
    ContinuousAt (fun t : Embeddings C E × Z => f t.1.val t.2) (p,z)
  derivatives : ∀ (p : Embeddings C E) z, z∈U →
    ContinuousAt (fun t : Embeddings C E × Z => fderiv ℝ (f t.1.val) t.2) (p,z)
  variation : Embeddings C E × Z → Map C E → F
  fields : ∀ p z, z∈U → f p.val z=0 → ∀ Y, ContinuousAt (fun t => variation t Y) (p,z)
  realizes : ∀ p z, z∈U → f p.val z=0 → Surjective (variation (p,z))
  along : ∀ (m : Embeddings C E) {N : ℕ} (Y : Fin N → Map C E) (a : Fin N → ℝ)
    (p : Embeddings C E), p.val = perturb m.val Y a → ∀ z∈U, f p.val z=0 →
    let G := fun u : (Fin N → ℝ) × Z => f (perturb m.val Y u.1) u.2
    ContDiffAt ℝ ∞ G (a,z) ∧ ∀ c : Fin N → ℝ,
      fderiv ℝ G (a,z) (c,0) = ∑ i, c i • variation (p,z) (Y i)

def onCompact {U : Set Z} {f : Map C E → Z → F} (h : Analysis U f)
    {K : Set Z} (hc : IsCompact K) (sub : K ⊆ U) : ResidualEmbeddingTests.Test C E Z F where
  K := K
  compact := hc
  W := univ
  closed := isClosed_univ
  eval := f
  values := continuous_iff_continuousAt.mpr fun t =>
    (h.values t.1 t.2 (sub t.2.property)).comp (f:=fun u : Embeddings C E × K => (u.1,(u.2:Z)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  derivatives := continuous_iff_continuousAt.mpr fun t =>
    (h.derivatives t.1 t.2 (sub t.2.property)).comp (f:=fun u : Embeddings C E × K => (u.1,(u.2:Z)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  variation := h.variation
  continuous_field p z hz := h.fields p z (sub hz.1) hz.2.2
  realizes p z hz := h.realizes p z (sub hz.1) hz.2.2
  along := by
    intro m N Y a p eq z hz
    exact h.along m Y a p eq z (sub hz.1) hz.2.2

omit [FiniteDimensional ℝ D] [CompactSpace X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ F] in
theorem smooth_at_zero {U : Set Z} {f : Map C E → Z → F} (h : Analysis U f)
    (p : Embeddings C E) {z : Z} (hz : z∈U) (zero : f p.val z=0) : ContDiffAt ℝ ∞ (f p.val) z := by
  let Y : Fin 0 → Map C E := Fin.elim0
  have eq : perturb p.val Y 0 = p.val := by
    rcases p with ⟨⟨g,hg⟩,hp⟩
    simp [perturb]
  have sm := (h.along p Y 0 p eq.symm z hz zero).1
  have emb : ContDiffAt ℝ ∞ (fun y : Z => ((0 : Fin 0 → ℝ),y)) z := by fun_prop
  simpa only [Function.comp_def,eq] using sm.comp z emb

theorem residual_on_open (cover : ∀ x, ∃ i, x∈(C i).target) {U : Set Z} (hu : IsOpen U)
    {f : Map C E → Z → F} (h : Analysis U f) :
    ∀ᶠ p in residual (Embeddings C E), ∀ z∈U, f p.val z=0 →
      ContDiffAt ℝ 1 (f p.val) z ∧ Surjective (fderiv ℝ (f p.val) z) := by
  let _ : LocallyCompactSpace U := hu.locallyCompactSpace
  have sigma : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,compact,exhaust⟩ := sigma
  have sub i : K i ⊆ U := exhaust ▸ subset_iUnion K i
  let T i := onCompact h (compact i) (sub i)
  have all := ResidualEmbeddingTests.residual_tests cover T
  filter_upwards [all] with p hp
  intro z hz zer
  obtain ⟨i,hi⟩ := mem_iUnion.mp (exhaust.symm ▸ hz)
  exact ⟨(smooth_at_zero h p hz zer).of_le (by simp), (mem_iInter.mp hp i) z hi (mem_univ _) zer⟩

end Crossings.ResidualChartBlocks
