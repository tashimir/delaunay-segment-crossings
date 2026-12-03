-- A common supporting sphere gives one window for the whole segment.
import Crossings.IntrinsicWindows
import Crossings.RegularSegments

noncomputable section

namespace Crossings.SharedSupportWalk

open Set Metric MeasureTheory Crossings.RegularPatches Crossings.RegularSegments
open Crossings.IntrinsicWindows Crossings.SupportFamily Crossings.SphereSupport
open Crossings.SupportSlopes Crossings.Occupancy Crossings.SegmentCount Crossings.WindowWalk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

theorem join_endpoint_windows {V : Set E} {u v : E} {t γ A c H η : ℝ}
    {j₁ j₂ k₁ k₂ : ℕ} (g₁ : WindowData V u t γ A c H η j₁ k₁)
    (g₂ : WindowData V v t γ A c H η j₂ k₂) (same : g₁.plane = g₂.plane) :
    ∃ g : WindowData V u t γ A c H η (j₁+j₂) k₁, g.plane = g₁.plane ∧
      (∀ f : Fin (j₁+j₂) → E, (∀ i, f i ∈ V ∩ g.enclosing i) →
        closedBall v (γ*t) ⊆ convexHull ℝ (range f)) ∧
      ∀ (μ : Measure E) (a B : ℝ) (δ : ℕ),
        g₁.MassBounds μ a B δ → g₂.MassBounds μ a B δ → g.MassBounds μ a B δ := by
  let enc (i : Fin (j₁+j₂)) := Sum.elim g₁.enclosing g₂.enclosing (finSumFinEquiv.symm i)
  have left (i : Fin j₁) : enc (finSumFinEquiv (.inl i)) = g₁.enclosing i := by simp [enc]
  have right (i : Fin j₂) : enc (finSumFinEquiv (.inr i)) = g₂.enclosing i := by simp [enc]
  let g : WindowData V u t γ A c H η (j₁+j₂) k₁ := {
    plane := g₁.plane
    support := g₁.support
    enclosing := enc
    minimumPatch := g₁.minimumPatch
    centre := g₁.centre
    level := g₁.level
    enclosure := by
      intro f hf
      let f₁ (i : Fin j₁) := f (finSumFinEquiv (.inl i))
      have h₁ (i : Fin j₁) : f₁ i ∈ V ∩ g₁.enclosing i := (left i) ▸ hf _
      exact (g₁.enclosure f₁ h₁).trans (convexHull_mono (by
        rintro _ ⟨i,rfl⟩; exact mem_range_self _))
    low := by
      intro i x hx
      obtain ⟨l,rfl⟩ := finSumFinEquiv.surjective i
      cases l with
      | inl j => exact g₁.low j x ((left j) ▸ hx)
      | inr j => exact same ▸ g₂.low j x ((right j) ▸ hx)
    minimumWitness := g₁.minimumWitness
    belowGap := g₁.belowGap }
  refine ⟨g, rfl, ?_, ?_⟩
  · intro f hf
    let f₂ (i : Fin j₂) := f (finSumFinEquiv (.inr i))
    have h₂ (i : Fin j₂) : f₂ i ∈ V ∩ g₂.enclosing i := (right i) ▸ hf _
    exact (g₂.enclosure f₂ h₂).trans (convexHull_mono (by
      rintro _ ⟨i,rfl⟩; exact mem_range_self _))
  · intro μ a B δ h₁ h₂
    refine ⟨?_,h₁.2⟩
    intro l
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective l
    cases i with
    | inr i =>
      simpa [WindowData.patches,g] using h₁.1 (finSumFinEquiv (.inr i))
    | inl j =>
      obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
      cases i with
      | inl i => simpa [WindowData.patches,g,enc] using h₁.1 (finSumFinEquiv (.inl i))
      | inr i => simpa [WindowData.patches,g,enc] using h₂.1 (finSumFinEquiv (.inl i))

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ E] [BorelSpace E]

theorem common_ball_bound {V Q : Set E} [Nonempty V] {ι : Type*}
    (atlas : RegularManifold.EmbeddedAtlas D V ι) (hV : IsCompact V) (hQ : IsCompact Q)
    (hreg : Q ⊆ RegularManifold.regular atlas) (hδ : 0 < Module.finrank ℝ D)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ (μ : Measure V) [IsProbabilityMeasure μ],
      ChartMass.BoundedDensity (Module.finrank ℝ D) μ m M →
      ∀ (u v o : E) (r : ℝ), (u,o,r) ∈ family V Q → (v,o,r) ∈ family V Q →
      ∀ n : ℕ, 0 < n → ∀ cells : (Fin n → E) → Finset (Finset E),
        EmptySpheres V cells → (∀ ω ∈ samplesIn V n, ∀ s ∈ cells ω, s.card = Module.finrank ℝ E + 1) →
        Measurable (fun ω : samplesIn V n =>
          ((hits (cells ω.1) (fun s => interior (simplex s)) (segment ℝ u v)).card : ℝ)) →
        (∫ ω, ((hits (cells ω) (fun s => interior (simplex s)) (segment ℝ u v)).card : ℝ)
          ∂sampleLaw (ambientLaw μ) n) ≤ C := by
  obtain ⟨b, hw⟩ := windows_at_support atlas hV hQ hreg hδ hm hM
  let b' : ChartBounds := { b with count := b.count+b.count, count_pos := by have := b.count_pos; omega }
  obtain ⟨C,hC,hbound⟩ := common_sphere_segment_walk hV (Module.finrank ℝ E) _ hδ b'
  refine ⟨C,hC,?_⟩
  intro μ hprob hμ u v o r hu hv
  have hsupport : ambientLaw μ Vᶜ = 0 := by
    rw [ambientLaw, Measure.map_apply measurable_subtype_coe hV.isClosed.measurableSet.compl]
    simp
  apply hbound (ambientLaw μ) hsupport u v o r hu.2.1 hu.2.2.1
  intro t ht
  obtain ⟨j₁,k₁,n₁,g₁,hp₁,hl₁⟩ := hw ⟨(u,o,r),hu⟩ t ht
  obtain ⟨j₂,k₂,n₂,g₂,hp₂,hl₂⟩ := hw ⟨(v,o,r),hv⟩ t ht
  obtain ⟨g,hp,hv',hg⟩ := join_endpoint_windows g₁ g₂ (hp₁.trans hp₂.symm)
  refine ⟨j₁+j₂,k₁,?_,g,hp.trans hp₁,hg _ _ _ _ (hl₁ μ hμ) (hl₂ μ hμ),hv'⟩
  change _ ≤ b.count+b.count
  omega

end Crossings.SharedSupportWalk
