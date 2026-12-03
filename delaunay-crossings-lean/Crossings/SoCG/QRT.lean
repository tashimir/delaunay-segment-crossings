-- Fourth-order contact on a connected analytic curve.
import Crossings.QuarticCurveTheorem
import Crossings.AnalyticQuartetTheorem
import Crossings.AnalyticPolarRealization
import Crossings.AnalyticShrinkingCount
import Crossings.AnalyticShrinkingConclusion
import Crossings.CurveCountConclusion
import Crossings.CurveSimultaneousRates
import Crossings.CurveSimultaneousPhysical
import Crossings.CurveStrictCrossings
import Crossings.StrictDelaunayCell
import Crossings.RegularTheorem
import Crossings.SmoothCircleLength

noncomputable section

open Set Metric Filter MeasureTheory Real
open Crossings.CircleGeometry (Space)
open scoped Topology ContDiff

namespace Crossings.SoCG

namespace QRT

def CrossedDelaunayTetrahedron {n : ℕ} (y : Fin n → Space) (Uminus Uplus : Set Space)
    (I : Finset (Fin n)) : Prop :=
  I.card = 4 ∧
  (∃ e : Fin 4 → Fin n, range e = (I : Set (Fin n)) ∧ AffineIndependent ℝ (y ∘ e)) ∧
  (∃ o : Space, ∃ R > (0:ℝ), (∀ k ∈ I, y k ∈ sphere o R) ∧ ∀ k ∉ I, R < dist (y k) o) ∧
  (∀ cells, StrictDelaunayCell.Cover y 3 cells → I ∈ cells) ∧
  ∀ a ∈ Uminus, ∀ b ∈ Uplus,
    (interior (convexHull ℝ (y '' (I : Set (Fin n)))) ∩ segment ℝ a b).Nonempty

theorem crossed_of_mem {n : ℕ} {y : Fin n → Space} {u v : Space} {ρ : ℝ}
    (sub : CurveSimultaneousPhysical.commonCells y u v ρ ⊆
      StrictDelaunayCell.commonCells y 3 (ball u ρ ×ˢ ball v ρ))
    {I : Finset (Fin n)} (hI : I ∈ CurveSimultaneousPhysical.commonCells y u v ρ) :
    CrossedDelaunayTetrahedron y (ball u ρ) (ball v ρ) I := by
  classical
  have hI' := hI
  simp only [CurveSimultaneousPhysical.commonCells, Finset.mem_filter, Finset.mem_univ,
    true_and] at hI'
  obtain ⟨⟨e, he, hind⟩, hsph, -⟩ := hI'
  have hS := sub hI
  simp only [StrictDelaunayCell.commonCells, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  obtain ⟨forced, segs⟩ := hS
  have einj : Function.Injective e := Function.Injective.of_comp hind.injective
  have hIe : I = Finset.univ.image e := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, he]
  refine ⟨?_, ⟨e, he, hind⟩, hsph, forced, ?_⟩
  · rw [hIe, Finset.card_image_of_injective _ einj, Finset.card_univ, Fintype.card_fin]
  · intro a ha b hb
    exact segs (a, b) (Set.mk_mem_prod ha hb)

open Classical in

theorem count_le_cover {n : ℕ} {y : Fin n → Space} {Uminus Uplus : Set Space}
    {T : Finset (Finset (Fin n))} (hT : ∀ I ∈ T, CrossedDelaunayTetrahedron y Uminus Uplus I)
    {cells : Finset (Finset (Fin n))} (K : StrictDelaunayCell.Cover y 3 cells)
    {a b : Space} (ha : a ∈ Uminus) (hb : b ∈ Uplus) :
    T.card ≤ (cells.filter fun I : Finset (Fin n) =>
      (interior (convexHull ℝ (y '' (I : Set (Fin n)))) ∩ segment ℝ a b).Nonempty).card := by
  apply Finset.card_le_card
  intro I hI
  rw [Finset.mem_filter]
  exact ⟨(hT I hI).2.2.2.1 cells K, (hT I hI).2.2.2.2 a ha b hb⟩

theorem F_1_core {ε : ℝ} (ep : 0 < ε) (es : ε < 1/3) :
    ∃ M : ℕ, 4 ≤ M ∧ 2 < ε * ((M-1:ℕ):ℝ) ∧
    ∃ L : SmoothCircleLength.Loop, ∃ G : AnalyticQuartetGuards.Germs M,
      G.Γ = L.Γ ∧
      (∀ i, L.curve ∘ (fun u => HelicalPolarCharts.offset i + HelicalAngularCharts.angle i u)
        =ᶠ[𝓝 (0:ℝ)] G.γ i) ∧
      AnalyticOnNhd ℝ L.curve univ ∧ IsConnected L.Γ ∧
      (∀ j : Fin 3, AnalyticPolarHarmonics.FiniteExpansion (fun t => L.curve t j)) ∧
      (∀ᵐ stream ∂Measure.infinitePi (fun _ : ℕ => L.sampling), ∀ n : ℕ,
        (∀ e : Fin 4 ↪ Fin n, AffineIndependent ℝ (fun j => stream (e j))) ∧
        ∀ e : Fin 5 ↪ Fin n, ¬ ∃ c : Space, ∃ r : ℝ, ∀ j, stream (e j) ∈ sphere c r) ∧
      ∃ u v : Space, ∃ ρ > 0, closure (ball u ρ) ⊆ interior (convexHull ℝ L.Γ) ∧
        closure (ball v ρ) ⊆ interior (convexHull ℝ L.Γ) ∧
        Disjoint (closure (ball u ρ)) (closure (ball v ρ)) ∧
        AnalyticShrinkingConclusion.Counts L.Γ L.sampling u v ρ ε := by
  obtain ⟨M, hM, rate⟩ := QuarticCurveTheorem.contact_order ep
  obtain ⟨A, H, L, param, analytic, G, image, germs⟩ :=
    AnalyticPolarRealization.realization M hM
  obtain ⟨r, rp, l, lp, b, _, bounds⟩ :=
    AnalyticShrinkingArcs.helical_mass_bounds L G.γ G.smooth germs
  have common := AnalyticShrinkingCount.from_germs G ep es rate
    (AnalyticShrinkingPiercing.phase_balls G (by omega)) L.sampling
    (image.symm ▸ L.supported) ⟨r, rp, l, lp, b, bounds⟩
  have gp := AnalyticShrinkingGeneralPosition.all_prefixes L analytic G.γ _ (G.smooth 0)
    G.jets hM (germs 0)
  refine ⟨M, hM, rate, L, G, image, germs, analytic, L.connected, ?_, gp, image ▸ common⟩
  intro j
  rw [param]
  exact AnalyticPolarHarmonics.coordinates_finite A H j

end QRT

theorem theorem_F_1 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/3) :
    ∃ L : SmoothCircleLength.Loop,
      AnalyticOnNhd ℝ L.curve univ ∧ range L.curve = L.Γ ∧ IsConnected L.Γ ∧
      (∀ j : Fin 3, AnalyticPolarHarmonics.FiniteExpansion (fun u => L.curve u j)) ∧
      L.sampling L.Γᶜ = 0 ∧
      (∀ S : Set ℝ, MeasurableSet S → S ⊆ SmoothCircleLength.periodSet →
        L.sampling.real (L.curve '' S) = (∫ x in S, ‖deriv L.curve x‖) / L.length) ∧
      (∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => L.sampling), ∀ n : ℕ,
        (∀ e : Fin 4 ↪ Fin n, AffineIndependent ℝ (fun j => ξ (e j))) ∧
        ∀ e : Fin 5 ↪ Fin n, ¬ ∃ o : Space, ∃ r : ℝ, ∀ j, ξ (e j) ∈ sphere o r) ∧
      (∃ M : ℕ, 2 < ε * ((M-1:ℕ):ℝ) ∧ ∃ γ : Fin 3 → ℝ → Space, ∃ θ : Fin 3 → ℝ → ℝ,
        (∀ i, ContDiff ℝ ∞ (γ i)) ∧ AnalyticBandJets.Matches M γ ∧
        (∀ i, L.curve ∘ θ i =ᶠ[𝓝 (0:ℝ)] γ i) ∧
        ∀ x ∈ range L.curve, (∀ i, x ≠ γ i 0) → 0 < HelicalContact.power 0 x) ∧
      ∃ cm cp : Space, ∃ ρ > (0:ℝ),
        closure (ball cm ρ) ⊆ interior (convexHull ℝ L.Γ) ∧
        closure (ball cp ρ) ⊆ interior (convexHull ℝ L.Γ) ∧
        Disjoint (closure (ball cm ρ)) (closure (ball cp ρ)) ∧
        ∃ c > (0:ℝ), ∃ c₁ > (0:ℝ), ∃ n₀ : ℕ,
          (∀ n ≥ n₀, ∃ E : Set (ℕ → Space), MeasurableSet E ∧
            1 - exp (-c₁ * (n:ℝ)^(1/3:ℝ)) ≤
              (Measure.infinitePi (fun _ : ℕ => L.sampling)).real E ∧
            ∀ ξ ∈ E, ∃ T : Finset (Finset (Fin n)), c * (n:ℝ)^(4/3-ε) ≤ (T.card:ℝ) ∧
              ∀ I ∈ T, QRT.CrossedDelaunayTetrahedron (fun i : Fin n => ξ i)
                (ball cm ρ) (ball cp ρ) I) ∧
          (∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => L.sampling), ∀ᶠ n in atTop,
            ∃ T : Finset (Finset (Fin n)), c * (n:ℝ)^(4/3-ε) ≤ (T.card:ℝ) ∧
              ∀ I ∈ T, QRT.CrossedDelaunayTetrahedron (fun i : Fin n => ξ i)
                (ball cm ρ) (ball cp ρ) I) ∧
          (∀ rule : RegularTheorem.Selection L.Γ 3,
            (∀ᶠ n : ℕ in atTop, ∀ᵐ y ∂Occupancy.sampleLaw L.sampling n,
              (interior (convexHull ℝ (range y))).Nonempty →
              ∀ q ∈ convexHull ℝ (range y), ∃ T ∈ rule.cells n y, q ∈ WindowWalk.simplex T) →
            ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ,
              (c : EReal) ≤ liminf (fun n : ℕ =>
                ((RegularTheorem.expected rule L.sampling n a b / (n:ℝ)^(4/3-ε) : ℝ) : EReal))
                atTop) ∧
          (∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ,
              (c : EReal) ≤ liminf (fun n : ℕ =>
                (((∫ y, ((CurveStrictCrossings.cells y a b).card : ℝ)
                    ∂Occupancy.sampleLaw L.sampling n) / (n:ℝ)^(4/3-ε) : ℝ) : EReal)) atTop) := by
  obtain ⟨M, -, rate, L, G, image, germs, analytic, conn, trig, gp, cm, cp, ρ, hρ, hcm, hcp,
    hdisj, counts⟩ := QRT.F_1_core hε hε'
  obtain ⟨c, hc, c₁, hc₁, tail, ae, sub, strict, rule⟩ := counts
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp tail
  have outside : ∀ x ∈ range L.curve, (∀ i, x ≠ G.γ i 0) → 0 < HelicalContact.power 0 x := by
    intro x hx hne
    have hxG : x ∈ G.Γ := by rw [image, ← L.range_curve]; exact hx
    exact G.exterior x hxG hne
  refine ⟨L, analytic, L.range_curve, conn, trig, L.supported,
    fun S hS hsub => L.image_mass hS hsub, gp,
    ⟨M, rate, G.γ, _, G.smooth, G.jets, germs, outside⟩,
    cm, cp, ρ, hρ, hcm, hcp, hdisj, c, hc, c₁, hc₁, n₀, ?_, ?_, rule, strict⟩
  · intro n hn
    obtain ⟨E, hE, hprob, hcount⟩ := hn₀ n hn
    have pres := CurveSimultaneousRates.prefix_law L.sampling n
    refine ⟨(fun f : ℕ → Space => fun i : Fin n => f i) ⁻¹' E, pres.measurable hE, ?_, ?_⟩
    · rw [pres.measureReal_preimage hE.nullMeasurableSet]
      exact hprob
    · intro ξ hξ
      exact ⟨_, hcount _ hξ, fun I hI => QRT.crossed_of_mem (sub _ _) hI⟩
  · filter_upwards [ae] with ξ hξ
    filter_upwards [hξ] with n hn
    exact ⟨_, hn, fun I hI => QRT.crossed_of_mem (sub _ _) hI⟩

theorem proposition_G_1 (c : ℝ → Space) (analytic : AnalyticOnNhd ℝ c univ)
    (regular : ∀ t, deriv c t ≠ 0) (per : Function.Periodic c (2*π))
    (embedded : Topology.IsClosedEmbedding (per.lift : Real.Angle → Space))
    (γ : Fin 3 → ℝ → Space) (θ : Fin 3 → ℝ → ℝ) (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    {M : ℕ} (jets : AnalyticBandJets.Matches M γ)
    (germs : ∀ i, c ∘ θ i =ᶠ[𝓝 (0:ℝ)] γ i)
    (outside : ∀ x ∈ range c, (∀ i, x ≠ γ i 0) → 0 < HelicalContact.power 0 x)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/3) (hM : 2 < ε * ((M-1:ℕ):ℝ)) :
    ∃ C > (0:ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ t ∈ Icc (0:ℝ) ((n:ℝ)^(-ε)/2), ∀ e ∈ Icc (1:ℝ) 2,
      ∀ f ∈ Icc (t + (1/(n:ℝ))^(2/3:ℝ)) (t + 2*(1/(n:ℝ))^(2/3:ℝ)),
      ∀ g ∈ Icc (t + (1/(n:ℝ))^(2/3:ℝ)) (t + 2*(1/(n:ℝ))^(2/3:ℝ)), f < g →
        ∃ o : Space, ∃ R > (0:ℝ),
          γ 1 t ∈ sphere o R ∧ γ 2 (t + e*(1/(n:ℝ))) ∈ sphere o R ∧
          γ 0 f ∈ sphere o R ∧ γ 0 g ∈ sphere o R ∧
          range c ∩ ball o R ⊆ γ 0 '' Ioo f g ∪
            (γ 1 '' {u | |u - t| ≤ C*(1/(n:ℝ))} ∪
              γ 2 '' {u | |u - (t + e*(1/(n:ℝ)))| ≤ C*(1/(n:ℝ))}) ∧
          AffineIndependent ℝ ![γ 1 t, γ 2 (t + e*(1/(n:ℝ))), γ 0 f, γ 0 g] := by
  obtain ⟨r, -, C, Cp, n₀, -, hall⟩ := AnalyticQuartetTheorem.on_analytic_loop c analytic
    regular per embedded γ θ smooth jets germs outside hε hε' hM
  refine ⟨C, Cp, n₀, ?_⟩
  intro n hn t ht e he f hf g hg fg
  obtain ⟨-, ind, o, R, ⟨hR, through, -, openB, -⟩, -⟩ := hall n hn t ht e he f hf g hg fg
  refine ⟨o, R, hR, through (Or.inl rfl), through (Or.inr (Or.inl rfl)),
    through (Or.inr (Or.inr (Or.inl rfl))), through (Or.inr (Or.inr (Or.inr rfl))), ?_, ind⟩
  intro x hx
  rcases openB hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact Or.inl ⟨u, hu.2, rfl⟩
  · exact Or.inr (Or.inl ⟨u, hu.2, rfl⟩)
  · exact Or.inr (Or.inr ⟨u, hu.2, rfl⟩)

namespace QRT

theorem G_1_hypotheses_realized (M : ℕ) (hM : 4 ≤ M) :
    ∃ c : ℝ → Space, AnalyticOnNhd ℝ c univ ∧ (∀ t, deriv c t ≠ 0) ∧
      ∃ per : Function.Periodic c (2*π),
        Topology.IsClosedEmbedding (per.lift : Real.Angle → Space) ∧
      ∃ γ : Fin 3 → ℝ → Space, ∃ θ : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (γ i)) ∧
        AnalyticBandJets.Matches M γ ∧ (∀ i, c ∘ θ i =ᶠ[𝓝 (0:ℝ)] γ i) ∧
        ∀ x ∈ range c, (∀ i, x ≠ γ i 0) → 0 < HelicalContact.power 0 x := by
  obtain ⟨A, H, L, -, analytic, G, image, germs⟩ := AnalyticPolarRealization.realization M hM
  refine ⟨L.curve, analytic, L.regular, L.periodic, L.embedded, G.γ, _, G.smooth, G.jets,
    germs, ?_⟩
  intro x hx hne
  have hxG : x ∈ G.Γ := by rw [image, ← L.range_curve]; exact hx
  exact G.exterior x hxG hne

theorem single_curve_for_M (M : ℕ) (hM : 4 ≤ M) :
    ∃ L : SmoothCircleLength.Loop, AnalyticOnNhd ℝ L.curve univ ∧
      (∀ j : Fin 3, AnalyticPolarHarmonics.FiniteExpansion (fun t => L.curve t j)) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1/3 → 2 < ε * ((M-1:ℕ):ℝ) →
        ∃ u v : Space, ∃ ρ > 0, closure (ball u ρ) ⊆ interior (convexHull ℝ L.Γ) ∧
          closure (ball v ρ) ⊆ interior (convexHull ℝ L.Γ) ∧
          Disjoint (closure (ball u ρ)) (closure (ball v ρ)) ∧
          AnalyticShrinkingConclusion.Counts L.Γ L.sampling u v ρ ε := by
  obtain ⟨A, H, L, param, analytic, G, image, germs⟩ := AnalyticPolarRealization.realization M hM
  obtain ⟨r, rp, l, lp, b, _, bounds⟩ :=
    AnalyticShrinkingArcs.helical_mass_bounds L G.γ G.smooth germs
  refine ⟨L, analytic, ?_, ?_⟩
  · intro j
    rw [param]
    exact AnalyticPolarHarmonics.coordinates_finite A H j
  · intro ε ep es rate
    have common := AnalyticShrinkingCount.from_germs G ep es rate
      (AnalyticShrinkingPiercing.phase_balls G (by omega)) L.sampling
      (image.symm ▸ L.supported) ⟨r, rp, l, lp, b, bounds⟩
    exact image ▸ common

end QRT

end Crossings.SoCG
