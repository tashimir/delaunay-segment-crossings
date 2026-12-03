-- The canonical triangulation and the arclength law for quartic contacts.
import Crossings.SoCG.Supplement.Base

noncomputable section
set_option linter.style.haveILetI false

open Set Metric Filter MeasureTheory Real
open Crossings Crossings.SoCG
open Crossings.CircleGeometry (Space)
open scoped Topology ContDiff

namespace Crossings.SoCG.QuarticCanonical

theorem finrank_space : Module.finrank ℝ Space = 3 := by simp [CircleGeometry.Space]

abbrev canonical (V : Set Space) : RegularTheorem.Selection V 3 :=
  CoherentSelection.rule V finrank_space

theorem canonical_covers (V : Set Space) {n : ℕ} (y : Fin n → Space)
    (full : (interior (convexHull ℝ (range y))).Nonempty) :
    ∀ q ∈ convexHull ℝ (range y), ∃ T ∈ (canonical V).cells n y, q ∈ WindowWalk.simplex T := by
  letI : DecidableEq Space := fun a b => Classical.propDecidable (a = b)
  intro q hq
  obtain ⟨I, hI, hqI⟩ := (CoherentApplication.selected_triangulates finrank_space full).covers q hq
  refine ⟨MeasurableSimplices.sampledVertices I y, Finset.mem_image.mpr ⟨I, hI, rfl⟩, ?_⟩
  rw [WindowWalk.simplex, StrictDelaunaySelection.vertices_coe]
  exact hqI

theorem canonical_premise (V : Set Space) (μ : Measure Space) :
    ∀ᶠ n : ℕ in atTop, ∀ᵐ y ∂Occupancy.sampleLaw μ n,
      (interior (convexHull ℝ (range y))).Nonempty →
      ∀ q ∈ convexHull ℝ (range y), ∃ T ∈ (canonical V).cells n y, q ∈ WindowWalk.simplex T :=
  Eventually.of_forall fun _ => ae_of_all _ fun y full => canonical_covers V y full

theorem crossed_full {n : ℕ} {y : Fin n → Space} {Um Up : Set Space} {I : Finset (Fin n)}
    (h : QRT.CrossedDelaunayTetrahedron y Um Up I) :
    (interior (convexHull ℝ (range y))).Nonempty := by
  obtain ⟨e, -, hind⟩ := h.2.1
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply top_unique
  have htop : affineSpan ℝ (range (y ∘ e)) = ⊤ :=
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin, finrank_space])
  rw [← htop]
  exact affineSpan_mono ℝ (range_comp_subset_range e y)

theorem canonical_contains {n : ℕ} {y : Fin n → Space} {Um Up : Set Space}
    {T : Finset (Finset (Fin n))} (hT : ∀ I ∈ T, QRT.CrossedDelaunayTetrahedron y Um Up I) :
    T ⊆ CoherentSelection.indices finrank_space y := by
  intro I hI
  exact (hT I hI).2.2.2.1 _
    (CoherentApplication.selected_space_triangulates (crossed_full (hT I hI))).cover

theorem canonical_count (V : Set Space) {n : ℕ} {y : Fin n → Space} {Um Up : Set Space}
    {T : Finset (Finset (Fin n))} (hT : ∀ I ∈ T, QRT.CrossedDelaunayTetrahedron y Um Up I)
    {a b : Space} (ha : a ∈ Um) (hb : b ∈ Up) :
    T.card ≤ (SegmentCount.hits ((canonical V).cells n y)
      (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card := by
  letI : DecidableEq Space := fun a b => Classical.propDecidable (a = b)
  classical
  have sub := canonical_contains hT
  have inj : Set.InjOn (fun I => MeasurableSimplices.sampledVertices I y)
      (T : Set (Finset (Fin n))) :=
    CoherentSelection.indices_unique.mono (Finset.coe_subset.mpr sub)
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hs
  unfold SegmentCount.hits
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_image.mpr ⟨I, sub hI, rfl⟩, ?_⟩
  show (interior (WindowWalk.simplex (MeasurableSimplices.sampledVertices I y)) ∩
    segment ℝ a b).Nonempty
  rw [WindowWalk.simplex, StrictDelaunaySelection.vertices_coe]
  exact (hT I hI).2.2.2.2 a ha b hb

theorem qrt_vertices_inj {n : ℕ} {y : Fin n → Space} {Um Up : Set Space} {I J : Finset (Fin n)}
    (hI : QRT.CrossedDelaunayTetrahedron y Um Up I) (hJ : QRT.CrossedDelaunayTetrahedron y Um Up J)
    (h : y '' (I : Set (Fin n)) = y '' (J : Set (Fin n))) : I = J :=
  EXA.crossed_vertices_inj hI hJ h

theorem F1_canonical_tail {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/3) :
    ∃ L : SmoothCircleLength.Loop, ∃ cm cp : Space, ∃ ρ > (0:ℝ), ∃ c > (0:ℝ), ∃ c₁ > (0:ℝ),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ E : Set (ℕ → Space), MeasurableSet E ∧
        1 - exp (-c₁ * (n:ℝ)^(1/3:ℝ)) ≤ (Measure.infinitePi (fun _ : ℕ => L.sampling)).real E ∧
        ∀ ξ ∈ E, ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ, c * (n:ℝ)^(4/3-ε) ≤
          ((SegmentCount.hits ((canonical L.Γ).cells n (fun i : Fin n => ξ i))
            (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ) := by
  obtain ⟨L, -, -, -, -, -, -, -, -, cm, cp, ρ, hρ, -, -, -, c, hc, c₁, hc₁, n₀, tail, -, -, -⟩ :=
    theorem_F_1 hε hε'
  refine ⟨L, cm, cp, ρ, hρ, c, hc, c₁, hc₁, n₀, fun n hn => ?_⟩
  obtain ⟨E, hE, hprob, hcount⟩ := tail n hn
  refine ⟨E, hE, hprob, fun ξ hξ a ha b hb => ?_⟩
  obtain ⟨T, hTc, hall⟩ := hcount ξ hξ
  exact hTc.trans (by exact_mod_cast canonical_count L.Γ hall ha hb)

theorem F1_canonical_ae {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/3) :
    ∃ L : SmoothCircleLength.Loop, ∃ cm cp : Space, ∃ ρ > (0:ℝ), ∃ c > (0:ℝ),
      (∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => L.sampling), ∀ᶠ n : ℕ in atTop,
        ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ, c * (n:ℝ)^(4/3-ε) ≤
          ((SegmentCount.hits ((canonical L.Γ).cells n (fun i : Fin n => ξ i))
            (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ)) ∧
      ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ, (c : EReal) ≤ liminf (fun n : ℕ =>
        ((RegularTheorem.expected (canonical L.Γ) L.sampling n a b / (n:ℝ)^(4/3-ε) : ℝ) : EReal))
        atTop := by
  obtain ⟨L, -, -, -, -, -, -, -, -, cm, cp, ρ, hρ, -, -, -, c, hc, -, -, -, -, ae, rule, -⟩ :=
    theorem_F_1 hε hε'
  refine ⟨L, cm, cp, ρ, hρ, c, hc, ?_, rule (canonical L.Γ) (canonical_premise L.Γ L.sampling)⟩
  filter_upwards [ae] with ξ hξ
  filter_upwards [hξ] with n hT
  obtain ⟨T, hTc, hall⟩ := hT
  intro a ha b hb
  exact hTc.trans (by exact_mod_cast canonical_count L.Γ hall ha hb)

theorem countConclusion_canonical {Γ : Set Space} {μ : Measure Space} [IsProbabilityMeasure μ]
    {Um Up : Set Space} (h : EXA.CountConclusion Γ μ Um Up) :
    ∃ c > (0:ℝ),
      (∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
        ∀ a ∈ Um, ∀ b ∈ Up, c * (n:ℝ)^(4/3:ℝ) ≤
          ((SegmentCount.hits ((canonical Γ).cells n (fun i : Fin n => ξ i))
            (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ)) ∧
      ∀ a ∈ Um, ∀ b ∈ Up, (c : EReal) ≤ liminf (fun n : ℕ =>
        ((RegularTheorem.expected (canonical Γ) μ n a b / (n:ℝ)^(4/3:ℝ) : ℝ) : EReal)) atTop := by
  obtain ⟨c, hc, -, -, -, -, ae, rule, -⟩ := h
  refine ⟨c, hc, ?_, rule (canonical Γ) (canonical_premise Γ μ)⟩
  filter_upwards [ae] with ξ hξ
  filter_upwards [hξ] with n hT
  obtain ⟨T, hTc, hall⟩ := hT
  intro a ha b hb
  exact hTc.trans (by exact_mod_cast canonical_count Γ (fun I hI => hall I hI) ha hb)

theorem F2_canonical : ∃ L : SmoothCircleLength.Loop, ∃ cm cp : Space, ∃ ρ > (0:ℝ), ∃ c > (0:ℝ),
    (∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => L.sampling), ∀ᶠ n : ℕ in atTop,
      ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ, c * (n:ℝ)^(4/3:ℝ) ≤
        ((SegmentCount.hits ((canonical L.Γ).cells n (fun i : Fin n => ξ i))
          (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ)) ∧
    ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ, (c : EReal) ≤ liminf (fun n : ℕ =>
      ((RegularTheorem.expected (canonical L.Γ) L.sampling n a b / (n:ℝ)^(4/3:ℝ) : ℝ) : EReal))
      atTop := by
  obtain ⟨L, -, -, -, -, -, cm, cp, ρ, hρ, -, -, -, count⟩ := corollary_F_2
  obtain ⟨c, hc, h1, h2⟩ := countConclusion_canonical count
  exact ⟨L, cm, cp, ρ, hρ, c, hc, h1, h2⟩

theorem F3_canonical : ∃ γ : Bool → ℝ → Space, ∃ μ : Measure Space, ∃ _ : IsProbabilityMeasure μ,
    ∃ cm cp : Space, ∃ ρ > (0:ℝ), ∃ c > (0:ℝ),
    (∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
      ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ, c * (n:ℝ)^(4/3:ℝ) ≤
        ((SegmentCount.hits ((canonical (range (γ true) ∪ range (γ false))).cells n
          (fun i : Fin n => ξ i)) (fun s => interior (WindowWalk.simplex s))
          (segment ℝ a b)).card : ℝ)) ∧
    ∀ a ∈ ball cm ρ, ∀ b ∈ ball cp ρ, (c : EReal) ≤ liminf (fun n : ℕ =>
      ((RegularTheorem.expected (canonical (range (γ true) ∪ range (γ false))) μ n a b /
        (n:ℝ)^(4/3:ℝ) : ℝ) : EReal)) atTop := by
  obtain ⟨γ, -, -, -, -, μ, hμ, -, -, -, cm, cp, ρ, hρ, -, -, -, count⟩ := corollary_F_3
  obtain ⟨c, hc, h1, h2⟩ := countConclusion_canonical count
  exact ⟨γ, μ, hμ, cm, cp, ρ, hρ, c, hc, h1, h2⟩

theorem H2_canonical {Γ : Set Space} [ChartedSpace ℝ Γ] {T₀ η : ℝ} {b rp rm cc : ℝ → Space}
    {ρ : ℝ → ℝ} {aB ap am : ℝ × ℝ → ℝ} (H : EXA.PrintedHyp Γ T₀ η b rp rm cc ρ aB ap am) :
    ∃ cm cp : Space, ∃ r > (0:ℝ),
      ∀ (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ], μ Γᶜ = 0 →
      ∀ total m M : ℝ, 0 < total → 0 < m → m ≤ M →
        CurveArcSampling.OnArc μ b 0 T₀ total m M →
        CurveArcSampling.OnArc μ rp 0 T₀ total m M →
        CurveArcSampling.OnArc μ rm 0 T₀ total m M →
        ∃ c > (0:ℝ),
          (∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
            ∀ a ∈ ball cm r, ∀ b' ∈ ball cp r, c * (n:ℝ)^(4/3:ℝ) ≤
              ((SegmentCount.hits ((canonical Γ).cells n (fun i : Fin n => ξ i))
                (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b')).card : ℝ)) ∧
          ∀ a ∈ ball cm r, ∀ b' ∈ ball cp r, (c : EReal) ≤ liminf (fun n : ℕ =>
            ((RegularTheorem.expected (canonical Γ) μ n a b' / (n:ℝ)^(4/3:ℝ) : ℝ) : EReal))
            atTop := by
  obtain ⟨cm, cp, r, hr, -, -, -, count⟩ := proposition_H_2 H
  exact ⟨cm, cp, r, hr, fun μ _ _ supp total m M ht hm hmM d0 d1 d2 =>
    countConclusion_canonical (count μ supp total m M ht hm hmM d0 d1 d2)⟩

theorem sampling_eq_hausdorff (L : SmoothCircleLength.Loop)
    (area : ∀ B : Set Space, MeasurableSet B →
      (μH[1] : Measure Space) (B ∩ L.Γ) =
        ENNReal.ofReal (∫ v in (L.curve ⁻¹' B ∩ SmoothCircleLength.periodSet), L.speed v)) :
    L.sampling = ((μH[1] : Measure Space) L.Γ)⁻¹ • (μH[1] : Measure Space).restrict L.Γ := by
  have raw : L.raw = (μH[1] : Measure Space).restrict L.Γ := by
    ext B mB
    let S := L.curve ⁻¹' B ∩ SmoothCircleLength.periodSet
    have ms : MeasurableSet S := (L.smooth.continuous.measurable mB).inter measurableSet_Ico
    have inte : IntegrableOn L.speed S := L.speed_integrable.mono_set inter_subset_right
    rw [SmoothCircleLength.Loop.raw, Measure.map_apply L.smooth.continuous.measurable mB,
      Measure.restrict_apply (L.smooth.continuous.measurable mB),
      Measure.restrict_apply mB, area B mB]
    change (volume.withDensity (fun v => ENNReal.ofReal (L.speed v))) S = _
    rw [withDensity_apply _ ms]
    exact (ofReal_integral_eq_lintegral_ofReal inte
      (Eventually.of_forall fun v => norm_nonneg (deriv L.curve v))).symm
  have tot := L.raw_univ
  rw [raw, Measure.restrict_apply_univ] at tot
  rw [SmoothCircleLength.Loop.sampling, raw, tot, one_div, ENNReal.ofReal_inv_of_pos L.length_pos]

end Crossings.SoCG.QuarticCanonical
