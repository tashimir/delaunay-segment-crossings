-- Tetrahedra at fourth-order contacts on smooth curves and analytic links.
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Crossings.CircleGeometry
import Crossings.CurveArcSampling
import Crossings.CurveCountConclusion
import Crossings.CurveSimultaneousRates
import Crossings.CurveSimultaneousPhysical
import Crossings.CurveStrictCrossings
import Crossings.StrictDelaunayCell
import Crossings.StrictDelaunaySelection
import Crossings.RegularTheorem
import Crossings.SmoothCircleLength
import Crossings.SmoothCircleChartLength
import Crossings.SmoothHelixTheorem
import Crossings.HelixGlobal
import Crossings.ExactFamilyConclusion
import Crossings.ExactFamilyTheorem
import Crossings.ExactFamilyManifold
import Crossings.ExactFamilyArcOpenness
import Crossings.CurveArcLengthWindows
import Crossings.AnalyticLinkTheorem
import Crossings.AnalyticLinkBandCount
import Crossings.AnalyticLinkGeneralPosition
import Crossings.AnalyticLinkProjection
import Crossings.AnalyticLinkArcCharts
import Crossings.AnalyticLinkExterior
import Crossings.AnalyticLinkContactFamily
import Crossings.AnalyticLinkSampling

noncomputable section

open Set Metric Filter MeasureTheory Real
open Crossings.CircleGeometry (Space)
open scoped Topology ContDiff

namespace Crossings.SoCG

namespace EXA

def CrossedDelaunayTetrahedron {n : ℕ} (y : Fin n → Space) (Uminus Uplus : Set Space)
    (I : Finset (Fin n)) : Prop :=
  I.card = 4 ∧
  (∃ e : Fin 4 → Fin n, range e = (I : Set (Fin n)) ∧ AffineIndependent ℝ (y ∘ e)) ∧
  (∃ o : Space, ∃ R > (0:ℝ), (∀ k ∈ I, y k ∈ sphere o R) ∧ ∀ k ∉ I, R < dist (y k) o) ∧
  (∀ cells, StrictDelaunayCell.Cover y 3 cells → I ∈ cells) ∧
  ∀ a ∈ Uminus, ∀ b ∈ Uplus,
    (interior (convexHull ℝ (y '' (I : Set (Fin n)))) ∩ segment ℝ a b).Nonempty

structure IsDelaunayTriangulation {n : ℕ} (y : Fin n → Space) (cells : Finset (Finset (Fin n))) :
    Prop where
  covers : ∀ q ∈ convexHull ℝ (range y), ∃ T ∈ cells, q ∈ convexHull ℝ (y '' (T : Set (Fin n)))
  size : ∀ T ∈ cells, T.card = 4
  independent : ∀ T ∈ cells, AffineIndependent ℝ (fun i : (T : Set (Fin n)) => y i)
  empty : ∀ T ∈ cells, ∃ o : Space, ∃ R : ℝ, 0 ≤ R ∧ Disjoint (range y) (ball o R) ∧
    ∀ i ∈ T, y i ∈ sphere o R
  disjointInteriors : ∀ T ∈ cells, ∀ T' ∈ cells, T ≠ T' →
    Disjoint (interior (convexHull ℝ (y '' (T : Set (Fin n)))))
      (interior (convexHull ℝ (y '' (T' : Set (Fin n)))))

theorem IsDelaunayTriangulation.cover {n : ℕ} {y : Fin n → Space}
    {cells : Finset (Finset (Fin n))} (D : IsDelaunayTriangulation y cells) :
    StrictDelaunayCell.Cover y 3 cells :=
  ⟨D.covers, D.size, D.empty⟩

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

theorem crossed_vertices_inj {n : ℕ} {y : Fin n → Space} {Um Up : Set Space}
    {I J : Finset (Fin n)} (hI : CrossedDelaunayTetrahedron y Um Up I)
    (hJ : CrossedDelaunayTetrahedron y Um Up J)
    (h : y '' (I : Set (Fin n)) = y '' (J : Set (Fin n))) : I = J := by
  obtain ⟨-, -, ⟨o, R, -, on, off⟩, -⟩ := hI
  obtain ⟨-, -, ⟨o', R', -, on', off'⟩, -⟩ := hJ
  ext k
  constructor
  · intro hk
    by_contra hkJ
    obtain ⟨j, hj, e⟩ : y k ∈ y '' (J : Set (Fin n)) := h ▸ ⟨k, hk, rfl⟩
    have lt := off' k hkJ
    rw [← e, mem_sphere.mp (on' j hj)] at lt
    exact lt_irrefl _ lt
  · intro hk
    by_contra hkI
    obtain ⟨j, hj, e⟩ : y k ∈ y '' (I : Set (Fin n)) := h.symm ▸ ⟨k, hk, rfl⟩
    have lt := off k hkI
    rw [← e, mem_sphere.mp (on j hj)] at lt
    exact lt_irrefl _ lt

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

def CountConclusion (Γ : Set Space) (μ : Measure Space) [IsProbabilityMeasure μ]
    (Um Up : Set Space) : Prop :=
  ∃ c > (0:ℝ), ∃ c₁ > (0:ℝ), ∃ n₀ : ℕ,
    (∀ n ≥ n₀, ∃ E : Set (ℕ → Space), MeasurableSet E ∧
      1 - exp (-c₁ * (n:ℝ)^(1/3:ℝ)) ≤ (Measure.infinitePi (fun _ : ℕ => μ)).real E ∧
      ∀ ξ ∈ E, ∃ T : Finset (Finset (Fin n)), c * (n:ℝ)^(4/3:ℝ) ≤ (T.card:ℝ) ∧
        ∀ I ∈ T, CrossedDelaunayTetrahedron (fun i : Fin n => ξ i) Um Up I) ∧
    (∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n in atTop,
      ∃ T : Finset (Finset (Fin n)), c * (n:ℝ)^(4/3:ℝ) ≤ (T.card:ℝ) ∧
        ∀ I ∈ T, CrossedDelaunayTetrahedron (fun i : Fin n => ξ i) Um Up I) ∧
    (∀ rule : RegularTheorem.Selection Γ 3,
      (∀ᶠ n : ℕ in atTop, ∀ᵐ y ∂Occupancy.sampleLaw μ n,
        (interior (convexHull ℝ (range y))).Nonempty →
        ∀ q ∈ convexHull ℝ (range y), ∃ T ∈ rule.cells n y, q ∈ WindowWalk.simplex T) →
      ∀ a ∈ Um, ∀ b ∈ Up, (c : EReal) ≤ liminf (fun n : ℕ =>
        ((RegularTheorem.expected rule μ n a b / (n:ℝ)^(4/3:ℝ) : ℝ) : EReal)) atTop) ∧
    (∀ a ∈ Um, ∀ b ∈ Up, (c : EReal) ≤ liminf (fun n : ℕ =>
      (((∫ y, ((CurveStrictCrossings.cells y a b).card : ℝ) ∂Occupancy.sampleLaw μ n) /
        (n:ℝ)^(4/3:ℝ) : ℝ) : EReal)) atTop)

theorem countConclusion_of_counts {Γ : Set Space} {μ : Measure Space} [IsProbabilityMeasure μ]
    {u v : Space} {ρ : ℝ} (h : ExactFamilyConclusion.Counts Γ μ u v ρ) :
    CountConclusion Γ μ (ball u ρ) (ball v ρ) := by
  obtain ⟨c, hc, c₁, hc₁, tail, ae, sub, strict, rule⟩ := h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp tail
  refine ⟨c, hc, c₁, hc₁, n₀, ?_, ?_, rule, strict⟩
  · intro n hn
    obtain ⟨E, hE, hprob, hcount⟩ := hn₀ n hn
    have pres := CurveSimultaneousRates.prefix_law μ n
    refine ⟨(fun f : ℕ → Space => fun i : Fin n => f i) ⁻¹' E, pres.measurable hE, ?_, ?_⟩
    · rw [pres.measureReal_preimage hE.nullMeasurableSet]
      exact hprob
    · intro ξ hξ
      exact ⟨_, hcount _ hξ, fun I hI => crossed_of_mem (sub _ _) hI⟩
  · filter_upwards [ae] with ξ hξ
    filter_upwards [hξ] with n hn
    exact ⟨_, hn, fun I hI => crossed_of_mem (sub _ _) hI⟩

structure PrintedHyp (Γ : Set Space) (T₀ η : ℝ) (b rp rm c : ℝ → Space) (ρ : ℝ → ℝ)
    (aB ap am : ℝ × ℝ → ℝ) : Prop where
  compact : IsCompact Γ
  T₀_pos : 0 < T₀
  η_pos : 0 < η
  smooth_b : ∃ ε > (0:ℝ), ContDiffOn ℝ ∞ b (Ioo (-η - ε) (T₀ + η + ε))
  smooth_rp : ∃ ε > (0:ℝ), ContDiffOn ℝ ∞ rp (Ioo (-η - ε) (T₀ + η + ε))
  smooth_rm : ∃ ε > (0:ℝ), ContDiffOn ℝ ∞ rm (Ioo (-η - ε) (T₀ + η + ε))
  inj_b : InjOn b (Icc (-η) (T₀ + η))
  inj_rp : InjOn rp (Icc (-η) (T₀ + η))
  inj_rm : InjOn rm (Icc (-η) (T₀ + η))
  vel_b : ∀ u ∈ Icc (-η) (T₀ + η), deriv b u ≠ 0
  vel_rp : ∀ u ∈ Icc (-η) (T₀ + η), deriv rp u ≠ 0
  vel_rm : ∀ u ∈ Icc (-η) (T₀ + η), deriv rm u ≠ 0
  maps_b : MapsTo b (Icc (-η) (T₀ + η)) Γ
  maps_rp : MapsTo rp (Icc (-η) (T₀ + η)) Γ
  maps_rm : MapsTo rm (Icc (-η) (T₀ + η)) Γ
  disj_b_rp : Disjoint (b '' Icc (-η) (T₀ + η)) (rp '' Icc (-η) (T₀ + η))
  disj_b_rm : Disjoint (b '' Icc (-η) (T₀ + η)) (rm '' Icc (-η) (T₀ + η))
  disj_rp_rm : Disjoint (rp '' Icc (-η) (T₀ + η)) (rm '' Icc (-η) (T₀ + η))
  smooth_c : ∀ t ∈ Icc 0 T₀, ContDiffAt ℝ ∞ c t
  smooth_ρ : ∀ t ∈ Icc 0 T₀, ContDiffAt ℝ ∞ ρ t
  cont_aB : ContinuousOn aB (Icc (-η) (T₀ + η) ×ˢ Icc 0 T₀)
  cont_ap : ContinuousOn ap (Icc (-η) (T₀ + η) ×ˢ Icc 0 T₀)
  cont_am : ContinuousOn am (Icc (-η) (T₀ + η) ×ˢ Icc 0 T₀)
  pos_aB : ∀ q ∈ Icc (-η) (T₀ + η) ×ˢ Icc 0 T₀, 0 < aB q
  pos_ap : ∀ q ∈ Icc (-η) (T₀ + η) ×ˢ Icc 0 T₀, 0 < ap q
  pos_am : ∀ q ∈ Icc (-η) (T₀ + η) ×ˢ Icc 0 T₀, 0 < am q
  factor_b : ∀ t ∈ Icc 0 T₀, ∀ u ∈ Icc (-η) (T₀ + η),
    ‖b u - c t‖ ^ 2 - ρ t ^ 2 = aB (u, t) * (u - t) ^ 4
  factor_rp : ∀ t ∈ Icc 0 T₀, ∀ u ∈ Icc (-η) (T₀ + η),
    ‖rp u - c t‖ ^ 2 - ρ t ^ 2 = ap (u, t) * (u - t) ^ 2
  factor_rm : ∀ t ∈ Icc 0 T₀, ∀ u ∈ Icc (-η) (T₀ + η),
    ‖rm u - c t‖ ^ 2 - ρ t ^ 2 = am (u, t) * (u - t) ^ 2
  positive : ∀ t ∈ Icc 0 T₀, ∀ x ∈ Γ, x ≠ b t → x ≠ rp t → x ≠ rm t →
    0 < ‖x - c t‖ ^ 2 - ρ t ^ 2

def charts (Γ : Set Space) (T₀ η : ℝ) (b rp rm c : ℝ → Space) (ρ : ℝ → ℝ)
    (aB ap am : ℝ × ℝ → ℝ) : ExactFamilyCharts.Charts where
  T₀ := T₀
  η := η
  Γ := Γ
  front := b
  rear p := cond p rp rm
  c := c
  radius := ρ
  aB := aB
  aR p := cond p ap am

section printed
variable {Γ : Set Space} {T₀ η : ℝ} {b rp rm c : ℝ → Space} {ρ : ℝ → ℝ}
  {aB ap am : ℝ × ℝ → ℝ}

def OpenArcs (Γ : Set Space) (T₀ η : ℝ) (b rp rm : ℝ → Space) : Prop :=
  IsOpen ((↑) ⁻¹' (b '' Ioo (-η) (T₀ + η) ∪ (rp '' Ioo (-η) (T₀ + η) ∪ rm '' Ioo (-η) (T₀ + η)))
    : Set Γ)

theorem PrintedHyp.open_arcs [ChartedSpace ℝ Γ] (H : PrintedHyp Γ T₀ η b rp rm c ρ aB ap am) :
    OpenArcs Γ T₀ η b rp rm := by
  obtain ⟨ε, εp, hb⟩ := H.smooth_b
  obtain ⟨εp', εpp, hrp⟩ := H.smooth_rp
  obtain ⟨εm, εmp, hrm⟩ := H.smooth_rm
  have hJ : ∀ {δ : ℝ}, 0 < δ → Icc (-η) (T₀ + η) ⊆ Ioo (-η - δ) (T₀ + η + δ) :=
    fun hδ u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact @ExactFamilyArcOpenness.chart_open (charts Γ T₀ η b rp rm c ρ aB ap am) ‹_›
    (hb.continuousOn.mono (hJ εp))
    (fun p => by cases p; exacts [hrm.continuousOn.mono (hJ εmp), hrp.continuousOn.mono (hJ εpp)])
    H.inj_b (fun p => by cases p; exacts [H.inj_rm, H.inj_rp])
    H.maps_b (fun p => by cases p; exacts [H.maps_rm, H.maps_rp])

theorem PrintedHyp.nonempty_hyp (H : PrintedHyp Γ T₀ η b rp rm c ρ aB ap am)
    (op : OpenArcs Γ T₀ η b rp rm) :
    Nonempty (ExactFamilyCharts.Hyp (charts Γ T₀ η b rp rm c ρ aB ap am)) := by
  obtain ⟨ε, εp, hb⟩ := H.smooth_b
  obtain ⟨εp', εpp, hrp⟩ := H.smooth_rp
  obtain ⟨εm, εmp, hrm⟩ := H.smooth_rm
  have hJ : ∀ {δ : ℝ}, 0 < δ → Icc (-η) (T₀ + η) ⊆ Ioo (-η - δ) (T₀ + η + δ) :=
    fun hδ u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have tJ : ∀ t ∈ Icc (0:ℝ) T₀, t ∈ Icc (-η) (T₀ + η) :=
    fun t ht => ⟨by linarith [ht.1, H.η_pos], by linarith [ht.2, H.η_pos]⟩
  have ne {f g : ℝ → Space} (d : Disjoint (f '' Icc (-η) (T₀ + η)) (g '' Icc (-η) (T₀ + η)))
      {t : ℝ} (ht : t ∈ Icc (-η) (T₀ + η)) : g t ≠ f t := fun e =>
    Set.disjoint_left.mp d ⟨t, ht, rfl⟩ ⟨t, ht, e⟩
  exact ⟨{
    Tpos := H.T₀_pos
    ηpos := H.η_pos
    compact := H.compact
    U := Ioo (-η - ε) (T₀ + η + ε)
    op := isOpen_Ioo
    convex := convex_Ioo _ _
    chart_ext := hJ εp
    front_smooth := fun u hu => hb.contDiffAt (isOpen_Ioo.mem_nhds hu)
    rear_smooth := fun p u hu => by
      cases p
      · exact hrm.contDiffAt (isOpen_Ioo.mem_nhds (hJ εmp hu))
      · exact hrp.contDiffAt (isOpen_Ioo.mem_nhds (hJ εpp hu))
    center_smooth := H.smooth_c
    radius_smooth := H.smooth_ρ
    velocity := fun t ht => H.vel_b t (tJ t ht)
    distinct := fun t ht =>
      ⟨ne H.disj_b_rp (tJ t ht), ne H.disj_b_rm (tJ t ht), ne H.disj_rp_rm.symm (tJ t ht)⟩
    front_sites := H.maps_b
    rear_sites := fun p => by cases p; exacts [H.maps_rm, H.maps_rp]
    chart_open := op
    coeffF := H.cont_aB
    coeffR := fun p => by cases p; exacts [H.cont_am, H.cont_ap]
    positiveF := H.pos_aB
    positiveR := fun p => by cases p; exacts [H.pos_am, H.pos_ap]
    factorF := fun t ht u hu => by
      rw [ExactFamilyCharts.Charts.poweq]; exact H.factor_b t ht u hu
    factorR := fun p t ht u hu => by
      rw [ExactFamilyCharts.Charts.poweq]
      cases p
      · exact H.factor_rm t ht u hu
      · exact H.factor_rp t ht u hu
    strict := fun t ht x hx h0 h1 h2 => by
      rw [ExactFamilyCharts.Charts.poweq]; exact H.positive t ht x hx h0 h1 h2 }⟩

theorem exactArc_of (hη : 0 < η) {f : ℝ → Space} {a : ℝ × ℝ → ℝ} {k : ℕ}
    (sm : ∃ ε > (0:ℝ), ContDiffOn ℝ ∞ f (Ioo (-η - ε) (T₀ + η + ε)))
    (ca : ContinuousOn a (Icc (-η) (T₀ + η) ×ˢ Icc 0 T₀))
    (pa : ∀ q ∈ Icc (-η) (T₀ + η) ×ˢ Icc 0 T₀, 0 < a q)
    (fa : ∀ t ∈ Icc 0 T₀, ∀ u ∈ Icc (-η) (T₀ + η),
      ‖f u - c t‖ ^ 2 - ρ t ^ 2 = a (u, t) * (u - t) ^ k) :
    CircleGeometry.ExactArc (Ioo (-η) (T₀ + η)) (Icc 0 T₀) c (CircleGeometry.sphereOffset c ρ)
      f k := by
  obtain ⟨ε, εp, hf⟩ := sm
  refine ⟨(hf.mono (Ioo_subset_Ioo (by linarith) (by linarith))).of_le (by simp), ?_⟩
  intro t ht
  have tJ : t ∈ Icc (-η) (T₀ + η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have near : Icc (-η) (T₀ + η) ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have ct : ContinuousOn (fun u => a (u, t)) (Icc (-η) (T₀ + η)) :=
    ca.comp (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, ht⟩)
  refine ⟨fun u => a (u, t), (ct t tJ).continuousAt near, pa _ ⟨tJ, ht⟩, ?_⟩
  filter_upwards [near] with u hu
  rw [CircleGeometry.arcPower_eq_sphere_power, fa t ht u hu]

end printed

def PrintedArcDensity (μ : Measure Space) (f : ℝ → Space) (J : Set ℝ) (total m M : ℝ) : Prop :=
  ∀ S ⊆ J, MeasurableSet S →
    m * ((∫ x in S, ‖deriv f x‖) / total) ≤ μ.real (f '' S) ∧
      μ.real (f '' S) ≤ M * ((∫ x in S, ‖deriv f x‖) / total)

theorem onArc_of_printed {μ : Measure Space} {f : ℝ → Space} {T₀ η total m M : ℝ}
    (hη : 0 ≤ η) (h : PrintedArcDensity μ f (Icc (-η) (T₀ + η)) total m M) :
    CurveArcSampling.OnArc μ f 0 T₀ total m M := fun u v hu huv hv =>
  h (Icc u v) (Icc_subset_Icc (by linarith) (by linarith)) measurableSet_Icc

theorem nullSingleton_of_ac (μ : Measure Space) (h : μ ≪ μH[1]) : NullSingletonClass μ := by
  refine ⟨fun x => h ?_⟩
  have := hausdorffMeasure_of_dimH_lt (X := Space) (s := {x}) (d := 1)
    (by rw [dimH_singleton]; exact zero_lt_one)
  simpa using this

theorem exact_family_of_open_arcs {Γ : Set Space} {T₀ η : ℝ} {b rp rm c : ℝ → Space}
    {ρ : ℝ → ℝ} {aB ap am : ℝ × ℝ → ℝ} (H : PrintedHyp Γ T₀ η b rp rm c ρ aB ap am)
    (op : OpenArcs Γ T₀ η b rp rm) :
    ∃ cm cp : Space, ∃ r > (0:ℝ),
      closure (ball cm r) ⊆ interior (convexHull ℝ Γ) ∧
      closure (ball cp r) ⊆ interior (convexHull ℝ Γ) ∧
      Disjoint (closure (ball cm r)) (closure (ball cp r)) ∧
      ∀ (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ], μ Γᶜ = 0 →
      ∀ total m M : ℝ, 0 < total → 0 < m → m ≤ M →
        CurveArcSampling.OnArc μ b 0 T₀ total m M →
        CurveArcSampling.OnArc μ rp 0 T₀ total m M →
        CurveArcSampling.OnArc μ rm 0 T₀ total m M →
        CountConclusion Γ μ (ball cm r) (ball cp r) := by
  obtain ⟨h⟩ := H.nonempty_hyp op
  have tJ : ∀ t ∈ Icc (0:ℝ) T₀, t ∈ Icc (-η) (T₀ + η) :=
    fun t ht => ⟨by linarith [ht.1, H.η_pos], by linarith [ht.2, H.η_pos]⟩
  obtain ⟨u, v, r, hr, hu, hv, disj, counts⟩ := ExactFamilyTheorem.proposition_D_2 h
    (fun p t ht => by
      cases p
      · exact H.vel_rm t (tJ t ht)
      · exact H.vel_rp t (tJ t ht))
  refine ⟨u, v, r, hr, hu, hv, disj, ?_⟩
  intro μ _ _ supp total m M ht hm hmM db drp drm
  exact countConclusion_of_counts (counts μ supp total m M ht hm hmM
    ⟨db, fun p => by cases p; exacts [drm, drp]⟩)

theorem helix_printed : ∃ L : SmoothCircleLength.Loop, ∃ T > (0:ℝ),
    PrintedHyp L.Γ T T (HelicalAngularCharts.helix 0) (HelicalAngularCharts.helix 1)
      (HelicalAngularCharts.helix 2) HelicalContact.center (fun _ => 2)
      (fun q => HelixGlobal.frontCoeff (q.1 - q.2))
      (fun q => HelixGlobal.rearCoeff true (q.1 - q.2))
      (fun q => HelixGlobal.rearCoeff false (q.1 - q.2)) ∧
    CurveArcSampling.OnArc L.sampling (HelicalAngularCharts.helix 0) 0 T L.length 1 1 ∧
    CurveArcSampling.OnArc L.sampling (HelicalAngularCharts.helix 1) 0 T L.length 1 1 ∧
    CurveArcSampling.OnArc L.sampling (HelicalAngularCharts.helix 2) 0 T L.length 1 1 := by
  obtain ⟨L, -, T, disj, ⟨h⟩, law⟩ := SmoothHelixTheorem.exact_loop
  have sm (i : Fin 3) : ∃ ε > (0:ℝ),
      ContDiffOn ℝ ∞ (HelicalAngularCharts.helix i) (Ioo (-T - ε) (T + T + ε)) :=
    ⟨1, one_pos, (HelicalAngularCharts.helix_smooth i).contDiffOn⟩
  have pw : ∀ t ∈ Icc (0:ℝ) T, ∀ x : Space, (HelixGlobal.charts L.Γ T T).P t x =
      ‖x - HelicalContact.center t‖ ^ 2 - (2:ℝ) ^ 2 := fun t _ x =>
    ExactFamilyCharts.Charts.poweq _ t x
  refine ⟨L, T, h.Tpos, ?_, law.1, law.2 true, law.2 false⟩
  exact
    { compact := h.compact
      T₀_pos := h.Tpos
      η_pos := h.ηpos
      smooth_b := sm 0
      smooth_rp := sm 1
      smooth_rm := sm 2
      inj_b := (HelixGlobal.helix_injective 0).injOn
      inj_rp := (HelixGlobal.helix_injective 1).injOn
      inj_rm := (HelixGlobal.helix_injective 2).injOn
      vel_b := fun u _ => HelixGlobal.helix_regular 0 u
      vel_rp := fun u _ => HelixGlobal.helix_regular 1 u
      vel_rm := fun u _ => HelixGlobal.helix_regular 2 u
      maps_b := h.front_sites
      maps_rp := h.rear_sites true
      maps_rm := h.rear_sites false
      disj_b_rp := disj (by decide : (0:Fin 3) ≠ 1)
      disj_b_rm := disj (by decide : (0:Fin 3) ≠ 2)
      disj_rp_rm := disj (by decide : (1:Fin 3) ≠ 2)
      smooth_c := h.center_smooth
      smooth_ρ := h.radius_smooth
      cont_aB := h.coeffF
      cont_ap := h.coeffR true
      cont_am := h.coeffR false
      pos_aB := h.positiveF
      pos_ap := h.positiveR true
      pos_am := h.positiveR false
      factor_b := fun t ht u hu => (pw t ht _).symm.trans (h.factorF t ht u hu)
      factor_rp := fun t ht u hu => (pw t ht _).symm.trans (h.factorR true t ht u hu)
      factor_rm := fun t ht u hu => (pw t ht _).symm.trans (h.factorR false t ht u hu)
      positive := fun t ht x hx h0 h1 h2 => (pw t ht x).symm ▸ h.strict t ht x hx h0 h1 h2 }

section link
open AnalyticLinkProjection AnalyticLinkEmbedding AnalyticLinkHeights AnalyticLinkStereography
  AnalyticLinkArcCharts AnalyticLinkExterior AnalyticLinkContactFamily AnalyticLinkSampling

theorem link_J : Icc (-(1/10:ℝ)) (1 + 1/10) = window := by
  simp only [window, left, right]; norm_num

theorem link_pole_smooth (t : ℝ) : ContDiffAt ℝ ∞ (fun x => poleValue 3 (linear x)) t := by
  simp only [poleValue, linear]
  fun_prop

theorem link_center_smooth {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ ballCenter t := by
  have hp : poleValue 3 (linear t) ≠ 0 := (pole_positive ht).ne'
  have dp := link_pole_smooth t
  have d1 : ContDiffAt ℝ ∞ (fun x => -(linear x).1) t := by simp only [linear]; fun_prop
  have d2 : ContDiffAt ℝ ∞ (fun x => -(linear x).2.1) t := by simp only [linear]; fun_prop
  have d3 : ContDiffAt ℝ ∞ (fun x => -(linear x).2.2.2) t := by simp only [linear]; fun_prop
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · exact d1.div dp hp
  · exact d2.div dp hp
  · exact d3.div dp hp

theorem link_radius_smooth {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ ballRadius t := by
  have hp : poleValue 3 (linear t) ≠ 0 := (pole_positive ht).ne'
  have hs : quad (linear t) - 3 ^ 2 ≠ 0 := (section_positive t).ne'
  have dq : ContDiffAt ℝ ∞ (fun s => quad (linear s) - 3 ^ 2) t := by
    simp only [quad, linear]
    fun_prop
  exact (dq.sqrt hs).div (link_pole_smooth t) hp

theorem link_positive {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : Space} (hx : x ∈ link)
    (h0 : x ≠ beta t) (h1 : x ≠ rho t) (h2 : x ≠ rho (t + phase)) :
    0 < ‖x - ballCenter t‖ ^ 2 - ballRadius t ^ 2 := by
  have zero : ∀ p : Space, ballPower t p = 0 → p ∈ sphere (ballCenter t) (ballRadius t) := by
    intro p hp
    rw [mem_sphere, dist_eq_norm]
    unfold ballPower at hp
    nlinarith [norm_nonneg (p - ballCenter t), radius_positive ht]
  have per : ∀ (f : Bool) (u v : ℝ), orbit (u - v) → curve f u = curve f v := by
    rintro f u v ⟨k, hk⟩
    have e : u = v + (k:ℝ) * (2 * π) := by linarith
    rw [e]
    exact (periodic_curve f).int_mul k v
  change 0 < ballPower t x
  rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have nn : 0 ≤ ballPower t (beta u) := by
      rw [(powers ht u).1]
      exact mul_nonneg (weight_positive _ ht).le (front_nonneg _)
    rcases nn.lt_or_eq with h | h
    · exact h
    · exact absurd (per true u t (((contacts ht u).1).mp (zero _ h.symm))) h0
  · have nn : 0 ≤ ballPower t (rho u) := by
      rw [(powers ht u).2]
      exact mul_nonneg (weight_positive _ ht).le (rear_nonneg _)
    rcases nn.lt_or_eq with h | h
    · exact h
    · rcases ((contacts ht u).2).mp (zero _ h.symm) with o | o
      · exact absurd (per false u t o) h1
      · refine absurd (per false u (t + phase) ?_) h2
        rw [show u - (t + phase) = u - t - phase by ring]
        exact o

theorem link_printed :
    PrintedHyp link 1 (1/10) beta rho (fun u => rho (u + phase)) ballCenter ballRadius
      (fun q => coefficients (q.2, q.1) 0) (fun q => coefficients (q.2, q.1) 1)
      (fun q => coefficients (q.2, q.1) 2) := by
  have hJ : Icc (-(1/10:ℝ)) (1 + 1/10) = window := link_J
  have rect : MapsTo Prod.swap (Icc (-(1/10:ℝ)) (1 + 1/10) ×ˢ Icc (0:ℝ) 1) rectangle := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    rw [hJ] at hu
    exact ⟨ht, hu⟩
  have cpt : ∀ f : Bool, IsCompact (range (curve f)) := fun f => by
    have : Fact (0 < 2 * π) := ⟨by positivity⟩
    have : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * π)))
    rw [← range_circle]
    exact isCompact_range (continuous_circle f)
  have hbeta : ∀ u, ContDiffAt ℝ ∞ beta u := fun u => (analytic_curve true u).contDiffAt
  have hrho : ∀ u, ContDiffAt ℝ ∞ rho u := fun u => (analytic_curve false u).contDiffAt
  have hrm : ∀ u, ContDiffAt ℝ ∞ (fun u => rho (u + phase)) u := by
    intro u
    have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => x + phase) u := contDiffAt_id.add contDiffAt_const
    exact ContDiffAt.comp (g := rho) (f := fun x : ℝ => x + phase) u (hrho (u + phase)) h1
  exact
    { compact := (cpt true).union (cpt false)
      T₀_pos := one_pos
      η_pos := by norm_num
      smooth_b := ⟨1, one_pos, fun u _ => (hbeta u).contDiffWithinAt⟩
      smooth_rp := ⟨1, one_pos, fun u _ => (hrho u).contDiffWithinAt⟩
      smooth_rm := ⟨1, one_pos, fun u _ => (hrm u).contDiffWithinAt⟩
      inj_b := by rw [hJ]; exact injective_chart 0
      inj_rp := by rw [hJ]; exact injective_chart 1
      inj_rm := by rw [hJ]; exact injective_chart 2
      vel_b := fun u _ => velocity_ne_zero true u
      vel_rp := fun u _ => velocity_ne_zero false u
      vel_rm := fun u _ => by
        rw [deriv_comp_add_const rho phase u]
        exact velocity_ne_zero false (u + phase)
      maps_b := fun u _ => Or.inl (mem_range_self u)
      maps_rp := fun u _ => Or.inr (mem_range_self u)
      maps_rm := fun u _ => Or.inr (mem_range_self (u + phase))
      disj_b_rp := by rw [hJ]; exact disjoint_charts (by decide : (0:Fin 3) ≠ 1)
      disj_b_rm := by rw [hJ]; exact disjoint_charts (by decide : (0:Fin 3) ≠ 2)
      disj_rp_rm := by rw [hJ]; exact disjoint_charts (by decide : (1:Fin 3) ≠ 2)
      smooth_c := fun t ht => link_center_smooth ht
      smooth_ρ := fun t ht => link_radius_smooth ht
      cont_aB := (continuous_coeff 0).comp continuous_swap.continuousOn rect
      cont_ap := (continuous_coeff 1).comp continuous_swap.continuousOn rect
      cont_am := (continuous_coeff 2).comp continuous_swap.continuousOn rect
      pos_aB := fun q hq => positive (rect hq) 0
      pos_ap := fun q hq => positive (rect hq) 1
      pos_am := fun q hq => positive (rect hq) 2
      factor_b := fun t ht u _ => (powers_on_arcs ht).1
      factor_rp := fun t ht u _ => (powers_on_arcs ht).2.1
      factor_rm := fun t ht u _ => (powers_on_arcs ht).2.2
      positive := fun t ht x hx h0 h1 h2 => link_positive ht hx h0 h1 h2 }

theorem link_open_arcs :
    OpenArcs link 1 (1/10) beta rho (fun u => rho (u + phase)) := by
  have eq : beta '' Ioo (-(1/10:ℝ)) (1 + 1/10) ∪ (rho '' Ioo (-(1/10:ℝ)) (1 + 1/10) ∪
      (fun u => rho (u + phase)) '' Ioo (-(1/10:ℝ)) (1 + 1/10)) = interiors := by
    have sh : (fun u => rho (u + phase)) '' Ioo (-(1/10:ℝ)) (1 + 1/10) =
        rho '' Ioo (-(1/10:ℝ) + phase) (1 + 1/10 + phase) := by
      rw [← image_add_const_Ioo, image_image]
    rw [sh]
    simp only [interiors, windows, arc, image_union, image_image, circle_coe, curve,
      ↓reduceIte, Bool.false_eq_true]
    norm_num
  have pre : ((↑) ⁻¹' interiors : Set link) = ((↑) ⁻¹' exterior)ᶜ := by
    ext ⟨x, hx⟩
    simp only [mem_preimage, mem_compl_iff, complementary, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun h _ => h, fun h => h hx⟩
  unfold OpenArcs
  rw [eq, pre]
  exact (compact_exterior.isClosed.preimage continuous_subtype_val).isOpen_compl

theorem link_onArc (i : Fin 3) : CurveArcSampling.OnArc sampling (arcPoint i) 0 1 total 1 1 := by
  intro u v hu huv hv
  have hm : 0 ≤ CurveArcLengthWindows.arcMass (arcPoint i) total u v :=
    div_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _) total_pos.le
  have e : sampling.real (arcPoint i '' Icc u v) =
      CurveArcLengthWindows.arcMass (arcPoint i) total u v := by
    rw [measureReal_def, physical_window_mass i (by norm_num [left]; linarith) huv
      (by norm_num [right]; linarith), ENNReal.toReal_ofReal hm]
  rw [e, one_mul]
  exact ⟨le_rfl, le_rfl⟩

end link

end EXA

theorem corollary_F_2 :
    ∃ L : SmoothCircleLength.Loop,
      range L.curve = L.Γ ∧ IsConnected L.Γ ∧ L.sampling L.Γᶜ = 0 ∧
      (∀ S : Set ℝ, MeasurableSet S → S ⊆ SmoothCircleLength.periodSet →
        L.sampling.real (L.curve '' S) = (∫ x in S, ‖deriv L.curve x‖) / L.length) ∧
      (∃ T > (0:ℝ), ∀ t ∈ Icc (0:ℝ) T, Disjoint (ball (HelicalContact.center t) 2) L.Γ ∧
        sphere (HelicalContact.center t) 2 ∩ L.Γ =
          range (fun i : Fin 3 => HelicalAngularCharts.helix i t)) ∧
      ∃ cm cp : Space, ∃ ρ > (0:ℝ),
        closure (ball cm ρ) ⊆ interior (convexHull ℝ L.Γ) ∧
        closure (ball cp ρ) ⊆ interior (convexHull ℝ L.Γ) ∧
        Disjoint (closure (ball cm ρ)) (closure (ball cp ρ)) ∧
        EXA.CountConclusion L.Γ L.sampling (ball cm ρ) (ball cp ρ) := by
  obtain ⟨L, conn, ⟨T, hT, supp⟩, u, v, ρ, hρ, hu, hv, disj, counts⟩ :=
    SmoothHelixTheorem.corollary_5_2
  exact ⟨L, L.range_curve, conn, L.supported, fun S hS hsub => L.image_mass hS hsub,
    ⟨T, hT, supp⟩, u, v, ρ, hρ, hu, hv, disj, EXA.countConclusion_of_counts counts⟩

theorem corollary_F_3 :
    ∃ γ : Bool → ℝ → Space, ∃ per : ∀ i, Function.Periodic (γ i) (2 * π),
      (∀ i, Topology.IsClosedEmbedding ((per i).lift : Real.Angle → Space)) ∧
      (∀ i u, AnalyticAt ℝ (γ i) u ∧ deriv (γ i) u ≠ 0) ∧
      Disjoint (range (γ true)) (range (γ false)) ∧
      ∃ μ : Measure Space, ∃ _ : IsProbabilityMeasure μ,
        μ (range (γ true) ∪ range (γ false))ᶜ = 0 ∧
        (∃ a : ℝ,
          (∀ i (S : Set ℝ), MeasurableSet S → S ⊆ Ico a (a + 2 * π) →
            μ (γ i '' S) = ENNReal.ofReal ((∫ x in S, ‖deriv (γ i) x‖) /
              ((∫ x in Ico a (a + 2 * π), ‖deriv (γ true) x‖) +
                (∫ x in Ico a (a + 2 * π), ‖deriv (γ false) x‖)))) ∧
          ∀ i, μ (range (γ i)) = ENNReal.ofReal ((∫ x in Ico a (a + 2 * π), ‖deriv (γ i) x‖) /
              ((∫ x in Ico a (a + 2 * π), ‖deriv (γ true) x‖) +
                (∫ x in Ico a (a + 2 * π), ‖deriv (γ false) x‖)))) ∧
        (∀ n, ∀ᵐ y ∂Occupancy.sampleLaw μ n,
          (∀ e : Fin 4 ↪ Fin n, AffineIndependent ℝ (y ∘ e)) ∧
          ∀ e : Fin 5 ↪ Fin n, ¬ ∃ o : Space, ∃ r : ℝ, ∀ j, y (e j) ∈ sphere o r) ∧
        ∃ cm cp : Space, ∃ ρ > (0:ℝ),
          closure (ball cm ρ) ⊆ interior (convexHull ℝ (range (γ true) ∪ range (γ false))) ∧
          closure (ball cp ρ) ⊆ interior (convexHull ℝ (range (γ true) ∪ range (γ false))) ∧
          Disjoint (closure (ball cm ρ)) (closure (ball cp ρ)) ∧
          EXA.CountConclusion (range (γ true) ∪ range (γ false)) μ (ball cm ρ) (ball cp ρ) := by
  obtain ⟨comp, disj, u, v, ρ, hρ, hu, hv, hdisj, counts⟩ := AnalyticLinkTheorem.corollary_5_3
  refine ⟨AnalyticLinkEmbedding.curve, AnalyticLinkEmbedding.periodic_curve,
    fun i => (comp i).1, fun i x => (comp i).2.1 x, ?_, AnalyticLinkSampling.sampling,
    inferInstance, AnalyticLinkBandCount.support,
    ⟨AnalyticLinkArcCharts.left, fun i S hS hsub => AnalyticLinkSampling.image_mass i hS hsub,
      fun i => AnalyticLinkSampling.component_mass i⟩,
    AnalyticLinkGeneralPosition.general_position, u, v, ρ, hρ, hu, hv, hdisj,
    EXA.countConclusion_of_counts counts⟩
  rw [← AnalyticLinkEmbedding.range_circle, ← AnalyticLinkEmbedding.range_circle]
  exact disj

theorem lemma_H_1 {Γ : Set Space} {T₀ η : ℝ} {b rp rm c : ℝ → Space} {ρ : ℝ → ℝ}
    {aB ap am : ℝ × ℝ → ℝ} (H : EXA.PrintedHyp Γ T₀ η b rp rm c ρ aB ap am) :
    (∀ t ∈ Icc 0 T₀,
      (∃ q : Space, CircleGeometry.CurvatureCentre (deriv b t) (deriv (deriv b) t) q ∧
        (∀ q', CircleGeometry.CurvatureCentre (deriv b t) (deriv (deriv b) t) q' → q' = q) ∧
        0 < ‖q‖ ∧
        CircleGeometry.OnOsculatingCircle (deriv b t) (deriv (deriv b) t) q 0 ∧
        CircleGeometry.OnOsculatingCircle (deriv b t) (deriv (deriv b) t) q (rp t - b t) ∧
        CircleGeometry.OnOsculatingCircle (deriv b t) (deriv (deriv b) t) q (rm t - b t)) ∧
      intrinsicInterior ℝ (convexHull ℝ ({b t, rp t, rm t} : Set Space)) ⊆
        interior (convexHull ℝ Γ)) ∧
    ∃ swap : Bool, ∃ αp αm : ℝ → ℝ, ContinuousOn αp (Icc 0 T₀) ∧ ContinuousOn αm (Icc 0 T₀) ∧
      ∀ t ∈ Icc 0 T₀,
        (∀ A B : ℝ, A • (cond swap rm rp t - b t) + B • (cond swap rp rm t - b t) = deriv b t ↔
          A = αp t ∧ B = αm t) ∧ αm t < 0 ∧ 0 < αp t := by
  have hη := H.η_pos
  have tJ : ∀ t ∈ Icc (0:ℝ) T₀, t ∈ Icc (-η) (T₀ + η) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ne {f g : ℝ → Space} (d : Disjoint (f '' Icc (-η) (T₀ + η)) (g '' Icc (-η) (T₀ + η)))
      {t : ℝ} (ht : t ∈ Icc (-η) (T₀ + η)) : g t ≠ f t := fun e =>
    Set.disjoint_left.mp d ⟨t, ht, rfl⟩ ⟨t, ht, e⟩
  have e1 : iteratedDeriv 1 b = deriv b := iteratedDeriv_one
  have e2 : iteratedDeriv 2 b = deriv (deriv b) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  obtain ⟨α, β, hα, hβ, orient, split⟩ := CircleGeometry.lemma_D1 (U := Ioo (-η) (T₀ + η))
    isOpen_Ioo (convex_Ioo _ _) H.T₀_pos
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => ((H.smooth_c t ht).differentiableAt (by simp)).differentiableWithinAt)
    (fun t ht => ((H.smooth_ρ t ht).differentiableAt (by simp)).differentiableWithinAt)
    (EXA.exactArc_of hη H.smooth_b H.cont_aB H.pos_aB H.factor_b)
    (EXA.exactArc_of hη H.smooth_rp H.cont_ap H.pos_ap H.factor_rp)
    (EXA.exactArc_of hη H.smooth_rm H.cont_am H.pos_am H.factor_rm)
    (fun u hu => H.maps_b ⟨hu.1.le, hu.2.le⟩) (fun t ht => H.maps_rp (tJ t ht))
    (fun t ht => H.maps_rm (tJ t ht))
    (fun t ht => ⟨ne H.disj_b_rp (tJ t ht), ne H.disj_b_rm (tJ t ht),
      ne H.disj_rp_rm.symm (tJ t ht), by rw [e1]; exact H.vel_b t (tJ t ht)⟩)
  have sp : ∀ t ∈ Icc 0 T₀,
      (∀ A B : ℝ, A • (rp t - b t) + B • (rm t - b t) = deriv b t ↔ A = α t ∧ B = β t) ∧
      (∃ q : Space, CircleGeometry.CurvatureCentre (deriv b t) (deriv (deriv b) t) q ∧
        (∀ q', CircleGeometry.CurvatureCentre (deriv b t) (deriv (deriv b) t) q' → q' = q) ∧
        0 < ‖q‖ ∧
        CircleGeometry.OnOsculatingCircle (deriv b t) (deriv (deriv b) t) q 0 ∧
        CircleGeometry.OnOsculatingCircle (deriv b t) (deriv (deriv b) t) q (rp t - b t) ∧
        CircleGeometry.OnOsculatingCircle (deriv b t) (deriv (deriv b) t) q (rm t - b t)) ∧
      intrinsicInterior ℝ (convexHull ℝ ({b t, rp t, rm t} : Set Space)) ⊆
        interior (convexHull ℝ Γ) := by
    intro t ht
    have := split t ht
    simp only [e1, e2] at this
    exact this
  refine ⟨fun t ht => ⟨(sp t ht).2.1, (sp t ht).2.2⟩, ?_⟩
  rcases orient with pos | neg
  · refine ⟨false, α, β, hα, hβ, fun t ht => ⟨(sp t ht).1, (pos t ht).2, (pos t ht).1⟩⟩
  · refine ⟨true, β, α, hβ, hα, fun t ht => ⟨fun A B => ?_, (neg t ht).1, (neg t ht).2⟩⟩
    have key := (sp t ht).1 B A
    simp only [Bool.cond_true]
    rw [add_comm, key, and_comm]

theorem proposition_H_2 {Γ : Set Space} [ChartedSpace ℝ Γ] {T₀ η : ℝ} {b rp rm c : ℝ → Space}
    {ρ : ℝ → ℝ} {aB ap am : ℝ × ℝ → ℝ} (H : EXA.PrintedHyp Γ T₀ η b rp rm c ρ aB ap am) :
    ∃ cm cp : Space, ∃ r > (0:ℝ),
      closure (ball cm r) ⊆ interior (convexHull ℝ Γ) ∧
      closure (ball cp r) ⊆ interior (convexHull ℝ Γ) ∧
      Disjoint (closure (ball cm r)) (closure (ball cp r)) ∧
      ∀ (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ], μ Γᶜ = 0 →
      ∀ total m M : ℝ, 0 < total → 0 < m → m ≤ M →
        CurveArcSampling.OnArc μ b 0 T₀ total m M →
        CurveArcSampling.OnArc μ rp 0 T₀ total m M →
        CurveArcSampling.OnArc μ rm 0 T₀ total m M →
        EXA.CountConclusion Γ μ (ball cm r) (ball cp r) :=
  EXA.exact_family_of_open_arcs H H.open_arcs

end Crossings.SoCG
