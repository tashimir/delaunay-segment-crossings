-- The exact exponent for a grid placed at a regular phase of the physical link.
import Crossings.CurveTailEvent
import Crossings.AnalyticLinkCount
import Crossings.CurveSelectionExpectation

noncomputable section
namespace Crossings.AnalyticLinkBandCount
open Set Filter Metric MeasureTheory MeasureTheory.Measure Real CircleGeometry Occupancy
open CurveMeasuredGrid CurveSimultaneousRates AnalyticLinkSampling AnalyticLinkMeasuredGrid
open AnalyticLinkExterior AnalyticLinkProjection AnalyticLinkEmbedding AnalyticLinkArcCharts

theorem measurable_link : MeasurableSet link := by
  have cl (f : Bool) : IsClosed (range (curve f)) := by
    rw [←range_circle]; exact (closed_embedding f).isClosed_range
  exact (cl true).measurableSet.union (cl false).measurableSet

theorem support : sampling linkᶜ=0 := by
  have z (f : Bool) : raw f linkᶜ=0 := by
    have co : Continuous (curve f) := continuous_iff_continuousAt.mpr fun x => (analytic_curve f x).continuousAt
    have sub : range (curve f)⊆link := by cases f <;> first | exact subset_union_left | exact subset_union_right
    have none : curve f ⁻¹' linkᶜ=∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hy (sub (mem_range_self y))
    rw [raw,Measure.map_apply co.measurable measurable_link.compl,none,measure_empty]
  simp [sampling,z]

theorem event_of_tail {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (f : Y → ℝ) {b q : ℝ} (tail : μ.real {y | f y<b}≤q) :
    ∃ E : Set Y, MeasurableSet E ∧ 1-q≤μ.real E ∧ ∀ y∈E, b≤f y :=
  CurveTailEvent.event_of_tail μ f tail

def shiftedGrid (a T b D L c₂ c₃ : ℝ) (n : ℕ) : GuardGrid Space n :=
  ofArcs (Icc (-b) (T+b)) (fun v => arcPoint 0 (a+v)) (fun v => arcPoint 1 (a+v))
    (fun v => arcPoint 2 (a+v)) D L c₂ c₃ n (CurvePhaseGrid.count (T/(3*L)) 0 n)

theorem shifted_tail {a T b D L c₂ c₃ : ℝ}
    (hT : 0<T) (hb : 0<b) (room : Icc (a-b) (a+T+b)⊆window)
    (hd : 2≤D) (hl : 2*D<L) (cs : c₂<c₃)
    (cells : (n : ℕ) → (Fin n → Space) → Finset (Finset (Fin n)))
    (physical : ∀ᶠ n : ℕ in atTop, Realized (shiftedGrid a T b D L c₂ c₃ n) (cells n)) :
    ∃ q>0, ∃ c>0,
      (∀ᶠ n : ℕ in atTop, (sampleLaw sampling n).real {x | ((cells n x).card:ℝ) < q*(n:ℝ)^(4/3:ℝ)} ≤
        exp (-c*(n:ℝ)^(1/3:ℝ))) ∧
      (∀ᵐ stream ∂Measure.infinitePi (fun _ : ℕ => sampling), ∀ᶠ n : ℕ in atTop,
        q*(n:ℝ)^(4/3:ℝ) ≤ ((cells n (fun i : Fin n => stream i)).card:ℝ)) := by
  have lp : 0<L := by linarith
  have j : 0<T/(3*L) := by positivity
  have pp := bounds.lower_pos
  have pp' : 0<1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have gap := sub_pos.mpr cs
  have est := grid_conclusion (ε:=0) (J:=T/(3*L)) (K:=T/(3*L)+1) (A:=4*bounds.upper*D)
    sampling cells le_rfl (by norm_num) j (by positivity) (show 0<bounds.lower/4 by positivity)
    (show 0<(1-exp (-1))*bounds.lower*(c₃-c₂)/2 by positivity) (by
      filter_upwards [AnalyticLinkCount.shifted_valid hT hb room hd hl cs, physical,eventually_ge_atTop 1] with n val geom hn
      obtain ⟨lo,hi⟩ := CurvePhaseGrid.size j.le (le_refl (0:ℝ)) hn
      exact ⟨_,lo,hi,val _ geom⟩)
  simpa using est

def CrossingConclusion (u v : Space) (ρ : ℝ) : Prop :=
  ∃ b>0, ∃ c>0,
    (∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → Space), MeasurableSet E ∧
      1-exp (-c*(n:ℝ)^(1/3:ℝ))≤(sampleLaw sampling n).real E ∧
      ∀ x∈E, b*(n:ℝ)^(4/3:ℝ)≤((CurveSimultaneousPhysical.commonCells x u v ρ).card:ℝ)) ∧
    (∀ᵐ stream ∂Measure.infinitePi (fun _ : ℕ => sampling), ∀ᶠ n : ℕ in atTop,
      b*(n:ℝ)^(4/3:ℝ)≤((CurveSimultaneousPhysical.commonCells (fun i : Fin n => stream i) u v ρ).card:ℝ)) ∧
    (∀ n (x : Fin n → Space), CurveSimultaneousPhysical.commonCells x u v ρ ⊆
      StrictDelaunayCell.commonCells x 3 (ball u ρ ×ˢ ball v ρ)) ∧
    ∀ rule : RegularTheorem.Selection link 3, (∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂sampleLaw sampling n,
      (interior (convexHull ℝ (range x))).Nonempty → ∀ y∈convexHull ℝ (range x),
        ∃ s∈rule.cells n x, y∈WindowWalk.simplex s) →
      ∀ l∈ball u ρ, ∀ r∈ball v ρ,
      (b:EReal) ≤ liminf (fun n : ℕ => ((RegularTheorem.expected rule sampling n l r / (n:ℝ)^(4/3:ℝ):ℝ):EReal)) atTop

theorem conclusion {a T b D L c₂ c₃ : ℝ} {u v : Space} {ρ : ℝ}
    (hT : 0<T) (hb : 0<b) (room : Icc (a-b) (a+T+b)⊆window)
    (hd : 2≤D) (hl : 2*D<L) (cs : c₂<c₃) (hr : 0<ρ)
    (physical : ∀ᶠ n : ℕ in atTop, Realized (shiftedGrid a T b D L c₂ c₃ n)
      (fun x => CurveSimultaneousPhysical.commonCells x u v ρ)) : CrossingConclusion u v ρ := by
  obtain ⟨b',h₁,c,h₂,tail,ae⟩ := shifted_tail hT hb room hd hl cs
    (fun _ x => CurveSimultaneousPhysical.commonCells x u v ρ) physical
  refine ⟨b',h₁,c,h₂,?_,ae,fun _ _ => StrictDelaunaySelection.guarded_subset hr,?_⟩
  · filter_upwards [tail] with n t
    exact event_of_tail (sampleLaw sampling n) (fun x => ((CurveSimultaneousPhysical.commonCells x u v ρ).card:ℝ)) t
  · intro rule cover
    exact CurveSelectionExpectation.fixed_segment rule sampling measurable_link support cover hr h₁ h₂ tail

end Crossings.AnalyticLinkBandCount
