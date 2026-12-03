-- Deterministic sampling windows for the two physical analytic circles.
import Crossings.AnalyticLinkSampling
import Crossings.CurveMeasuredGrid
import Crossings.CurvePhaseGridFit

noncomputable section
namespace Crossings.AnalyticLinkMeasuredGrid

open Set Filter MeasureTheory CircleGeometry AnalyticLinkStereography AnalyticLinkExterior AnalyticLinkArcCharts
open AnalyticLinkSampling CurveMeasuredGrid CurveSimultaneousRates CurveSimultaneousQuartets Occupancy

structure WidthBounds where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  charts : ∀ i : Fin 3, ArcBounds sampling window (arcPoint i) lower upper

private theorem bounds_exist : Nonempty WidthBounds := by
  choose l hl H hH bound using chart_width_bounds
  let a := min (l 0) (min (l 1) (l 2))
  let b := max (H 0) (max (H 1) (H 2))
  have la (i : Fin 3) : a ≤ l i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hb (i : Fin 3) : H i ≤ b := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨a,b,lt_min (hl 0) (lt_min (hl 1) (hl 2)),(hH 0).trans_le (hb 0),?_⟩⟩
  intro i u v uv sub
  have hu : u∈window := sub (left_mem_Icc.mpr uv)
  have hv : v∈window := sub (right_mem_Icc.mpr uv)
  obtain ⟨low,up⟩ := bound i u v hu.1 uv hv.2
  exact ⟨(mul_le_mul_of_nonneg_right (la i) (sub_nonneg.mpr uv)).trans low,
    up.trans (mul_le_mul_of_nonneg_right (hb i) (sub_nonneg.mpr uv))⟩

def bounds : WidthBounds := Classical.choice bounds_exist

def grid (D L c₂ c₃ : ℝ) (n N : ℕ) : GuardGrid Space n :=
  ofArcs window (arcPoint 0) (arcPoint 1) (arcPoint 2) D L c₂ c₃ n N

def Realized {n : ℕ} (B : GuardGrid Space n)
    (cells : (Fin n → Space) → Finset (Finset (Fin n))) : Prop :=
  ∀ᵐ s ∂sampleLaw sampling n, Realizes s B.plus B.minus B.guard B.front (B.phase s) (cells s)

theorem valid {D L c₂ c₃ : ℝ} (hd : 2≤D) (hl : 2*D<L) (cs : c₂<c₃)
    {n N : ℕ} (hn : 0<n)
    (fit : ∀ i : Fin N, CurvePhaseGrid.guard D L n i.val ⊆ window)
    (frontFit : ∀ i : Fin N, CurvePhaseGrid.front c₂ c₃ L n i.val ⊆ window)
    (cells : (Fin n → Space) → Finset (Finset (Fin n)))
    (physical : Realized (grid D L c₂ c₃ n N) cells) :
    (grid D L c₂ c₃ n N).Valid sampling cells (bounds.lower/4) (4*bounds.upper*D)
      ((1-Real.exp (-1))*bounds.lower*(c₃-c₂)/2) := by
  have ct (i : Fin 3) : Continuous (arcPoint i) := by
    have p : arcPoint i = fun u => AnalyticLinkEmbedding.curve (branch i) (u+offset i) := funext (param i)
    rw [p]
    exact (continuous_iff_continuousAt.mpr fun x => (AnalyticLinkEmbedding.analytic_curve (branch i) x).continuousAt).comp
      (continuous_id.add continuous_const)
  exact CurveMeasuredGrid.valid sampling window _ _ _ (ct 0).continuousOn (ct 1).continuousOn
    (ct 2).continuousOn (injective_chart 1) (injective_chart 2)
    (disjoint_charts (i:=0) (j:=1) (by decide)) (disjoint_charts (i:=0) (j:=2) (by decide))
    (disjoint_charts (i:=1) (j:=2) (by decide)) hd hl cs
    (bounds.charts 0) (bounds.charts 1) (bounds.charts 2) hn fit frontFit cells physical

theorem eventually_valid {D L c₂ c₃ ε : ℝ} (hd : 2≤D) (hl : 2*D<L) (cs : c₂<c₃) (he : 0≤ε) :
    ∀ᶠ n : ℕ in atTop,
      let B := grid D L c₂ c₃ n (CurvePhaseGrid.count (1/(3*L)) ε n)
      ∀ cells : (Fin n → Space) → Finset (Finset (Fin n)), Realized B cells →
        B.Valid sampling cells (bounds.lower/4) (4*bounds.upper*D)
          ((1-Real.exp (-1))*bounds.lower*(c₃-c₂)/2) := by
  have hfit := CurvePhaseGridFit.windows (D:=D) (c₁:=c₂) (c₂:=c₃)
    (show 0<L by linarith) (show (0:ℝ)<1 by norm_num) he (show (0:ℝ)<1/10 by norm_num)
  have same : window=Icc (-(1/10:ℝ)) (1+1/10) := by norm_num [window,left,right]
  filter_upwards [hfit,eventually_ge_atTop 1] with n hf hn
  dsimp only
  intro cells physical
  exact valid hd hl cs (by omega) (fun i => by rw [same]; exact (hf i).1) (fun i => by rw [same]; exact (hf i).2) cells physical

end Crossings.AnalyticLinkMeasuredGrid
