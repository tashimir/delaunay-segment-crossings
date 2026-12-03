-- Probability estimates for regular phase charts under two-sided arclength density bounds.
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Crossings.CircleGeometry
import Crossings.CurveArcLengthWindows
import Crossings.CurveMeasuredGrid

noncomputable section
namespace Crossings.CurveArcSampling
open Set MeasureTheory CircleGeometry CurveArcLengthWindows CurveMeasuredGrid

def OnArc (μ : Measure Space) (f : ℝ → Space) (lo hi total m M : ℝ) : Prop :=
  ∀ u v, lo≤u → u≤v → v≤hi →
    m*arcMass f total u v ≤ μ.real (f '' Icc u v) ∧ μ.real (f '' Icc u v) ≤ M*arcMass f total u v

theorem phase_bounds (μ : Measure Space) (f : ℝ → Space) {lo hi total m M : ℝ}
    (ab : lo≤hi) (ht : 0<total) (hm : 0<m) (hM : 0<M)
    (cs : ContinuousOn (deriv f) (Icc lo hi)) (reg : ∀ t∈Icc lo hi, deriv f t≠0)
    (law : OnArc μ f lo hi total m M) :
    ∃ l>0, ∃ H>0, ArcBounds μ (Icc lo hi) f l H := by
  obtain ⟨l,lpos,H,hpos,width⟩ := phase_mass f ab ht cs reg
  refine ⟨m*l,mul_pos hm lpos,M*H,mul_pos hM hpos,?_⟩
  intro u v uv inside
  have left := (inside (left_mem_Icc.mpr uv)).1
  have right := (inside (right_mem_Icc.mpr uv)).2
  obtain ⟨lc,uc⟩ := width u v left uv right
  obtain ⟨low,up⟩ := law u v left uv right
  rw [mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left lc hm.le).trans low,up.trans (mul_le_mul_of_nonneg_left uc hM.le)⟩

theorem three_arcs (μ : Measure Space) (f : Fin 3 → ℝ → Space) {lo hi total m M : ℝ}
    (ab : lo≤hi) (ht : 0<total) (hm : 0<m) (hM : 0<M)
    (cs : ∀ i, ContinuousOn (deriv (f i)) (Icc lo hi)) (reg : ∀ i t, t∈Icc lo hi → deriv (f i) t≠0)
    (law : ∀ i, OnArc μ (f i) lo hi total m M) :
    ∃ l>0, ∃ H>0, ∀ i, ArcBounds μ (Icc lo hi) (f i) l H := by
  choose l lp H hp bounds using fun i => phase_bounds μ (f i) ab ht hm hM (cs i) (reg i) (law i)
  let c := min (l 0) (min (l 1) (l 2))
  let C := max (H 0) (max (H 1) (H 2))
  have lc (i : Fin 3) : c≤l i := by fin_cases i <;> simp [c]
  have uc (i : Fin 3) : H i≤C := by fin_cases i <;> simp [C]
  refine ⟨c,lt_min (lp 0) (lt_min (lp 1) (lp 2)),C,(hp 0).trans_le (le_max_left ..),?_⟩
  intro i u v uv sub
  obtain ⟨a,b⟩ := bounds i u v uv sub
  exact ⟨(mul_le_mul_of_nonneg_right (lc i) (sub_nonneg.mpr uv)).trans a,
    b.trans (mul_le_mul_of_nonneg_right (uc i) (sub_nonneg.mpr uv))⟩

end Crossings.CurveArcSampling
