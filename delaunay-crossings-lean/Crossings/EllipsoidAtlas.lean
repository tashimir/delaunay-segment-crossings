-- Coordinate hemispheres on the boundary of a diagonal ellipsoid.
import Crossings.RegularManifold
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

namespace Crossings.EllipsoidAtlas

open Set Filter
open scoped Topology BigOperators

abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin k)

variable {k : ℕ}

def surface (a : Fin (k+1) → ℝ) : Set (Space (k+1)) :=
  {p | ∑ i, (p i / a i)^2 = 1}

def remaining (a : Fin (k+1) → ℝ) (j : Fin (k+1)) (u : Space k) : ℝ :=
  1 - ∑ i, (u i / a (j.succAbove i))^2

def orientation (e : Bool) : ℝ := if e then 1 else -1

def project (j : Fin (k+1)) (p : Space (k+1)) : Space k :=
  WithLp.toLp 2 (fun i => p (j.succAbove i))

def graph (a : Fin (k+1) → ℝ) (j : Fin (k+1)) (e : Bool) (u : Space k) : Space (k+1) :=
  WithLp.toLp 2 (j.insertNth (orientation e * a j * Real.sqrt (remaining a j u)) (fun i => u i))

theorem graph_at (a : Fin (k+1) → ℝ) (j : Fin (k+1)) (e : Bool) (u : Space k) :
    graph a j e u j = orientation e * a j * Real.sqrt (remaining a j u) :=
  by simp [graph]

theorem graph_other (a : Fin (k+1) → ℝ) (j : Fin (k+1)) (e : Bool) (u : Space k) (i : Fin k) :
    graph a j e u (j.succAbove i) = u i :=
  by simp [graph]

theorem project_graph (a : Fin (k+1) → ℝ) (j : Fin (k+1)) (e : Bool) (u : Space k) :
    project j (graph a j e u) = u := by
  ext i
  exact graph_other a j e u i

theorem remaining_project {a : Fin (k+1) → ℝ} (j : Fin (k+1)) (p : surface a) :
    remaining a j (project j p) = ((p.val j) / a j)^2 := by
  have h := p.property
  change ∑ i, (p.val i / a i)^2 = 1 at h
  rw [Fin.sum_univ_succAbove _ j] at h
  change 1 - ∑ i, (p.val (j.succAbove i) / a (j.succAbove i))^2 = _
  linarith

theorem graph_mem {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) (j : Fin (k+1)) (e : Bool)
    {u : Space k} (h : 0 ≤ remaining a j u) : graph a j e u ∈ surface a := by
  change ∑ i, (graph a j e u i / a i)^2 = 1
  rw [Fin.sum_univ_succAbove _ j, graph_at]
  simp_rw [graph_other]
  have he : (orientation e)^2 = 1 := by cases e <;> norm_num [orientation]
  have hz : orientation e * a j * Real.sqrt (remaining a j u) / a j =
      orientation e * Real.sqrt (remaining a j u) := by field_simp [(ha j).ne']
  rw [hz, mul_pow, he, one_mul, Real.sq_sqrt h]
  simp [remaining]

theorem remaining_smooth (a : Fin (k+1) → ℝ) (j : Fin (k+1)) :
    ContDiff ℝ 2 (remaining a j) := by
  unfold remaining
  fun_prop

theorem project_smooth (j : Fin (k+1)) : ContDiff ℝ 2 (project j) := by
  apply (contDiff_piLp 2).2
  intro i
  exact (EuclideanSpace.proj (𝕜:=ℝ) (j.succAbove i)).contDiff

theorem graph_smoothAt (a : Fin (k+1) → ℝ) (j : Fin (k+1)) (e : Bool) {u : Space k}
    (h : 0 < remaining a j u) : ContDiffAt ℝ 2 (graph a j e) u := by
  apply (contDiffAt_piLp 2).2
  intro i
  refine j.succAboveCases ?_ (fun l => ?_) i
  · simp_rw [graph_at]
    exact contDiffAt_const.mul ((remaining_smooth a j).contDiffAt.sqrt h.ne')
  · simp_rw [graph_other]
    exact (EuclideanSpace.proj (𝕜:=ℝ) l).contDiff.contDiffAt

theorem graph_immersion (a : Fin (k+1) → ℝ) (j : Fin (k+1)) (e : Bool) {u : Space k}
    (h : 0 < remaining a j u) : Function.Injective (fderiv ℝ (graph a j e) u) := by
  have eqn : project j ∘ graph a j e = id := funext (project_graph a j e)
  have H := fderiv_comp u ((project_smooth j).differentiable (by norm_num) _)
    ((graph_smoothAt a j e h).differentiableAt (by norm_num))
  rw [eqn, fderiv_id] at H
  intro v w hv
  have hv' := DFunLike.congr_fun H v
  have hw' := DFunLike.congr_fun H w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv' hw'
  rw [hv] at hv'
  exact hv'.trans hw'.symm

private theorem signed_graph_at {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) (j : Fin (k+1))
    (e : Bool) {u : Space k} (h : 0 < remaining a j u) : 0 < orientation e * graph a j e u j := by
  rw [graph_at]
  have hp := mul_pos (ha j) (Real.sqrt_pos.2 h)
  cases e <;> simpa [orientation] using hp

private theorem graph_project {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) (j : Fin (k+1))
    (e : Bool) (p : surface a) (hp : 0 < orientation e * p.val j) :
    graph a j e (project j p) = p.val := by
  ext i
  refine j.succAboveCases ?_ (fun l => ?_) i
  · rw [graph_at, remaining_project, Real.sqrt_sq_eq_abs]
    cases e
    · simp [orientation] at hp ⊢
      rw [abs_of_neg (div_neg_of_neg_of_pos hp (ha j))]
      field_simp [(ha j).ne']
    · simp [orientation] at hp ⊢
      rw [abs_of_pos (div_pos hp (ha j))]
      field_simp [(ha j).ne']
  · exact graph_other a j e _ l

private theorem remaining_pos {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) (j : Fin (k+1))
    (e : Bool) (p : surface a) (hp : 0 < orientation e * p.val j) :
    0 < remaining a j (project j p) := by
  rw [remaining_project]
  apply sq_pos_of_ne_zero
  apply div_ne_zero _ (ha j).ne'
  intro heq
  simp [heq] at hp

private def chartValue (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) (j : Fin (k+1)) (e : Bool)
    (u : Space k) : surface a :=
  if h : 0 < remaining a j u then ⟨graph a j e u,graph_mem ha j e h.le⟩
  else ⟨graph a j e 0,graph_mem ha j e (by simp [remaining])⟩

private theorem chartValue_eq {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) (j : Fin (k+1)) (e : Bool)
    {u : Space k} (h : 0 < remaining a j u) :
    ((chartValue a ha j e u : surface a) : Space (k+1)) = graph a j e u := by
  simp [chartValue,h]

private theorem open_domain (a : Fin (k+1) → ℝ) (j : Fin (k+1)) :
    IsOpen {u | 0 < remaining a j u} :=
  isOpen_lt continuous_const (remaining_smooth a j).continuous

private theorem chartValue_near {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) (j : Fin (k+1))
    (e : Bool) {u : Space k} (h : 0 < remaining a j u) :
    (fun w => (chartValue a ha j e w : Space (k+1))) =ᶠ[𝓝 u] graph a j e := by
  filter_upwards [(open_domain a j).mem_nhds h] with w hw using chartValue_eq ha j e hw

def chart (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) (j : Fin (k+1)) (e : Bool) :
    OpenPartialHomeomorph (Space k) (surface a) where
  toFun := chartValue a ha j e
  invFun p := project j p
  source := {u | 0 < remaining a j u}
  target := {p | 0 < orientation e * p.val j}
  map_source' u hu := by
    change 0 < orientation e * (chartValue a ha j e u).val j
    rw [chartValue_eq ha j e hu]
    exact signed_graph_at ha j e hu
  map_target' p hp := remaining_pos ha j e p hp
  left_inv' u hu := by
    rw [chartValue_eq ha j e hu, project_graph]
  right_inv' p hp := Subtype.ext ((chartValue_eq ha j e (remaining_pos ha j e p hp)).trans
    (graph_project ha j e p hp))
  open_source := open_domain a j
  open_target := isOpen_lt continuous_const (continuous_const.mul
    ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.comp continuous_subtype_val))
  continuousOn_toFun := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    intro u hu
    exact (((graph_smoothAt a j e hu).continuousAt).congr_of_eventuallyEq (chartValue_near ha j e hu)).continuousWithinAt
  continuousOn_invFun := ((project_smooth j).continuous.comp continuous_subtype_val).continuousOn

theorem chart_eventuallyEq_graph {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) (j : Fin (k+1))
    (e : Bool) {u : Space k} (hu : u ∈ (chart a ha j e).source) :
    (fun w => (chart a ha j e w : Space (k+1))) =ᶠ[𝓝 u] graph a j e := chartValue_near ha j e hu

def atlas (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 < a i) :
    RegularManifold.EmbeddedAtlas (Space k) (surface a) (Fin (k+1) × Bool) where
  chart i := chart a ha i.1 i.2
  cover p := by
    obtain ⟨j,hj⟩ : ∃ j, p.val j ≠ 0 := by
      by_contra! h
      have eqn := p.property
      change ∑ i, (p.val i / a i)^2 = 1 at eqn
      simp [h] at eqn
    by_cases hp : 0 < p.val j
    · exact ⟨(j,true),by change 0 < orientation true * p.val j; simpa [orientation] using hp⟩
    · exact ⟨(j,false),by change 0 < orientation false * p.val j; simp [orientation]; exact lt_of_le_of_ne (le_of_not_gt hp) hj⟩
  smooth i u hu := ((graph_smoothAt a i.1 i.2 hu).congr_of_eventuallyEq
    (chartValue_near ha i.1 i.2 hu)).contDiffWithinAt
  immersion i u hu := by
    change Function.Injective (fderiv ℝ (fun w => (chartValue a ha i.1 i.2 w : Space (k+1))) u)
    rw [(chartValue_near ha i.1 i.2 hu).fderiv_eq]
    exact graph_immersion a i.1 i.2 hu

end Crossings.EllipsoidAtlas
