-- Local polar graphs for the three exact helical contacts on a single smooth loop.
import Crossings.HelicalContact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace Crossings.HelicalAngularCharts

open Real Set Filter CircleGeometry HelicalContact
open scoped Topology ContDiff

def base (i : Fin 3) : ℝ × ℝ := ![((1:ℝ),0),(-1,√2),(-1,-√2)] i
def helix (i : Fin 3) (u : ℝ) : Space := screw u (base i).1 (base i).2 (base i).2
def projected (p : Space) : ℝ × ℝ := (p 0+1,(p 1+p 2)/√2)

def along (i : Fin 3) (u : ℝ) : ℝ :=
  let q := projected (helix i u)
  ![q.1,q.2,-q.2] i

def across (i : Fin 3) (u : ℝ) : ℝ :=
  let q := projected (helix i u)
  ![q.2,-q.1,q.1] i

def angle (i : Fin 3) (u : ℝ) : ℝ := arctan (across i u / along i u)

private def X (x y u : ℝ) := x*cos u-y*sin u+1
private def Y (x y u : ℝ) := (x*sin u+y*cos u+(y+u))/√2

private theorem ref_proj (i : Fin 3) (u : ℝ) :
    projected (helix i u)=(X (base i).1 (base i).2 u,Y (base i).1 (base i).2 u) := rfl

theorem base_projections (i : Fin 3) :
    projected (helix i 0) = ![((2:ℝ),0),(0,2),(0,-2)] i := by
  have rt : √(2:ℝ)≠0 := by positivity
  fin_cases i <;> rw [ref_proj] <;>
    norm_num [base,X,Y,add_div,rt]

theorem distinct_directions : Function.Injective (fun i => projected (helix i 0)) := by
  intro i j eqn
  change projected (helix i 0)=projected (helix j 0) at eqn
  rw [base_projections,base_projections] at eqn
  fin_cases i <;> fin_cases j <;> norm_num at *

private theorem scalar_origins (i : Fin 3) : along i 0=2 ∧ across i 0=0 := by
  simp only [along,across,base_projections]
  fin_cases i <;> norm_num

theorem helix_smooth (i : Fin 3) : ContDiff ℝ ∞ (helix i) := by
  apply (contDiff_piLp 2).2
  intro j
  fin_cases j <;> simp [helix,screw] <;> fun_prop

private theorem coords_smooth (i : Fin 3) : ContDiff ℝ ∞ (across i) ∧ ContDiff ℝ ∞ (along i) := by
  change ContDiff ℝ ∞ (fun u => across i u) ∧ ContDiff ℝ ∞ (fun u => along i u)
  simp only [across,along,ref_proj]
  fin_cases i <;> simp [X,Y] <;> constructor <;> fun_prop

private theorem derivX (x y : ℝ) : HasDerivAt (X x y) (-y) 0 := by
  change HasDerivAt (fun u => x*cos u-y*sin u+1) (-y) 0
  simpa using (((hasDerivAt_cos 0).const_mul x).sub ((hasDerivAt_sin 0).const_mul y)).add_const 1

private theorem derivY (x y : ℝ) : HasDerivAt (Y x y) ((x+1)/√2) 0 := by
  change HasDerivAt (fun u => (x*sin u+y*cos u+(y+u))/√2) ((x+1)/√2) 0
  simpa using ((((hasDerivAt_sin 0).const_mul x).add ((hasDerivAt_cos 0).const_mul y)).add
    ((hasDerivAt_id (0:ℝ)).const_add y)).div_const (√2)

private theorem across_derivative (i : Fin 3) : HasDerivAt (across i) (√2) 0 := by
  have hsq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have rt : √(2:ℝ)≠0 := by positivity
  change HasDerivAt (fun u => across i u) (√2) 0
  simp only [across,ref_proj]
  fin_cases i
  · change HasDerivAt (Y 1 0) (√2) 0
    have eqn : √(2:ℝ)=(1+1)/√2 := (eq_div_iff rt).mpr (by nlinarith)
    exact eqn.symm ▸ derivY 1 0
  · change HasDerivAt (-(X (-1) (√2))) (√2) 0
    simpa only [neg_neg] using (derivX (-1) (√2)).neg
  · change HasDerivAt (X (-1) (-√2)) (√2) 0
    simpa only [neg_neg] using derivX (-1) (-√2)

theorem angle_derivative (i : Fin 3) : HasDerivAt (angle i) (√2/2) 0 := by
  obtain ⟨d,n⟩ := scalar_origins i
  have hd := ((coords_smooth i).2.contDiffAt.differentiableAt (by simp)).hasDerivAt (x:=0)
  have hd' : along i 0≠0 := by rw [d]; norm_num
  have der := (across_derivative i).div hd hd'
  have final := (hasDerivAt_arctan (across i 0/along i 0)).comp 0 der
  convert final using 1 <;> first | rfl | rw [n,d]; ring

theorem local_graph (i : Fin 3) : ∃ (v : ℝ → ℝ) (graph : ℝ → Space),
    v 0=0 ∧ ContDiffAt ℝ ∞ v 0 ∧ ContDiffAt ℝ ∞ graph 0 ∧
    (∀ᶠ u in 𝓝 0, v (angle i u)=u ∧ graph (angle i u)=helix i u) ∧
    (∀ᶠ x in 𝓝 0, angle i (v x)=x ∧ graph x=helix i (v x) ∧ 0<along i (v x)) := by
  have origin := scalar_origins i
  have hz : angle i 0=0 := by simp [angle,origin.2]
  have pos : 0<(√(2:ℝ))/2 := by positivity
  have along_pos : 0<along i 0 := by rw [origin.1]; norm_num
  have hs : ContDiffAt ℝ ∞ (angle i) 0 := Real.contDiff_arctan.contDiffAt.comp 0
    ((coords_smooth i).1.contDiffAt.div (coords_smooth i).2.contDiffAt along_pos.ne')
  let e : ℝ ≃L[ℝ] ℝ := .unitsEquivAut ℝ (.mk0 _ pos.ne')
  have hd : HasFDerivAt (angle i) (e : ℝ→L[ℝ]ℝ) 0 := angle_derivative i
  let v := hs.localInverse hd (by simp)
  have smooth : ContDiffAt ℝ ∞ v 0 := hz ▸ hs.to_localInverse hd (by simp)
  have orig : v 0=0 := by simpa only [hz] using hs.localInverse_apply_image hd (by simp)
  have left : ∀ᶠ u in 𝓝 0, v (angle i u)=u :=
    (hs.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
  have right : ∀ᶠ x in 𝓝 0, angle i (v x)=x :=
    hz ▸ (hs.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  have vp : ∀ᶠ x in 𝓝 0, 0<along i (v x) := by
    have h : ContinuousAt (fun x => along i (v x)) 0 := (coords_smooth i).2.continuous.continuousAt.comp smooth.continuousAt
    apply h.eventually (lt_mem_nhds (show 0<along i (v 0) by simpa only [orig] using along_pos))
  refine ⟨v,helix i ∘ v,orig,smooth,(helix_smooth i).contDiffAt.comp 0 smooth,?_,?_⟩
  · filter_upwards [left] with u hu using ⟨hu,by simp [hu]⟩
  · filter_upwards [right,vp] with x hx hp using ⟨hx,rfl,hp⟩

end Crossings.HelicalAngularCharts
