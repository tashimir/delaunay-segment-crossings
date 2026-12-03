-- The horizontal affine correction for the helical quartic construction.
import Crossings.HelixGlobalFactors
import Crossings.CurveSimultaneousIncidence

noncomputable section
namespace Crossings.PerturbedTilt

open Set Filter Metric CircleGeometry HelicalContact HelicalAngularCharts SupportSlopes
open scoped Topology InnerProductSpace

abbrev Data := (Fin 4 → Space) × (Fin 4 → ℝ)

def vel : Space := WithLp.toLp 2 ![0,1,1]

theorem helix_velocity : deriv (helix 0) 0=vel := by
  have diff := ((helix_smooth 0).differentiable (by simp)) 0
  ext j
  have h := ((EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt.comp_hasDerivAt 0 diff.hasDerivAt).deriv
  change deriv (fun u => helix 0 u j) 0 = deriv (helix 0) 0 j at h
  rw [←h]
  fin_cases j
  · change deriv (fun u => 1*Real.cos u-0*Real.sin u) 0=0
    simp
  · change deriv (fun u => 1*Real.sin u+0*Real.cos u) 0=1
    simp
  · change deriv (fun u : ℝ => 0+u) 0=1
    simp

def ideal (e k ξ : ℝ) : Data :=
  (![helix 1 0,helix 2 0,helix 0 0,vel], ![2*k^2,2*(e-k)^2,0,ξ^3/3])

def data (front : ℝ → Space) (rear : Bool → ℝ → Space) (t e f w k u : ℝ) : Data :=
  let τ := t+k*w^3
  let a := rear true t
  let b := rear false (t+e*w^3)
  (![a,b,front f,deriv front u], ![power τ a/(w^3)^2,power τ b/(w^3)^2,
    power τ (front f)/(w^3)^2, deriv (fun z => power τ (front z)) u/(w^3)^2])

def chord (q : Data) (i : Fin 4) (j : Fin 3) := q.1 i j-q.1 2 j
def det (q : Data) := chord q 0 0*chord q 1 1-chord q 0 1*chord q 1 0
def gx (q : Data) := ((q.2 0-q.2 2)*chord q 1 1-(q.2 1-q.2 2)*chord q 0 1)/det q
def gy (q : Data) := (chord q 0 0*(q.2 1-q.2 2)-chord q 1 0*(q.2 0-q.2 2))/det q
def grad (q : Data) : Space := WithLp.toLp 2 ![gx q,gy q,0]
def intercept (q : Data) := q.2 2-⟪grad q,q.1 2⟫_ℝ
def slope (q : Data) := q.2 3-⟪grad q,q.1 3⟫_ℝ

theorem grad_eval (q : Data) (z : Space) : ⟪grad q,z⟫_ℝ=gx q*z 0+gy q*z 1 := by
  simp [grad,PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

theorem incidence (q : Data) (hn : det q≠0) (i : Fin 3) :
    ⟪grad q,q.1 i.castSucc⟫_ℝ+intercept q=q.2 i.castSucc := by
  simp only [intercept,grad_eval]
  fin_cases i <;> simp only [gx,gy] <;> field_simp [hn] <;> dsimp [det,chord] <;> ring

private theorem cont_xy (i : Fin 4) (j : Fin 3) : Continuous (fun q : Data => q.1 i j) :=
  (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.comp ((continuous_apply i).comp continuous_fst)

private theorem cont_chord (i : Fin 4) (j : Fin 3) : Continuous (fun q => chord q i j) :=
  (cont_xy i j).sub (cont_xy 2 j)

private theorem cont_det : Continuous det :=
  ((cont_chord 0 0).mul (cont_chord 1 1)).sub ((cont_chord 0 1).mul (cont_chord 1 0))

private theorem continuous_data {q : Data} (hq : det q≠0) :
    ContinuousAt grad q ∧ ContinuousAt intercept q ∧ ContinuousAt slope q := by
  have cv (i : Fin 4) : Continuous (fun q : Data => q.2 i) := (continuous_apply i).comp continuous_snd
  have cgx : ContinuousAt gx q := ((((cv 0).sub (cv 2)).mul (cont_chord 1 1)).sub
    (((cv 1).sub (cv 2)).mul (cont_chord 0 1))).continuousAt.div cont_det.continuousAt hq
  have cgy : ContinuousAt gy q := ((((cont_chord 0 0).mul ((cv 1).sub (cv 2))).sub
    ((cont_chord 1 0).mul ((cv 0).sub (cv 2))))).continuousAt.div cont_det.continuousAt hq
  have cg : ContinuousAt grad q := by
    apply (PiLp.continuous_toLp 2 _).continuousAt.comp (f := fun p : Data => ![gx p,gy p,0])
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> first | exact cgx | exact cgy | exact continuousAt_const
  have pt (i : Fin 4) : Continuous (fun q : Data => q.1 i) := (continuous_apply i).comp continuous_fst
  exact ⟨cg,(cv 2).continuousAt.sub (cg.inner (pt 2).continuousAt),
    (cv 3).continuousAt.sub (cg.inner (pt 3).continuousAt)⟩

theorem det_ideal (e k ξ : ℝ) : det (ideal e k ξ)=4*Real.sqrt 2 := by
  norm_num [det,chord,ideal,helix,base,screw]
  ring

theorem slope_ideal (e k ξ : ℝ) :
    slope (ideal e k ξ)=ξ^3/3-(2*e*k-e^2)/Real.sqrt 2 := by
  rw [slope,grad_eval]
  simp only [gx,gy,det_ideal]
  norm_num [chord,ideal,helix,base,screw,vel]
  field_simp
  ring

abbrev Parameters := ℝ × ℝ × ℝ
def parameters : Set Parameters := Icc (1:ℝ) 2 ×ˢ (Icc (0:ℝ) 4 ×ˢ Icc (1:ℝ) 2)
private def idealMap (p : Parameters) := ideal p.1 p.2.1 p.2.2

private theorem continuous_ideal : Continuous idealMap := by
  apply Continuous.prodMk continuous_const
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [ideal] <;> fun_prop

theorem uniform_tolerance : ∃ δ>(0:ℝ), ∃ C>(0:ℝ), ∀ e∈Icc (1:ℝ) 2, ∀ k∈Icc (0:ℝ) 4,
    ∀ ξ∈Icc (1:ℝ) 2, ∀ q : Data, dist (ideal e k ξ) q<δ →
      det q≠0 ∧ ‖grad q‖≤C ∧ |intercept q|≤C ∧ |slope q-slope (ideal e k ξ)|≤1/6 := by
  let S := idealMap '' parameters
  have cs : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_ideal
  have ns : S.Nonempty := ⟨_,⟨(1,0,1),by constructor <;> norm_num [parameters,Set.mem_prod] ,rfl⟩⟩
  have hn (p) (hp : p∈S) : det p≠0 := by
    obtain ⟨⟨e,k,ξ⟩,_,rfl⟩ := hp
    change det (ideal e k ξ)≠0
    rw [det_ideal]
    positivity
  let size := fun p => ‖grad p‖+|intercept p|
  have csz (p) (hp : p∈S) : ContinuousAt size p :=
    (continuous_data (hn _ hp)).1.norm.add (continuous_data (hn _ hp)).2.1.abs
  obtain ⟨m,_,hmax⟩ := cs.exists_isMaxOn ns (fun p hp => (csz p hp).continuousWithinAt)
  let C := size m+1
  have hC : 0<C := by dsimp [C,size]; positivity
  let good := {q : Data | det q≠0 ∧ size q<C}
  have inside : S⊆interior good := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    exact (cont_det.continuousAt.eventually_ne (hn p hp)).and
      ((csz p hp).eventually_lt continuousAt_const (show size p<C by exact lt_of_le_of_lt (hmax hp) (by dsimp [C]; linarith)))
  obtain ⟨ρ,hρ,near⟩ := cs.exists_thickening_subset_open isOpen_interior inside
  obtain ⟨σ,hσ,close⟩ := mem_uniformity_dist.mp
    (cs.uniformContinuousAt_of_continuousAt slope (fun p hp => (continuous_data (hn p hp)).2.2)
      (dist_mem_uniformity (by norm_num : (0:ℝ)<1/6)))
  refine ⟨min ρ σ,lt_min hρ hσ,C,hC,?_⟩
  intro e he k hk ξ hξ q hq
  have hp : ideal e k ξ∈S := ⟨(e,k,ξ),⟨he,hk,hξ⟩,rfl⟩
  have hgood : q∈good := interior_subset (near (mem_thickening_iff.mpr
    ⟨_,hp,by simpa only [dist_comm q] using hq.trans_le (min_le_left ..)⟩))
  have sm : ‖grad q‖+|intercept q|<C := hgood.2
  have er : dist (slope (ideal e k ξ)) (slope q)<1/6 := close (hq.trans_le (min_le_right ..)) hp
  rw [dist_comm,Real.dist_eq] at er
  exact ⟨hgood.1,by linarith [abs_nonneg (intercept q)],by linarith [norm_nonneg (grad q)],er.le⟩

end Crossings.PerturbedTilt
