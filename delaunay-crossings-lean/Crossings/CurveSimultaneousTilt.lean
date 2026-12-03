-- Used in tetrahedra at fourth-order contacts on smooth curves and analytic links.
import Crossings.CurveQuartetSphere
import Crossings.CircleGeometry
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
namespace Crossings.CurveSimultaneousTilt

open Set Filter Metric Topology Crossings.SupportSlopes Crossings.CircleGeometry
open scoped InnerProductSpace ContDiff

def rearGradient₁ (x y : Space) : Space :=
  (⟪y,y⟫_ℝ / gramDet x y) • x - (⟪x,y⟫_ℝ / gramDet x y) • y

def rearGradient₂ (x y : Space) : Space :=
  (⟪x,x⟫_ℝ / gramDet x y) • y - (⟪x,y⟫_ℝ / gramDet x y) • x

theorem rear_derivatives (x y w : Space) :
    ⟪rearGradient₁ x y,w⟫_ℝ=firstCoeff x y w ∧
    ⟪rearGradient₂ x y,w⟫_ℝ=secondCoeff x y w := by
  simp only [rearGradient₁,rearGradient₂,firstCoeff,secondCoeff,inner_sub_left,real_inner_smul_left,
    real_inner_comm w x,real_inner_comm w y]
  constructor <;> ring

def interpolant (F x y : Space) (vp vm vf : ℝ) : Plane Space :=
  let g := (vp-vf) • rearGradient₁ x y + (vm-vf) • rearGradient₂ x y
  ⟨g, vf-⟪g,F⟫_ℝ⟩

theorem grad_value (F x y w : Space) (vp vm vf : ℝ) :
    ⟪(interpolant F x y vp vm vf).grad,w⟫_ℝ =
    (vp-vf)*firstCoeff x y w + (vm-vf)*secondCoeff x y w := by
  simp only [interpolant,inner_add_left,real_inner_smul_left,
    (rear_derivatives x y w).1,(rear_derivatives x y w).2]

theorem interpolates (F x y : Space) (vp vm vf : ℝ) (ind : LinearIndependent ℝ ![x,y]) :
    let L := interpolant F x y vp vm vf
    L.eval F = vf ∧ L.eval (F+x)=vp ∧ L.eval (F+y)=vm := by
  have c₁ := coefficients_unique ind (a:=1) (b:=0) (v:=x) (by simp)
  have c₂ := coefficients_unique ind (a:=0) (b:=1) (v:=y) (by simp)
  dsimp only
  have hF : (interpolant F x y vp vm vf).eval F=vf := by
    simp only [Plane.eval,interpolant]; ring
  unfold Plane.eval at hF
  refine ⟨hF,?_,?_⟩
  · unfold Plane.eval
    rw [inner_add_right,grad_value F x y x,c₁.1,c₁.2]
    linarith
  · unfold Plane.eval
    rw [inner_add_right,grad_value F x y y,c₂.1,c₂.2]
    linarith

theorem constant_normal (F x y v p : Space) (vp vm vf : ℝ)
    (hx : ⟪v,x⟫_ℝ=0) (hy : ⟪v,y⟫_ℝ=0) :
    (interpolant F x y vp vm vf).eval (p+v)=(interpolant F x y vp vm vf).eval p := by
  simp [Plane.eval,inner_add_right,grad_value,firstCoeff,secondCoeff,hx,hy]

theorem derivative_on_arc {b : ℝ → Space} {u : ℝ} {v : Space} (hb : HasDerivAt b v u)
    (F x y : Space) (vp vm vf : ℝ) :
    HasDerivAt (fun t => (interpolant F x y vp vm vf).eval (b t))
      ((vp-vf)*firstCoeff x y v + (vm-vf)*secondCoeff x y v) u := by
  rw [←grad_value F]
  exact (((innerSL ℝ (interpolant F x y vp vm vf).grad).hasFDerivAt.comp_hasDerivAt u hb).add_const _)

abbrev Chords := Fin 3 → Space

theorem smooth_rear_coefficients {p : Chords} (ind : LinearIndependent ℝ ![p 0,p 1]) :
    ContDiffAt ℝ ∞ (fun q : Chords => firstCoeff (q 0) (q 1) (q 2)) p ∧
    ContDiffAt ℝ ∞ (fun q : Chords => secondCoeff (q 0) (q 1) (q 2)) p := by
  have hd := gramDet_ne_zero ind
  unfold firstCoeff secondCoeff gramDet at *
  have dot (i j : Fin 3) : ContDiffAt ℝ ∞ (fun q : Chords => ⟪q i,q j⟫_ℝ) p :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun q : Chords => q i) p).inner ℝ (by fun_prop)
  exact ⟨(((dot 2 0).mul (dot 1 1)).sub ((dot 2 1).mul (dot 0 1))).div
    (((dot 0 0).mul (dot 1 1)).sub ((dot 0 1).pow 2)) hd,
    (((dot 2 1).mul (dot 0 0)).sub ((dot 2 0).mul (dot 0 1))).div
    (((dot 0 0).mul (dot 1 1)).sub ((dot 0 1).pow 2)) hd⟩

abbrev TiltData := Chords × (Fin 3 → ℝ) × ℝ

def slope (p : TiltData) : ℝ :=
  p.2.2 - ((p.2.1 0 - p.2.1 2) * firstCoeff (p.1 0) (p.1 1) (p.1 2) +
    (p.2.1 1 - p.2.1 2) * secondCoeff (p.1 0) (p.1 1) (p.1 2))

theorem smooth_slope {p : TiltData} (ind : LinearIndependent ℝ ![p.1 0,p.1 1]) :
    ContDiffAt ℝ ∞ slope p := by
  obtain ⟨h₁,h₂⟩ := smooth_rear_coefficients ind
  unfold slope
  exact contDiffAt_snd.snd.sub (((by fun_prop : ContDiffAt ℝ ∞ (fun q : TiltData => q.2.1 0-q.2.1 2) p).mul
    (h₁.comp _ contDiffAt_fst)).add ((by fun_prop : ContDiffAt ℝ ∞ (fun q : TiltData => q.2.1 1-q.2.1 2) p).mul
    (h₂.comp _ contDiffAt_fst)))

theorem uniform_slope {S : Set TiltData} (compact : IsCompact S)
    (ind : ∀ p∈S, LinearIndependent ℝ ![p.1 0,p.1 1]) {ε : ℝ} (hε : 0<ε) :
    ∃ δ > (0:ℝ), ∀ p∈S, ∀ q : TiltData, dist p q<δ → |slope p-slope q|<ε := by
  have h := compact.uniformContinuousAt_of_continuousAt slope
    (fun p hp => (smooth_slope (ind p hp)).continuousAt) (dist_mem_uniformity hε)
  obtain ⟨δ,hδ,close⟩ := mem_uniformity_dist.mp h
  exact ⟨δ,hδ,fun p hp q hq => close hq hp⟩

theorem ideal_slope (x y v : Space) (ind : LinearIndependent ℝ ![x,y])
    {α β : ℝ} (split : α • x + β • y = v)
    (aB ap am ξ k e : ℝ) :
    slope (![x,y,v],![ap*k^2,am*(e-k)^2,0],4*aB*ξ^3) =
      4*aB*ξ^3-(ap*α)*k^2-(am*β)*(e-k)^2 := by
  obtain ⟨hc,hd⟩ := coefficients_unique ind split
  simp [slope,hc,hd]; ring

theorem normalized_derivative {b : ℝ → Space} {P : ℝ → ℝ} {u p' : ℝ} {v : Space}
    (hb : HasDerivAt b v u) (hP : HasDerivAt P p' u)
    (F x y : Space) (vp vm vf h : ℝ) :
    HasDerivAt (fun t => (P t-(interpolant F x y vp vm vf).eval (b t))/h^2)
      (slope (![x,y,v],![vp/h^2,vm/h^2,vf/h^2],p'/h^2)) u := by
  convert! (hP.sub (derivative_on_arc hb F x y vp vm vf)).div_const (h^2) using 1
  change p'/h^2 - ((vp/h^2-vf/h^2)*firstCoeff x y v+(vm/h^2-vf/h^2)*secondCoeff x y v) = _
  simp only [div_eq_mul_inv]
  ring

theorem uniform_coefficients {S : Set Chords} (compact : IsCompact S)
    (ind : ∀ p∈S, LinearIndependent ℝ ![p 0,p 1]) {ε : ℝ} (hε : 0<ε) :
    ∃ δ > (0:ℝ), ∀ p∈S, ∀ q : Chords, dist p q<δ →
      |firstCoeff (p 0) (p 1) (p 2)-firstCoeff (q 0) (q 1) (q 2)|<ε ∧
      |secondCoeff (p 0) (p 1) (p 2)-secondCoeff (q 0) (q 1) (q 2)|<ε := by
  let f (p : Chords) := (firstCoeff (p 0) (p 1) (p 2),secondCoeff (p 0) (p 1) (p 2))
  have cont (p) (hp : p∈S) : ContinuousAt f p :=
    (smooth_rear_coefficients (ind p hp)).1.continuousAt.prodMk (smooth_rear_coefficients (ind p hp)).2.continuousAt
  obtain ⟨δ,hδ,close⟩ := mem_uniformity_dist.mp
    (compact.uniformContinuousAt_of_continuousAt f cont (dist_mem_uniformity hε))
  exact ⟨δ,hδ,fun p hp q hq => max_lt_iff.mp (close hq hp)⟩

abbrev Model := Chords × (Fin 3 → ℝ)

def Dplus (m : Model) := m.2 0 * firstCoeff (m.1 0) (m.1 1) (m.1 2)
def Dminus (m : Model) := m.2 1 * secondCoeff (m.1 0) (m.1 1) (m.1 2)

def endData (m : Model) (e ξ : ℝ) (atRight : Bool) : TiltData :=
  if atRight then (m.1,![m.2 0*e^2,0,0],4*m.2 2*ξ^3)
  else (m.1,![0,m.2 1*e^2,0],4*m.2 2*ξ^3)

private theorem endData_cont (side : Bool) :
    Continuous (fun p : Model × ℝ × ℝ => endData p.1 p.2.1 p.2.2 side) := by
  cases side <;> apply Continuous.prodMk continuous_fst.fst <;> apply Continuous.prodMk
  all_goals first
    | apply continuous_pi; intro i; fin_cases i <;> dsimp [endData] <;> fun_prop
    | fun_prop

theorem endpoint_signs {S : Set Model} (compact : IsCompact S) (nonempty : S.Nonempty)
    (ind : ∀ m∈S, LinearIndependent ℝ ![m.1 0,m.1 1])
    (signs : ∀ m∈S, 0 < Dplus m ∧ Dminus m < 0 ∧ 0 ≤ m.2 2) :
    ∃ ξ₂ > (0:ℝ), ∃ δ > (0:ℝ), ∀ m∈S, ∀ e∈Icc (1:ℝ) 2, ∀ ξ∈Icc (0:ℝ) ξ₂,
      (∀ q : TiltData, dist (endData m e ξ false) q<δ → 0<slope q) ∧
      (∀ q : TiltData, dist (endData m e ξ true) q<δ → slope q<0) := by
  have contP : ContinuousOn Dplus S := fun m hm =>
    ((by fun_prop : ContinuousAt (fun q : Model => q.2 0) m).mul
      ((smooth_rear_coefficients (ind m hm)).1.continuousAt.comp continuous_fst.continuousAt)).continuousWithinAt
  have contM : ContinuousOn Dminus S := fun m hm =>
    ((by fun_prop : ContinuousAt (fun q : Model => q.2 1) m).mul
      ((smooth_rear_coefficients (ind m hm)).2.continuousAt.comp continuous_fst.continuousAt)).continuousWithinAt
  obtain ⟨l,hl,hlo⟩ := compact.exists_isMinOn nonempty contP
  obtain ⟨r,hr,hhi⟩ := compact.exists_isMaxOn nonempty contM
  obtain ⟨s,hs,hmax⟩ := compact.exists_isMaxOn nonempty
    (by fun_prop : ContinuousOn (fun m : Model => m.2 2) S)
  let a := Dplus l
  let b := -Dminus r
  let M := s.2 2
  have hA : 0<a := (signs l hl).1
  have hB : 0<b := neg_pos.mpr (signs r hr).2.1
  have hM : 0≤M := (signs s hs).2.2
  let ξ₂ := min 1 (a/(8*(M+1)))
  have hw : 0<ξ₂ := lt_min zero_lt_one (by positivity)
  let margin := min (a/4) (b/2)
  have hmarg : 0<margin := lt_min (by positivity) (by positivity)
  let K := S ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (0:ℝ) ξ₂)
  have hK : IsCompact K := compact.prod (isCompact_Icc.prod isCompact_Icc)
  let S' (side : Bool) := (fun p : Model × ℝ × ℝ => endData p.1 p.2.1 p.2.2 side) '' K
  have ends (side : Bool) := uniform_slope (S:=S' side) (hK.image (endData_cont side))
    (by rintro _ ⟨p,hp,rfl⟩; cases side <;> exact ind _ hp.1) hmarg
  obtain ⟨δ₀,hδ₀,close₀⟩ := ends false
  obtain ⟨δ₁,hδ₁,close₁⟩ := ends true
  refine ⟨ξ₂,hw,min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
  intro m hm e he ξ hξ
  have em : 1≤e^2 := by nlinarith [sq_nonneg (e-1),he.1]
  have x1 : ξ≤1 := hξ.2.trans (min_le_left ..)
  have xsmall := (le_div_iff₀ (show 0<8*(M+1) by positivity)).mp (hξ.2.trans (min_le_right ..))
  have xc : ξ^3≤ξ := by
    simpa using pow_le_pow_of_le_one hξ.1 x1 (show (1:ℕ)≤3 by decide)
  have aref : 4*m.2 2*ξ^3≤a/2 := by
    have mt : m.2 2 ≤ M := hmax hm
    have bound := mul_le_mul mt xc (pow_nonneg hξ.1 3) hM
    nlinarith [hξ.1]
  have dp : a≤Dplus m := hlo hm
  have dm : Dminus m≤ -b := by simpa [b] using hhi hm
  have dpE := mul_le_mul_of_nonneg_left em (signs m hm).1.le
  have dmE := mul_le_mul_of_nonpos_left em (signs m hm).2.1.le
  have pos : 0≤4*m.2 2*ξ^3 := by exact mul_nonneg (mul_nonneg (by norm_num) (signs m hm).2.2) (pow_nonneg hξ.1 3)
  have inS (side : Bool) : endData m e ξ side ∈ S' side := ⟨(m,e,ξ),⟨hm,he,hξ⟩,rfl⟩
  constructor
  · intro q hq
    have err := (abs_lt.mp (close₀ _ (inS false) _ (hq.trans_le (min_le_left ..)))).2
    have eqn : slope (endData m e ξ false)=4*m.2 2*ξ^3 - Dminus m*e^2 := by
      simp [endData,slope,Dminus]; ring
    rw [eqn] at err
    linarith [show margin≤b/2 from min_le_right ..]
  · intro q hq
    have err := (abs_lt.mp (close₁ _ (inS true) _ (hq.trans_le (min_le_right ..)))).1
    have eqn : slope (endData m e ξ true)=4*m.2 2*ξ^3 - Dplus m*e^2 := by
      simp [endData,slope,Dplus]; ring
    rw [eqn] at err
    linarith [show margin≤a/4 from min_le_left ..]

abbrev PlaneData := Chords × (Fin 3 → ℝ)

def planeVector (p : PlaneData) : Space × ℝ :=
  let A := interpolant (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2)
  (A.grad,A.intercept)

theorem smooth_plane {p : PlaneData} (ind : LinearIndependent ℝ ![p.1 1,p.1 2]) :
    ContDiffAt ℝ ∞ planeVector p := by
  let point (i : Fin 3) (q : PlaneData) := q.1 i
  let value (i : Fin 3) (q : PlaneData) := q.2 i
  have cp (i) : ContDiffAt ℝ ∞ (point i) p := by fun_prop
  have cv (i) : ContDiffAt ℝ ∞ (value i) p := by fun_prop
  have dot (i j : Fin 3) := (cp i).inner ℝ (cp j)
  have det := ((dot 1 1).mul (dot 2 2)).sub ((dot 1 2).pow 2)
  have nz := gramDet_ne_zero ind
  have g₁ : ContDiffAt ℝ ∞ (fun q => rearGradient₁ (point 1 q) (point 2 q)) p :=
    ((((dot 2 2).div det nz).smul (cp 1))).sub (((dot 1 2).div det nz).smul (cp 2))
  have g₂ : ContDiffAt ℝ ∞ (fun q => rearGradient₂ (point 1 q) (point 2 q)) p :=
    ((((dot 1 1).div det nz).smul (cp 2))).sub (((dot 1 2).div det nz).smul (cp 1))
  have grad := (((cv 0).sub (cv 2)).smul g₁).add (((cv 1).sub (cv 2)).smul g₂)
  exact grad.prodMk ((cv 2).sub (grad.inner ℝ (cp 0)))

theorem scale_values (p : PlaneData) (h : ℝ) :
    planeVector (p.1,h • p.2) = h • planeVector p := by
  have gr : (interpolant (p.1 0) (p.1 1) (p.1 2) (h*p.2 0) (h*p.2 1) (h*p.2 2)).grad =
      h • (planeVector p).1 := by
    dsimp [interpolant,planeVector]; module
  apply Prod.ext
  · exact gr
  · change h*p.2 2 - ⟪(interpolant (p.1 0) (p.1 1) (p.1 2) (h*p.2 0) (h*p.2 1) (h*p.2 2)).grad,p.1 0⟫_ℝ =
      h*(p.2 2-⟪(planeVector p).1,p.1 0⟫_ℝ)
    rw [gr,real_inner_smul_left]
    ring

theorem uniform_plane_bound {S : Set PlaneData} (compact : IsCompact S) (nonempty : S.Nonempty)
    (ind : ∀ p∈S, LinearIndependent ℝ ![p.1 1,p.1 2]) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ p∈S, ∀ q : PlaneData, dist p q<δ →
      ∀ h : ℝ, ‖planeVector (q.1,h^2 • q.2)‖≤C*h^2 := by
  have cont (p) (hp : p∈S) := (smooth_plane (ind p hp)).continuousAt
  obtain ⟨m,hm,hmax⟩ := compact.exists_isMaxOn nonempty (fun p hp => (cont p hp).norm.continuousWithinAt)
  obtain ⟨δ,hδ,close⟩ := mem_uniformity_dist.mp (compact.uniformContinuousAt_of_continuousAt
    planeVector cont (dist_mem_uniformity (by norm_num : (0:ℝ)<1)))
  refine ⟨‖planeVector m‖+1,by positivity,δ,hδ,?_⟩
  intro p hp q hq h
  have err : dist (planeVector p) (planeVector q)<1 := close hq hp
  have bound := dist_triangle (planeVector q) (planeVector p) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (planeVector q)] at bound
  have mx : ‖planeVector p‖≤‖planeVector m‖ := hmax hp
  rw [scale_values,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg h),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg h)
  linarith

end Crossings.CurveSimultaneousTilt
