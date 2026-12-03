-- Uniform normalized value and first-derivative estimates for the reference helices.
import Crossings.PerturbedTilt

noncomputable section
namespace Crossings.PerturbedTilt
open Set Filter Metric CircleGeometry HelicalContact HelicalAngularCharts HelixGlobal Real
open scoped Topology

private abbrev Window := ℝ × ℝ × ℝ × ℝ
private def W : Set Window := Icc (1:ℝ) 2 ×ˢ (Icc (0:ℝ) 4 ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2))

private def scaled (p : Window × ℝ) : Fin 5 → ℝ :=
  let e := p.1.1
  let k := p.1.2.1
  let F := p.1.2.2.1
  let U := p.1.2.2.2
  let w := p.2
  ![rearCoeff true (-k*w^3)*k^2,rearCoeff false ((e-k)*w^3)*(e-k)^2,
    frontCoeff ((F-k*w)*w^2)*(F-k*w)^4*w^2,(U-k*w)^3/3,|U-k*w|^5*w^4/50]

private theorem scaled_continuous : Continuous scaled := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [scaled]
  · apply Continuous.mul ((rearCoeff_continuous true).comp (by fun_prop)); fun_prop
  · apply Continuous.mul ((rearCoeff_continuous false).comp (by fun_prop)); fun_prop
  · apply Continuous.mul ((frontCoeff_continuous.comp (by fun_prop)).mul (by fun_prop)); fun_prop
  · fun_prop
  · fun_prop

private theorem scaled_zero (p : Window) :
    scaled (p,0) = ![2*p.2.1^2,2*(p.1-p.2.1)^2,0,p.2.2.2^3/3,0] := by
  ext i
  fin_cases i <;> simp [scaled,rearCoeff,coeff]

theorem exact_heights {δ : ℝ} (hd : 0<δ) :
    ∃ ω>(0:ℝ), ∀ w∈Ioo (0:ℝ) ω, ∀ e∈Icc (1:ℝ) 2, ∀ k∈Icc (0:ℝ) 4,
      ∀ F∈Icc (1:ℝ) 2, ∀ U∈Icc (1:ℝ) 2,
      |rear (rearHeight true) (-k*w^3)/(w^3)^2-2*k^2|<δ ∧
      |rear (rearHeight false) ((e-k)*w^3)/(w^3)^2-2*(e-k)^2|<δ ∧
      |front ((F-k*w)*w^2)/(w^3)^2|<δ ∧
      |2*((U-k*w)*w^2-sin ((U-k*w)*w^2))/(w^3)^2-U^3/3|<δ := by
  have K : IsCompact (W ×ˢ ({0}:Set ℝ)) :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).prod isCompact_singleton
  obtain ⟨σ,hσ,close⟩ := mem_uniformity_dist.mp (K.uniformContinuousAt_of_continuousAt scaled
    (fun _ _ => scaled_continuous.continuousAt) (dist_mem_uniformity (by linarith : (0:ℝ)<δ/2)))
  refine ⟨min σ (1/4),lt_min hσ (by norm_num),?_⟩
  intro w hw e he k hk F hF U hU
  let p : Window := (e,k,F,U)
  have h0 : (p,(0:ℝ))∈W ×ˢ ({0}:Set ℝ) := ⟨⟨he,hk,hF,hU⟩,rfl⟩
  have dw : dist (p,(0:ℝ)) (p,w)<σ := by
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hw.1] using And.intro hσ (hw.2.trans_le (min_le_left σ (1/4)))
  have all : dist (scaled (p,w)) (scaled (p,0))<δ/2 := by
    rw [dist_comm]; exact close dw h0
  rw [scaled_zero] at all
  have each := (dist_pi_lt_iff (by linarith : 0<δ/2)).mp all
  have bound (i : Fin 5) := each i
  have eqA : rear (rearHeight true) (-k*w^3)/(w^3)^2=scaled (p,w) 0 := by
    rw [rear_factor true]
    change _=rearCoeff true (-k*w^3)*k^2
    field_simp [hw.1.ne']
  have eqB : rear (rearHeight false) ((e-k)*w^3)/(w^3)^2=scaled (p,w) 1 := by
    rw [rear_factor false]
    change _=rearCoeff false ((e-k)*w^3)*(e-k)^2
    field_simp [hw.1.ne']
  have eqF : front ((F-k*w)*w^2)/(w^3)^2=scaled (p,w) 2 := by
    rw [front_factor]
    change _=frontCoeff ((F-k*w)*w^2)*(F-k*w)^4*w^2
    field_simp [hw.1.ne']
  rw [eqA,eqB,eqF]
  have dd : δ/2<δ := by linarith
  have eb := bound 2
  change |scaled (p,w) 2-0|<δ/2 at eb
  rw [sub_zero] at eb
  refine ⟨(bound 0).trans dd,(bound 1).trans dd,eb.trans dd,?_⟩
  let z := (U-k*w)*w^2
  have w' := hw.2.trans_le (min_le_right ..)
  have kw : 0≤k*w := mul_nonneg hk.1 hw.1.le
  have kw' : k*w≤1 := by nlinarith [mul_le_mul_of_nonneg_right hk.2 hw.1.le]
  have zw : 0≤U-k*w := by linarith [hU.1]
  have zw' : U-k*w≤2 := by linarith [hU.2]
  have zpos : 0≤z := mul_nonneg zw (sq_nonneg w)
  have zz : |z|≤1 := by
    rw [abs_of_nonneg zpos]
    have sq := (sq_le_sq₀ hw.1.le (by norm_num : (0:ℝ)≤1/4)).mpr w'.le
    nlinarith [mul_le_mul_of_nonneg_right zw' (sq_nonneg w)]
  have error := slope_error zz
  have divide : (z^3/3)/(w^3)^2=(U-k*w)^3/3 := by dsimp [z]; field_simp [hw.1.ne']
  have small := bound 4
  change abs ((abs (U-k*w))^5*w^4/50-0) < δ/2 at small
  rw [sub_zero,abs_of_nonneg (by positivity),abs_of_nonneg zw] at small
  have cmp : |(2*(z-sin z))/(w^3)^2-(U-k*w)^3/3|≤(U-k*w)^5*w^4/50 := by
    rw [←divide,←sub_div,abs_div,abs_of_nonneg (sq_nonneg (w^3)),div_le_iff₀ (pow_pos (pow_pos hw.1 3) 2)]
    rw [abs_of_nonneg zpos] at error
    apply error.trans
    dsimp [z]
    apply le_of_eq
    ring
  have cubic := bound 3
  change |(U-k*w)^3/3-U^3/3|<δ/2 at cubic
  exact (abs_sub_le _ ((U-k*w)^3/3) _).trans_lt (by linarith [cmp])

end Crossings.PerturbedTilt
