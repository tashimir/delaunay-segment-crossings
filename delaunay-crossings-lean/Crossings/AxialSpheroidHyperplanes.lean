-- The intersection of a sphere with an affine hyperplane has zero intrinsic area.
import Crossings.AxialSpheroid
import Crossings.SliceGeneralPosition
import Crossings.SegmentAvoidance

noncomputable section

namespace Crossings.AxialSpheroidHyperplanes

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.Secant Crossings.AxialSpheroid
open scoped InnerProductSpace ENNReal

theorem section_null {k : ℕ} (hk : 0<k) {v : Site (k+1)} (hv : v ≠ 0) (c : ℝ) :
    μH[(k:ℝ)] (unit k ∩ {x | ⟪v,x⟫_ℝ=c})=0 := by
  let E := Site (k+1)
  let P : Submodule ℝ E := (ℝ ∙ v)ᗮ
  let _ : Fact (Module.finrank ℝ E=k+1) := ⟨by simp [E,Site]⟩
  have rank : Module.finrank ℝ P=k := Submodule.finrank_orthogonal_span_singleton hv
  let _ : Nontrivial P := Module.finrank_pos_iff.mp (rank ▸ hk)
  let H : Measure P := μH[(Module.finrank ℝ P:ℝ)]
  let _ : IsAddHaarMeasure H := by dsimp [H]; infer_instance
  let t := c/‖v‖^2
  let o := t • v
  have ho : ⟪v,o⟫_ℝ=c := by
    rw [show ⟪v,o⟫_ℝ=t*‖v‖^2 by simp [o,real_inner_smul_right]]
    exact div_mul_cancel₀ c (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  let g (u : P) : E := o+u.val
  have iso : Isometry g := (IsometryEquiv.addLeft o).isometry.comp isometry_subtype_coe
  let Z := unit k ∩ {x | ⟪v,x⟫_ℝ=c}
  rcases Z.eq_empty_or_nonempty with hz|⟨p,hp⟩
  · rw [show unit k ∩ {x | ⟪v,x⟫_ℝ=c}=Z from rfl,hz,measure_empty]
  have normsq (x : E) (hx : x∈Z) : ‖x-o‖^2=1-2*t*c+‖o‖^2 := by
    have norm : ‖x‖=1 := by simpa [unit] using hx.1
    rw [norm_sub_sq_real,norm,show ⟪x,o⟫_ℝ=t*c from
      (real_inner_smul_right x v t).trans (congrArg (t*·) ((real_inner_comm x v).symm.trans hx.2))]
    ring
  have sub : Z ⊆ g '' sphere (0:P) ‖p-o‖ := by
    intro x hx
    have perp : x-o∈P := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [inner_sub_right,hx.2,ho,sub_self])
    refine ⟨⟨x-o,perp⟩,?_,?_⟩
    · rw [mem_sphere,dist_zero_right]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((normsq x hx).trans (normsq p hp).symm)
    · dsimp [g]; abel
  apply measure_mono_null sub
  rw [iso.hausdorffMeasure_image (Or.inl (by positivity))]
  simpa only [H,rank] using addHaar_sphere H 0 ‖p-o‖

theorem intrinsic_section_null {k : ℕ} (hk : 0<k) {v : Site (k+1)} (hv : v≠0) (c : ℝ) :
    (μH[(k:ℝ)] : Measure (unit k)) {u | ⟪v,(u:Site (k+1))⟫_ℝ=c}=0 := by
  change μH[(k:ℝ)] (Subtype.val ⁻¹' {x | ⟪v,x⟫_ℝ=c})=0
  rw [isometry_subtype_coe.hausdorffMeasure_preimage (Or.inl (by positivity)),Subtype.range_coe,inter_comm]
  exact section_null hk hv c

theorem pulled_hyperplane_null {k : ℕ} (hk : 0<k) (T : Site (k+1) ≃L[ℝ] Site (k+1))
    (μ : Measure (T '' unit k)) (ac : μ ≪ μH[(k:ℝ)]) :
    SliceGeneralPosition.HyperplaneNull
      (μ.map (fun p => ((siteMap T (unit k)).symm p : Site (k+1)))) := by
  intro v hv c
  let A : Set (unit k) := {x | ⟪v,(x:Site (k+1))⟫_ℝ=c}
  let e := siteMap T (unit k)
  have lip : LipschitzWith ‖T.toContinuousLinearMap‖₊ e := by
    intro x y
    exact T.toContinuousLinearMap.lipschitzWith x.val y.val
  have base := intrinsic_section_null hk hv c
  have zero : (μH[(k:ℝ)] : Measure (T '' unit k)) (e '' A)=0 := by
    apply le_antisymm _ (by positivity)
    apply (lip.hausdorffMeasure_image_le (by positivity : 0≤(k:ℝ)) A).trans
    change _* (μH[(k:ℝ)] : Measure (unit k)) {u | ⟪v,(u:Site (k+1))⟫_ℝ=c} ≤ 0
    rw [base,mul_zero]
  have meas : Measurable (fun p : (T '' unit k) => ((siteMap T (unit k)).symm p : Site (k+1))) :=
    measurable_subtype_coe.comp e.symm.continuous.measurable
  rw [Measure.map_apply meas (isClosed_eq (by fun_prop) continuous_const).measurableSet]
  apply ac
  apply measure_mono_null _ zero
  intro x hx
  exact ⟨e.symm x,hx,e.apply_symm_apply x⟩

end Crossings.AxialSpheroidHyperplanes
