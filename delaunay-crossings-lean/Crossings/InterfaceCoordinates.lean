-- Two transverse secant charts together cover a neighbourhood of the interface.
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

noncomputable section

namespace Crossings.InterfaceCoordinates

open Filter Set
open scoped Topology

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem sign_of_negative_normal {h : D × ℝ → ℝ} {x₀ : D} {L : (D × ℝ) →L[ℝ] ℝ}
    (hd : HasStrictFDerivAt h L (x₀,0)) (h0 : ∀ᶠ x in 𝓝 x₀, h (x,0) = 0)
    (hneg : L (0,1) < 0) :
    ∀ᶠ w in 𝓝 (x₀,(0:ℝ)), (0 < w.2 ↔ h w < 0) ∧ (w.2 = 0 ↔ h w = 0) := by
  let k := L (0,1)
  have hbound := hd.isLittleO.bound (show 0 < -k/2 by dsimp [k]; linarith)
  have H : Tendsto (fun w : D × ℝ => (w,(w.1,(0:ℝ)))) (𝓝 (x₀,0)) (𝓝 ((x₀,0),(x₀,0))) :=
    continuousAt_id.prodMk (continuous_fst.continuousAt.prodMk continuousAt_const)
  have hf : Tendsto (Prod.fst : D × ℝ → D) (𝓝 (x₀,0)) (𝓝 x₀) := continuous_fst.continuousAt
  filter_upwards [H.eventually hbound,hf.eventually h0] with w hw hz
  have he : w-(w.1,(0:ℝ)) = w.2 • (0,1) := by ext <;> simp
  change ‖h w-h (w.1,0)-L (w-(w.1,0))‖ ≤ (-k/2)*‖w-(w.1,0)‖ at hw
  rw [hz,sub_zero,he,L.map_smul,norm_smul] at hw
  have hunit : ‖((0:D), (1:ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [hunit,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_le] at hw
  change -( -k/2*|w.2|) ≤ h w-w.2*k ∧ h w-w.2*k ≤ -k/2*|w.2| at hw
  have hk : k < 0 := hneg
  rcases lt_trichotomy w.2 0 with ht | ht | ht
  · rw [abs_of_neg ht] at hw
    have hp : 0 < h w := by nlinarith [mul_pos_of_neg_of_neg ht hk]
    exact ⟨iff_of_false (not_lt_of_gt ht) (not_lt_of_gt hp),iff_of_false ht.ne hp.ne'⟩
  · rw [ht,abs_zero] at hw
    have hh : h w = 0 := by linarith
    simp [ht,hh]
  · rw [abs_of_pos ht] at hw
    have hp : h w < 0 := by nlinarith [mul_neg_of_pos_of_neg ht hk]
    exact ⟨iff_of_true ht hp,iff_of_false ht.ne' hp.ne⟩

variable [CompleteSpace D]

theorem two_chart_coordinates {P M : D × ℝ → F} {x₀ : D}
    (A B : (D × ℝ) ≃L[ℝ] F)
    (dp : HasStrictFDerivAt P (A : (D × ℝ) →L[ℝ] F) (x₀,0))
    (dm : HasStrictFDerivAt M (B : (D × ℝ) →L[ℝ] F) (x₀,0))
    (face : ∀ᶠ x in 𝓝 x₀, P (x,0) = M (x,0))
    (opposite : (B.symm (A (0,1))).2 < 0) :
    ∃ gp gm : F → D × ℝ,
      Tendsto gp (𝓝 (P (x₀,0))) (𝓝 (x₀,0)) ∧ Tendsto gm (𝓝 (P (x₀,0))) (𝓝 (x₀,0)) ∧
      (∀ᶠ w in 𝓝 (x₀,(0:ℝ)), gp (P w) = w ∧ gm (M w) = w) ∧
      ∀ᶠ y in 𝓝 (P (x₀,0)), P (gp y) = y ∧ M (gm y) = y ∧
        (0 < (gp y).2 ↔ (gm y).2 < 0) ∧ ((gp y).2 = 0 ↔ (gm y).2 = 0) := by
  let w₀ := (x₀,(0:ℝ))
  let gp := dp.localInverse P A w₀
  let gm := dm.localInverse M B w₀
  have hface : P w₀ = M w₀ := face.self_of_nhds
  have hdm : HasStrictFDerivAt gm (B.symm : F →L[ℝ] D × ℝ) (P w₀) :=
    hface ▸ dm.to_localInverse
  let proj := ContinuousLinearMap.snd ℝ D ℝ
  let h (w : D × ℝ) := (gm (P w)).2
  let L := proj.comp ((B.symm : F →L[ℝ] D × ℝ).comp (A : (D × ℝ) →L[ℝ] F))
  have hd : HasStrictFDerivAt h L w₀ :=
    proj.hasStrictFDerivAt.comp w₀ (hdm.comp w₀ dp)
  have hzero : ∀ᶠ x in 𝓝 x₀, h (x,0) = 0 := by
    have lift : Tendsto (fun x : D => (x,(0:ℝ))) (𝓝 x₀) (𝓝 w₀) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [face,lift.eventually dm.eventually_left_inverse] with x he hi
    change (gm (P (x,0))).2 = 0
    rw [he]
    exact congrArg Prod.snd hi
  have hsign := sign_of_negative_normal hd hzero opposite
  have hm : Tendsto gm (𝓝 (P w₀)) (𝓝 w₀) := hface ▸ dm.localInverse_tendsto
  have gmRight : ∀ᶠ y in 𝓝 (P w₀), M (gm y) = y := hface ▸ dm.eventually_right_inverse
  refine ⟨gp,gm,dp.localInverse_tendsto,hm,dp.eventually_left_inverse.and dm.eventually_left_inverse,?_⟩
  filter_upwards [dp.eventually_right_inverse,gmRight,dp.localInverse_tendsto.eventually hsign]
    with y hp hm' hs
  change (0 < (gp y).2 ↔ (gm (P (gp y))).2 < 0) ∧ ((gp y).2 = 0 ↔ (gm (P (gp y))).2 = 0) at hs
  rw [hp] at hs
  exact ⟨hp,hm',hs⟩

def sideMap (q p : D → F) (w : D × ℝ) : F := q w.1 + w.2 • (p w.1-q w.1)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] in
theorem sideMap_eq_affine (q p : D → F) (w : D × ℝ) :
    sideMap q p w = (1-w.2) • q w.1 + w.2 • p w.1 := by
  simp only [sideMap,sub_smul,one_smul,smul_sub]
  abel

private def block (A : D →L[ℝ] F) (v : F) : (D × ℝ) →L[ℝ] F :=
  A.comp (ContinuousLinearMap.fst ℝ D ℝ) + (ContinuousLinearMap.snd ℝ D ℝ).smulRight v

omit [CompleteSpace D] in
private theorem sideMap_derivative {q p : D → F} {x₀ : D}
    (hq : ContDiffAt ℝ 1 q x₀) (hp : ContDiffAt ℝ 1 p x₀) :
    HasStrictFDerivAt (sideMap q p) (block (fderiv ℝ q x₀) (p x₀-q x₀)) (x₀,0) := by
  have Q := (hq.hasStrictFDerivAt one_ne_zero).comp (x₀,(0:ℝ)) (f := Prod.fst) hasStrictFDerivAt_fst
  have P := (hp.hasStrictFDerivAt one_ne_zero).comp (x₀,(0:ℝ)) (f := Prod.fst) hasStrictFDerivAt_fst
  have t := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (x₀,(0:ℝ)))).smul (P.sub Q)
  convert Q.add t using 1
  · rfl
  · simp [block]

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ F]

omit [CompleteSpace D] in
private theorem block_equiv (A : D →L[ℝ] F) (v : F) (N : F →L[ℝ] ℝ)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ D + 1) (hi : Function.Injective A)
    (normal : ∀ u, N (A u) = 0) (trans : N v ≠ 0) :
    ∃ B : (D × ℝ) ≃L[ℝ] F, (B : (D × ℝ) →L[ℝ] F) = block A v := by
  have inject : Function.Injective (block A v) := by
    apply (injective_iff_map_eq_zero (block A v)).2
    intro w hw
    change A w.1 + w.2 • v = 0 at hw
    have hh := congrArg N hw
    simp only [map_add,map_smul,normal,zero_add,map_zero,smul_eq_mul] at hh
    have hz : w.2 = 0 := (mul_eq_zero.mp hh).resolve_right trans
    rw [hz,zero_smul,add_zero] at hw
    exact Prod.ext (hi (hw.trans A.map_zero.symm)) hz
  have dim : Module.finrank ℝ (D × ℝ) = Module.finrank ℝ F := by
    simpa [Module.finrank_prod] using hdim.symm
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (block A v).toLinearMap) dim).mp inject
  exact ⟨(LinearEquiv.ofBijective (block A v).toLinearMap ⟨inject,surj⟩).toContinuousLinearEquiv,rfl⟩

theorem secant_coordinates (q p m : D → F) (x₀ : D) (N : F →L[ℝ] ℝ)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ D + 1)
    (hq : ContDiffAt ℝ 1 q x₀) (hp : ContDiffAt ℝ 1 p x₀) (hm : ContDiffAt ℝ 1 m x₀)
    (rank : Function.Injective (fderiv ℝ q x₀))
    (normal : ∀ u, N (fderiv ℝ q x₀ u) = 0)
    (plus : 0 < N (p x₀-q x₀)) (minus : N (m x₀-q x₀) < 0) :
    ∃ gp gm : F → D × ℝ, ContDiffAt ℝ 1 gp (q x₀) ∧ ContDiffAt ℝ 1 gm (q x₀) ∧
      Tendsto gp (𝓝 (q x₀)) (𝓝 (x₀,0)) ∧
      Tendsto gm (𝓝 (q x₀)) (𝓝 (x₀,0)) ∧
      (∀ᶠ w in 𝓝 (x₀,(0:ℝ)), gp (sideMap q p w) = w ∧ gm (sideMap q m w) = w) ∧
      ∀ᶠ y in 𝓝 (q x₀), sideMap q p (gp y) = y ∧ sideMap q m (gm y) = y ∧
        (0 < (gp y).2 ↔ (gm y).2 < 0) ∧ ((gp y).2 = 0 ↔ (gm y).2 = 0) := by
  let A := fderiv ℝ q x₀
  obtain ⟨P,hP⟩ := block_equiv A (p x₀-q x₀) N hdim rank normal plus.ne'
  obtain ⟨M,hM⟩ := block_equiv A (m x₀-q x₀) N hdim rank normal minus.ne
  have dp : HasStrictFDerivAt (sideMap q p) (P : (D × ℝ) →L[ℝ] F) (x₀,0) :=
    hP ▸ sideMap_derivative hq hp
  have dm : HasStrictFDerivAt (sideMap q m) (M : (D × ℝ) →L[ℝ] F) (x₀,0) :=
    hM ▸ sideMap_derivative hq hm
  let w := M.symm (P (0,1))
  have he := M.apply_symm_apply (P (0,1))
  change (M : (D × ℝ) →L[ℝ] F) w = (P : (D × ℝ) →L[ℝ] F) (0,1) at he
  rw [hM,hP] at he
  change A w.1 + w.2 • (m x₀-q x₀) = A 0 + (1:ℝ) • (p x₀-q x₀) at he
  have e := congrArg N he
  have nzero : N (A w.1) = 0 := normal w.1
  simp only [map_add,map_smul,nzero,map_zero,zero_add,one_smul,smul_eq_mul] at e
  have hw : w.2 < 0 := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos h minus.le]
  obtain ⟨gp,gm,hgp,hgm,hleft,hright⟩ :=
    two_chart_coordinates P M dp dm (.of_forall (fun x => by simp [sideMap])) hw
  have cP : ContDiffAt ℝ 1 (sideMap q p) (x₀,(0:ℝ)) := by
    unfold sideMap
    fun_prop
  have cM : ContDiffAt ℝ 1 (sideMap q m) (x₀,(0:ℝ)) := by
    unfold sideMap
    fun_prop
  have hcp : ContDiffAt ℝ 1 gp (sideMap q p (x₀,0)) :=
    (cP.to_localInverse dp.hasFDerivAt one_ne_zero).congr_of_eventuallyEq
      (dp.localInverse_unique (hleft.mono fun _ h => h.1))
  have hcm : ContDiffAt ℝ 1 gm (sideMap q m (x₀,0)) :=
    (cM.to_localInverse dm.hasFDerivAt one_ne_zero).congr_of_eventuallyEq
      (dm.localInverse_unique (hleft.mono fun _ h => h.2))
  refine ⟨gp,gm,?_,?_,?_,?_,hleft,?_⟩
  all_goals first | simpa only [sideMap,zero_smul,add_zero] using hcp
                  | simpa only [sideMap,zero_smul,add_zero] using hcm
                  | simpa only [sideMap,zero_smul,add_zero] using hgp
                  | simpa only [sideMap,zero_smul,add_zero] using hgm
                  | simpa only [sideMap,zero_smul,add_zero] using hright

omit [NormedSpace ℝ D] [NormedSpace ℝ F] [CompleteSpace D] [FiniteDimensional ℝ D] [FiniteDimensional ℝ F] in

theorem open_neighbourhood_of_halves {P M : D × ℝ → F} {gp gm : F → D × ℝ}
    {x₀ : D} {y₀ : F} {W : Set (D × ℝ)} (hW : W ∈ 𝓝 (x₀,0))
    (lp : Tendsto gp (𝓝 y₀) (𝓝 (x₀,0))) (lm : Tendsto gm (𝓝 y₀) (𝓝 (x₀,0)))
    (h : ∀ᶠ y in 𝓝 y₀, P (gp y) = y ∧ M (gm y) = y ∧
      (0 < (gp y).2 ↔ (gm y).2 < 0) ∧ ((gp y).2 = 0 ↔ (gm y).2 = 0)) :
    ∃ U : Set F, IsOpen U ∧ y₀ ∈ U ∧ U ⊆
      P '' (W ∩ {w | 0 ≤ w.2}) ∪ M '' (W ∩ {w | 0 ≤ w.2}) := by
  have H : ∀ᶠ y in 𝓝 y₀, y ∈
      P '' (W ∩ {w | 0 ≤ w.2}) ∪ M '' (W ∩ {w | 0 ≤ w.2}) := by
    filter_upwards [lp hW,lm hW,h] with y hp hm hy
    rcases le_or_gt 0 (gp y).2 with h | h
    · exact Or.inl ⟨gp y,⟨hp,h⟩,hy.1⟩
    · have hnn := mt hy.2.2.1.mpr (not_lt_of_gt h)
      exact Or.inr ⟨gm y,⟨hm,le_of_not_gt hnn⟩,hy.2.1⟩
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp H
  exact ⟨U,ho,hy,hU⟩

end Crossings.InterfaceCoordinates
