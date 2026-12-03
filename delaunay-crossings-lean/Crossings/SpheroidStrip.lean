-- Lower area distortion on central strips, uniform in the aspect ratio.
import Crossings.SpheroidAreas

noncomputable section
namespace Crossings.SpheroidStrip

open Set Metric MeasureTheory MeasureTheory.Measure SpheroidProjection SpheroidAreas
open scoped ENNReal NNReal

variable {k : ℕ}

def axes (k : ℕ) (R a : ℝ) (i : Fin (k+1)) := if i=0 then R else a

theorem minor (R a : ℝ) (j : Fin (k+1)) (ha : 0<a) (hj : j≠0) :
    ∏ i, axes k R a (j.succAbove i) = R*a^(k-1) := by
  have h : (∏ i, axes k R a i) = R*a^k := by
    simp [Fin.prod_univ_succ,axes]
  rw [Fin.prod_univ_succAbove _ j] at h
  rw [show axes k R a j=a by simp [axes,hj]] at h
  have hk : 0<k := by
    by_contra! q
    have zero : k=0 := by omega
    subst k
    apply hj
    apply Fin.ext
    have := j.isLt
    simp only [Fin.val_zero]
    omega
  apply (mul_left_cancel₀ ha.ne' : ∀ {x y:ℝ}, a*x=a*y → x=y)
  rw [h,show a*(R*a^(k-1))=R*(a^(k-1)*a) by ring,←pow_succ,show k-1+1=k by omega]

theorem global {R a : ℝ} (ha : 0<a) (small : a≤R) (S : Set (X (k+1))) (unit : ∀ u∈S, ‖u‖=1)
    (hk : 0<k) :
    μH[(k:ℝ)] (diag (axes k R a) '' S) ≤ (2*(k+1) : ℕ)*(((k:ℝ≥0∞)+1)^k)*
      ENNReal.ofReal (R*a^(k-1))*μH[(k:ℝ)] S := by
  have posR := ha.trans_le small
  apply global_upper _ (fun i => by dsimp [axes]; split <;> positivity) _ S unit
  intro j
  by_cases hj : j=0
  · subst j
    simp only [Fin.zero_succAbove,axes,Fin.succ_ne_zero,ite_false,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,abs_pow,abs_of_pos ha]
    calc
      a^k = a*a^(k-1) := by conv_lhs => rw [← Nat.sub_add_cancel hk]; rw [pow_succ']; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right small (pow_nonneg ha.le _)
  · rw [minor R a j ha hj,abs_of_nonneg (by positivity)]

private theorem transverse_patch (hk : 0<k) {κ : ℝ} (_hc : 0≤κ) (hκ : κ<1) {u : X (k+1)}
    (hu : ‖u‖=1) (belt : |u 0|≤κ) :
    let L : ℝ≥0 := ⟨k/(1-κ),by positivity⟩
    ∃ j : Fin k, ∃ b, u∈patch (fun _ => 1) L j.succ b := by
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let L : ℝ≥0 := ⟨k/(1-κ),by positivity⟩
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i : Fin k => |u i.succ|) Finset.univ_nonempty
  have h1 (i) : |u i| ≤ 1 := by simpa [Real.norm_eq_abs,hu] using PiLp.norm_apply_le u i
  have hu2 := EuclideanSpace.real_norm_sq_eq u
  rw [hu,Fin.sum_univ_succ] at hu2
  have sum : ∑ i : Fin k, (u i.succ)^2 ≤ (k:ℝ)*|u j.succ| := by
    apply (Finset.sum_le_sum (g:=fun _ : Fin k => |u j.succ|) (fun i _ => ?_)).trans_eq (by simp [nsmul_eq_mul])
    have a := mul_le_mul_of_nonneg_left (h1 i.succ) (abs_nonneg (u i.succ))
    rw [mul_one,← sq, sq_abs] at a
    exact a.trans (hm i (Finset.mem_univ _))
  have b0 := mul_le_mul_of_nonneg_left (h1 0) (abs_nonneg (u 0))
  rw [mul_one,←sq,sq_abs] at b0
  have big : 1-κ ≤ (k:ℝ)*|u j.succ| := by linarith
  have positive : 0 < |u j.succ| := pos_of_mul_pos_right ((sub_pos.mpr hκ).trans_le big) (Nat.cast_nonneg _)
  have ratio : 1 ≤ (L:ℝ)*|u j.succ| := by
    change 1 ≤ ((k:ℝ)/(1-κ))*|u j.succ|
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hκ),one_mul]; exact big
  have fixed (i) : |u i / 1| ≤ (L:ℝ)*|u j.succ / 1| := by simpa using (h1 i).trans ratio
  by_cases sign : 0<u j.succ
  · exact ⟨j,true,by simpa [side] using sign,fixed⟩
  · exact ⟨j,false,by simpa [side] using lt_of_le_of_ne (le_of_not_gt sign) (abs_pos.mp positive),fixed⟩

theorem central {R a κ : ℝ} (ha : 0<a) (haR : a≤R) (hk : 0<k) (hc : 0≤κ) (hκ : κ<1)
    (S : Set (X (k+1))) (unit : ∀ u∈S, ‖u‖=1) (band : ∀ u∈S, |u 0|≤κ) :
    let L : ℝ≥0 := ⟨k/(1-κ),by positivity⟩
    ENNReal.ofReal (R*a^(k-1)) * μH[(k:ℝ)] S ≤
      (2*k : ℕ)*(((((k:ℝ≥0)*L+1:ℝ≥0):ℝ≥0∞)^k))*μH[(k:ℝ)] (diag (axes k R a) '' S) := by
  classical
  have posR := ha.trans_le haR
  let L : ℝ≥0 := ⟨k/(1-κ),by positivity⟩
  let B := ((((k:ℝ≥0)*L+1:ℝ≥0):ℝ≥0∞)^k)
  let v := ENNReal.ofReal (R*a^(k-1))
  let T := fun i : Fin k × Bool => S ∩ patch (fun _ => 1) L i.1.succ i.2
  have cover : S ⊆ ⋃ i, T i := by
    intro u hu
    obtain ⟨j,b,h⟩ := transverse_patch hk hc hκ (unit u hu) (band u hu)
    exact mem_iUnion.mpr ⟨(j,b),hu,h⟩
  have ident (u : X (k+1)) : diag (fun _ => 1) u=u := by ext i; change 1*u i=u i; ring
  let f := diag (axes k R a)
  have part (i : Fin k × Bool) : v*μH[(k:ℝ)] (T i) ≤ B*μH[(k:ℝ)] (f '' S) := by
    let j := i.1.succ
    have control (x) (hx:x∈T i) (y) (hy:y∈T i) := patch_control (fun _ => 1) (fun _ => zero_lt_one)
      L j i.2 (unit _ hx.1) (unit _ hy.1) hx.2 hy.2
    simp only [ident] at control
    have hull := graph_area j (T i) ((k:ℝ≥0)*L+1) (by simpa only [NNReal.coe_add,NNReal.coe_one,
      NNReal.coe_mul,NNReal.coe_natCast] using control)
    have inv := drop_measure j (axes k R a) (T i)
    rw [minor R a j ha (Fin.succ_ne_zero _),abs_of_nonneg (by positivity)] at inv
    have proj := (drop_lip j).hausdorffMeasure_image_le (Nat.cast_nonneg (α:=ℝ) k) (f '' T i)
    have proj' : μH[(k:ℝ)] (drop j '' (f '' T i)) ≤ μH[(k:ℝ)] (f '' S) :=
      (by simpa using proj : _ ≤ μH[(k:ℝ)] (f '' T i)).trans (measure_mono (image_mono inter_subset_left))
    calc
      _ ≤ v*(B*μH[(k:ℝ)] (drop j '' T i)) := by gcongr
      _ = B*μH[(k:ℝ)] (drop j '' (f '' T i)) := by rw [inv]; dsimp [v]; ring
      _ ≤ _ := by gcongr
  have total := (measure_mono cover (μ:=μH[(k:ℝ)])).trans (measure_iUnion_fintype_le _ T)
  change v*μH[(k:ℝ)] S ≤ _
  calc
    _ ≤ v*(∑ i, μH[(k:ℝ)] (T i)) := by gcongr
    _ = ∑ i, v*μH[(k:ℝ)] (T i) := Finset.mul_sum ..
    _ ≤ ∑ _ : Fin k × Bool, B*μH[(k:ℝ)] (f '' S) := Finset.sum_le_sum fun i _ => part i
    _ = _ := by simp [nsmul_eq_mul,B,mul_comm,mul_assoc,f,L]

end Crossings.SpheroidStrip
