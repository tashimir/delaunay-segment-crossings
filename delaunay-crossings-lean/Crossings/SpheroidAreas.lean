-- Uniform area distortion for a diagonal ellipsoid from finitely many graph projections.
import Crossings.SpheroidProjection

noncomputable section
namespace Crossings.SpheroidAreas

open Set Metric MeasureTheory MeasureTheory.Measure SpheroidProjection
open scoped ENNReal NNReal

variable {k : ℕ}

def side (b : Bool) (v : ℝ) := if b then 0<v else v<0

def patch (r : Fin (k+1) → ℝ) (L : ℝ≥0) (j : Fin (k+1)) (b : Bool) : Set (X (k+1)) :=
  {u | side b (u j/r j) ∧ ∀ i, |u i/r i| ≤ L*|u j/r j|}

private theorem same_sign {s t : ℝ} {b : Bool} (hs : side b s) (ht : side b t) :
    s+t ≠ 0 ∧ |s+t| = |s|+|t| := by
  cases b
  · change s<0 at hs; change t<0 at ht
    have sum := add_neg hs ht
    exact ⟨sum.ne,by simp [abs_of_neg hs,abs_of_neg ht,abs_of_neg sum,add_comm]⟩
  · change 0<s at hs; change 0<t at ht
    have sum := add_pos hs ht
    exact ⟨sum.ne',by simp [abs_of_pos hs,abs_of_pos ht,abs_of_pos sum]⟩

theorem patch_control (r : Fin (k+1) → ℝ) (pr : ∀ i, 0<r i) (L : ℝ≥0)
    (j : Fin (k+1)) (b : Bool) {u v : X (k+1)} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (pu : u∈patch r L j b) (pv : v∈patch r L j b) :
    dist (diag r u) (diag r v) ≤ ((k:ℝ)*L+1)*dist (drop j (diag r u)) (drop j (diag r v)) := by
  let z := fun i => u i/r i+v i/r i
  have eq : ∑ i, z i*(diag r u i-diag r v i)=0 := by
    have H (i) : z i*(diag r u i-diag r v i)=(u i)^2-(v i)^2 := by
      change (u i/r i+v i/r i)*(r i*u i-r i*v i)=_
      field_simp [(pr i).ne']; ring
    simp_rw [H,Finset.sum_sub_distrib,←EuclideanSpace.real_norm_sq_eq,hu,hv,sub_self]
  have h := same_sign pu.1 pv.1
  apply graph_distance j L.coe_nonneg h.1 _ eq
  intro i
  change |u i/r i+v i/r i| ≤ L*|u j/r j+v j/r j|
  rw [h.2,mul_add]
  exact (abs_add_le ..).trans (add_le_add (pu.2 _) (pv.2 _))

private theorem max_patch (r : Fin (k+1) → ℝ) (pr : ∀ i, 0<r i) {u : X (k+1)}
    (hu : ‖u‖=1) : ∃ j b, u∈patch r 1 j b := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ (fun i => |u i/r i|) Finset.univ_nonempty
  have nonzero : u j/r j ≠ 0 := by
    intro zero
    have all (i) : u i=0 := by
      have le := h i (Finset.mem_univ i)
      rw [zero,abs_zero,abs_nonpos_iff] at le
      exact (div_eq_zero_iff.mp le).resolve_right (pr i).ne'
    have : u=0 := by ext; exact all _
    simp [this] at hu
  refine ⟨j,decide (0<u j/r j),?_,fun i => by simpa using h i (Finset.mem_univ _)⟩
  by_cases hpos : 0<u j/r j
  · simp [side,hpos]
  · have neg := lt_of_le_of_ne (le_of_not_gt hpos) nonzero
    simpa [side,hpos] using neg

private theorem area_piece (r : Fin (k+1) → ℝ) (pr : ∀ i, 0<r i) (L : ℝ≥0)
    (S : Set (X (k+1))) (unit : ∀ u∈S, ‖u‖=1) (j : Fin (k+1)) (b : Bool)
    (sub : S ⊆ patch r L j b) :
    μH[(k:ℝ)] (diag r '' S) ≤ ((((k:ℝ≥0)*L+1:ℝ≥0):ℝ≥0∞)^k)*
      (ENNReal.ofReal |∏ i, r (j.succAbove i)| * μH[(k:ℝ)] (drop j '' S)) := by
  rw [←drop_measure j r S]
  apply graph_area
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  simpa only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_one] using
    patch_control r pr L j b (unit _ hu) (unit _ hv) (sub hu) (sub hv)

theorem global_upper (r : Fin (k+1) → ℝ) (pr : ∀ i, 0<r i) {D : ℝ}
    (det : ∀ j : Fin (k+1), |∏ i, r (j.succAbove i)| ≤ D)
    (S : Set (X (k+1))) (unit : ∀ u∈S, ‖u‖=1) :
    μH[(k:ℝ)] (diag r '' S) ≤ (2*(k+1) : ℕ)*(((k:ℝ≥0∞)+1)^k)*
      ENNReal.ofReal D*μH[(k:ℝ)] S := by
  classical
  let T := fun i : Fin (k+1) × Bool => S ∩ patch r 1 i.1 i.2
  have cover : diag r '' S ⊆ ⋃ i, diag r '' T i := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨j,b,h⟩ := max_patch r pr (unit _ hu)
    exact mem_iUnion.mpr ⟨(j,b),mem_image_of_mem _ ⟨hu,h⟩⟩
  have part (i : Fin (k+1) × Bool) :
      μH[(k:ℝ)] (diag r '' T i) ≤ (((k:ℝ≥0∞)+1)^k)*(ENNReal.ofReal D*μH[(k:ℝ)] S) := by
    have p := area_piece r pr 1 (T i) (fun u hu => unit u hu.1) i.1 i.2 inter_subset_right
    have q := (drop_lip i.1).hausdorffMeasure_image_le (Nat.cast_nonneg (α:=ℝ) k) (T i)
    have l : μH[(k:ℝ)] (drop i.1 '' T i) ≤ μH[(k:ℝ)] S := (by simpa using q : _ ≤ μH[(k:ℝ)] (T i)).trans
      (measure_mono inter_subset_left)
    apply p.trans
    simp only [mul_one,ENNReal.coe_add,ENNReal.coe_natCast,ENNReal.coe_one]
    gcongr
    exact det i.1
  exact (measure_mono cover).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun i _ => part i).trans_eq (by simp [nsmul_eq_mul,mul_assoc,mul_comm,mul_left_comm])))

end Crossings.SpheroidAreas
