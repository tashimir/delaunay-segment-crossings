-- Coordinate projections compare surface areas under a diagonal stretch.
import Crossings.EllipsoidAtlas
import Crossings.VolumeEvents

noncomputable section
namespace Crossings.SpheroidProjection

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

abbrev X (k : ℕ) := EuclideanSpace ℝ (Fin k)

def diag {k : ℕ} (r : Fin k → ℝ) : X k →ₗ[ℝ] X k where
  toFun x := WithLp.toLp 2 fun i => r i*x i
  map_add' _ _ := by ext; exact mul_add _ _ _
  map_smul' c x := by ext i; change r i * (c*x i) = c*(r i*x i); ring

theorem det_diag {k : ℕ} (r : Fin k → ℝ) : (diag r).det = ∏ i, r i := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have h : LinearMap.toMatrix b b (diag r) = Matrix.diagonal r := by
    ext i j
    simp only [LinearMap.toMatrix_apply,b,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    change r i*(EuclideanSpace.single j (1:ℝ) i)=_
    by_cases he : i=j <;> simp [Matrix.diagonal,he,PiLp.single_apply]
  rw [← LinearMap.det_toMatrix b,h,Matrix.det_diagonal]

def drop {k : ℕ} (j : Fin (k+1)) := EllipsoidAtlas.project j

theorem distance_sq {k : ℕ} (j : Fin (k+1)) (p q : X (k+1)) :
    dist p q ^ 2 = (p j-q j)^2 + dist (drop j p) (drop j q)^2 := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  exact Fin.sum_univ_succAbove _ j

theorem drop_lip {k : ℕ} (j : Fin (k+1)) : LipschitzWith 1 (drop j) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := distance_sq j p q
  simp only [NNReal.coe_one,one_mul]
  nlinarith [sq_nonneg (p j-q j),dist_nonneg (x:=p) (y:=q),dist_nonneg (x:=drop j p) (y:=drop j q)]

theorem drop_measure {k : ℕ} (j : Fin (k+1)) (r : Fin (k+1) → ℝ) (S : Set (X (k+1))) :
    μH[(k:ℝ)] (drop j '' (diag r '' S)) =
    ENNReal.ofReal |∏ i, r (j.succAbove i)| * μH[(k:ℝ)] (drop j '' S) := by
  have eq : drop j '' (diag r '' S) = diag (fun i => r (j.succAbove i)) '' (drop j '' S) := by
    rw [image_image,image_image]
    rfl
  rw [eq]
  have h := addHaar_image_linearMap (μH[(Module.finrank ℝ (X k):ℝ)]) (diag (fun i => r (j.succAbove i))) (drop j '' S)
  simpa only [X,finrank_euclideanSpace_fin,det_diag] using h

theorem graph_distance {k : ℕ} (j : Fin (k+1)) {p q : X (k+1)} {v : Fin (k+1) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hj : v j ≠ 0)
    (angle : ∀ i, |v i| ≤ L*|v j|) (secant : ∑ i, v i*(p i-q i)=0) :
    dist p q ≤ ((k:ℝ)*L+1)*dist (drop j p) (drop j q) := by
  let t := dist (drop j p) (drop j q)
  have ht : 0 ≤ t := dist_nonneg
  have coord (i : Fin k) : |p (j.succAbove i)-q (j.succAbove i)| ≤ t := by
    exact (PiLp.dist_apply_le (drop j p) (drop j q) i : _)
  have sum : |v j| * |p j-q j| ≤ |v j| * ((k:ℝ)*L*t) := by
    rw [←abs_mul]
    rw [Fin.sum_univ_succAbove _ j] at secant
    rw [show v j*(p j-q j)= -(∑ i : Fin k, v (j.succAbove i)*(p (j.succAbove i)-q (j.succAbove i))) by linarith,abs_neg]
    calc
      _ ≤ ∑ i : Fin k, |v (j.succAbove i)*(p (j.succAbove i)-q (j.succAbove i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k, L*|v j| * t := Finset.sum_le_sum (fun i _ => by
        rw [abs_mul]; exact mul_le_mul (angle _) (coord i) (abs_nonneg _) (mul_nonneg hL (abs_nonneg _)))
      _ = _ := by simp [nsmul_eq_mul]; ring
  have val := (le_of_mul_le_mul_left sum (abs_pos.mpr hj))
  have delta := distance_sq j p q
  have h' := sq_le_sq₀ (abs_nonneg (p j-q j)) ((mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hL) ht))
  have sq := h'.mpr val
  rw [sq_abs] at sq
  change dist p q ≤ ((k:ℝ)*L+1)*t
  change dist p q ^ 2 = (p j-q j)^2+t^2 at delta
  have hkl : 0 ≤ (k:ℝ)*L := mul_nonneg (Nat.cast_nonneg k) hL
  nlinarith only [delta,sq,dist_nonneg (x:=p) (y:=q),ht,mul_nonneg hkl (sq_nonneg t),
    mul_nonneg (add_nonneg hkl zero_le_one) ht]

theorem graph_area {k : ℕ} (j : Fin (k+1)) (S : Set (X (k+1))) (L : ℝ≥0)
    (control : ∀ x∈S, ∀ y∈S, dist x y ≤ L*dist (drop j x) (drop j y)) :
    μH[(k:ℝ)] S ≤ (L:ℝ≥0∞)^k * μH[(k:ℝ)] (drop j '' S) := by
  let f : S → X k := fun p => drop j p
  have h : AntilipschitzWith L f := AntilipschitzWith.of_le_mul_dist (fun x y => control _ x.2 _ y.2)
  have est := h.le_hausdorffMeasure_image (Nat.cast_nonneg (α:=ℝ) k) (univ : Set S)
  have i := (isometry_subtype_coe : Isometry (Subtype.val : S → X (k+1))).hausdorffMeasure_image
    (Or.inl (Nat.cast_nonneg (α:=ℝ) k)) univ
  have ran : range f = drop j '' S := by ext; simp [f]
  simpa only [image_univ,Subtype.range_coe,ran,ENNReal.rpow_natCast] using
    (i.trans_le est)

end Crossings.SpheroidProjection
