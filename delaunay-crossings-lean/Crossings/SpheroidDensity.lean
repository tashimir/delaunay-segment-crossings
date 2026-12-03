-- Uniform density of normalized surface area on an axial strip.
import Crossings.SpheroidStrip
import Crossings.AxialSpheroid
import Crossings.ChartMass

noncomputable section
namespace Crossings.SpheroidDensity

open Set Metric MeasureTheory MeasureTheory.Measure AxialSpheroid SpheroidProjection
open scoped NNReal ENNReal

variable {k : ℕ}

private theorem compare (p b u m h y t z v : ℝ)
    (hp : 0<p) (hb : 0<b) (hu : 0<u) (hm : 0<m) (hh : 0<h)
    (ht : 0<t) (hy : 0≤y)
    (lower : p*y≤b*z) (upper : z≤u*p*y) (total : t≤u*p*h)
    (belt : p*m≤b*t) (hv : v=z/t) :
    (1/(b*u))*(y/h) ≤ v ∧ v ≤ (u*b*h/m)*(y/h) := by
  subst v
  constructor
  · apply (le_div_iff₀ ht).mpr
    calc
      _ ≤ (1/(b*u))*(y/h)*(u*p*h) := by gcongr
      _ = p*y/b := by field_simp
      _ ≤ z := (div_le_iff₀ hb).mpr (by linarith)
  · apply (div_le_iff₀ ht).mpr
    calc
      z ≤ u*p*y := upper
      _ = (u*y/m)*(p*m) := by field_simp
      _ ≤ (u*y/m)*(b*t) := by gcongr
      _ = (u*b*h/m)*(y/h)*t := by field_simp

theorem ambient_image (T : X (k+1) ≃L[ℝ] X (k+1)) (A : Set (unit k)) :
    (μH[(k:ℝ)] : Measure (T '' unit k)) (siteMap T (unit k) '' A) =
      μH[(k:ℝ)] (T '' (Subtype.val '' A)) := by
  rw [← ChartMass.subtype_patch_mass]
  congr 1
  rw [Set.image_image, Set.image_image]
  rfl

theorem uniform_on_strip (hk : 0<k) {η : ℝ} (hη : 0≤η) (hη1 : η<1)
    (hfin : μH[(k:ℝ)] (unit k)<∞)
    (beltpos : 0<μH[(k:ℝ)] {x ∈ unit k | |x 0|≤η}) :
    ∃ lo > (0:ℝ), ∃ hi > (0:ℝ), ∀ {R a : ℝ} (ha : 0<a) (hR : a≤R),
      let T := stretch k R a (ha.trans_le hR) ha
      let e := siteMap T (unit k)
      let μ := ChartMass.normalizedIntrinsic (T '' unit k) k
      IsProbabilityMeasure μ ∧ ∀ A : Set (unit k), MeasurableSet A →
        (∀ x∈A, |(x:X (k+1)) 0|≤η) →
        let H := (μH[(k:ℝ)] : Measure (unit k))
        lo*(H.real A/H.real univ) ≤ (μ.map e.symm).real A ∧
        (μ.map e.symm).real A ≤ hi*(H.real A/H.real univ) := by
  classical
  let H := (μH[(k:ℝ)] : Measure (X (k+1)))
  let S := unit k
  let belt := {x ∈ S | |x 0|≤η}
  have subset : belt ⊆ S := fun x hx => hx.1
  have bf := lt_of_le_of_lt (measure_mono subset (μ:=H)) hfin
  have bpos : 0 < H.real belt := ENNReal.toReal_pos beltpos.ne' bf.ne
  have spos := bpos.trans_le (measureReal_mono subset hfin.ne)
  let U : ℝ≥0∞ := (2*(k+1) : ℕ)*(((k:ℝ≥0∞)+1)^k)
  let margin : ℝ≥0 := ⟨k/(1-η),by positivity⟩
  let B : ℝ≥0∞ := (2*k : ℕ)*(((((k:ℝ≥0)*margin+1:ℝ≥0):ℝ≥0∞)^k))
  have uf : U ≠ ∞ := by dsimp [U]; finiteness
  have bf' : B ≠ ∞ := by dsimp [B]; finiteness
  have up : 0 < U.toReal := ENNReal.toReal_pos (by dsimp [U]; positivity) uf
  have bp : 0 < B.toReal := ENNReal.toReal_pos (by dsimp [B]; positivity) bf'
  refine ⟨1/(B.toReal*U.toReal),by positivity,U.toReal*B.toReal*H.real S/H.real belt,by positivity,?_⟩
  intro R a ha hR
  let T := stretch k R a (ha.trans_le hR) ha
  let e := siteMap T S
  let μ := ChartMass.normalizedIntrinsic (T '' S) k
  let p := R*a^(k-1)
  have ppos : 0<p := mul_pos (ha.trans_le hR) (pow_pos ha _)
  have unitnorm {x : X (k+1)} (hx : x∈S) : ‖x‖=1 := by simpa [S,unit] using hx
  have raw (A : Set (X (k+1))) (hA : A ⊆ S) :
      H (T '' A) ≤ U*ENNReal.ofReal p*H A :=
    SpheroidStrip.global ha hR A (fun _ hx => unitnorm (hA hx)) hk
  have rawlo (A : Set (X (k+1))) (hA : A ⊆ belt) :
      ENNReal.ofReal p*H A ≤ B*H (T '' A) :=
    SpheroidStrip.central ha hR hk hη hη1 A (fun _ hx => unitnorm (hA hx).1) (fun _ hx => (hA hx).2)
  have finiteT (A : Set (X (k+1))) (hA : A ⊆ S) : H (T '' A) < ∞ := by
    have hf := lt_of_le_of_lt (measure_mono hA (μ:=H)) hfin
    exact lt_of_le_of_lt (raw A hA) (ENNReal.mul_lt_top (ENNReal.mul_lt_top uf.lt_top ENNReal.ofReal_lt_top) hf)
  have upper (A : Set (X (k+1))) (hA : A⊆S) :
      H.real (T '' A) ≤ U.toReal*p*H.real A := by
    have hf := lt_of_le_of_lt (measure_mono hA (μ:=H)) hfin
    have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (ENNReal.mul_lt_top uf.lt_top ENNReal.ofReal_lt_top) hf).ne (raw A hA)
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal ppos.le] using h
  have lower (A : Set (X (k+1))) (hA : A⊆belt) :
      p*H.real A ≤ B.toReal*H.real (T '' A) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_lt_top bf'.lt_top (finiteT A (hA.trans subset))).ne (rawlo A hA)
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal ppos.le] using h
  have beltlower := (lower belt Subset.rfl).trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (image_mono subset) (finiteT S Subset.rfl).ne) bp.le)
  have tpos := pos_of_mul_pos_right ((mul_pos ppos bpos).trans_le beltlower) bp.le
  have totals (V : Set (X (k+1))) :
      (μH[(k:ℝ)] : Measure V) univ = H V := by
    rw [←ChartMass.subtype_patch_mass]; simp [H]
  constructor
  · apply ChartMass.normalizedIntrinsic_probability
    · rw [totals]; exact ENNReal.toReal_pos_iff.mp tpos |>.1
    · rw [totals]; exact finiteT S Subset.rfl
  · intro A hA hstrip
    let A' := ((↑) : S → X (k+1)) '' A
    have ab : A'⊆belt := by rintro _ ⟨x,hx,rfl⟩; exact ⟨x.property,hstrip x hx⟩
    have orig : (μH[(k:ℝ)] : Measure S).real A=H.real A' := by
      simp only [measureReal_def]; rw [←ChartMass.subtype_patch_mass]
    have prob : (μ.map e.symm).real A = H.real (T '' A')/H.real (T '' S) := by
      rw [measureReal_def,Measure.map_apply e.symm.continuous.measurable hA]
      change μ.real (e.symm ⁻¹' A) = _
      rw [show e.symm ⁻¹' A=e '' A from (e.toEquiv.image_eq_preimage_symm A).symm,
        ChartMass.normalizedIntrinsic_real,measureReal_def,ambient_image,measureReal_def,totals]
      rfl
    change _*((μH[(k:ℝ)] : Measure S).real A/(μH[(k:ℝ)] : Measure S).real univ) ≤ _ ∧ _ ≤ _*(_ / _)
    rw [orig,show (μH[(k:ℝ)] : Measure S).real univ=H.real S by simp only [measureReal_def,totals]]
    exact compare p B.toReal U.toReal (H.real belt) (H.real S) (H.real A') (H.real (T '' S))
      (H.real (T '' A')) ((μ.map e.symm).real A) ppos bp up bpos spos tpos
      (measureReal_nonneg) (lower A' ab) (upper A' (ab.trans subset)) (upper S Subset.rfl)
      beltlower prob

end Crossings.SpheroidDensity
