-- A fixed transverse ball times an axial interval has intrinsic mass proportional to the interval length, including zero-dimensional transverse fibers.
import Crossings.ChartMass
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

namespace Crossings.SliceProductMass

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.ChartMass
open scoped ENNReal NNReal

variable {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

local notation "δ" => Module.finrank ℝ (ℝ × W)
local notation "H" => μH[(δ:ℝ)]
local notation "Hₜ" => (μH[(Module.finrank ℝ W:ℝ)] : Measure W)

theorem coordinate_rectangle {r : ℝ} (hr : 0 < r) :
    ∃ K > (0:ℝ), ∀ u v : ℝ, u ≤ v → ∀ z : W,
      (μH[(Module.finrank ℝ (ℝ × W):ℝ)] : Measure (ℝ × W)).real
        (Icc u v ×ˢ closedBall z r) = K*(v-u) := by
  let ν := (volume : Measure ℝ).prod Hₜ
  let H₀ := (μH[(Module.finrank ℝ (ℝ × W):ℝ)] : Measure (ℝ × W))
  let k := addHaarScalarFactor H₀ ν
  have hk : 0 < k := addHaarScalarFactor_pos_of_isAddHaarMeasure H₀ ν
  have hb : 0 < (Hₜ).real (closedBall (0:W) r) := by
    apply ENNReal.toReal_pos _ (isCompact_closedBall (0:W) r).measure_lt_top.ne
    exact (lt_of_lt_of_le (isOpen_ball.measure_pos (μ:=Hₜ) (nonempty_ball.mpr hr))
      (measure_mono ball_subset_closedBall)).ne'
  refine ⟨(k:ℝ)*(Hₜ).real (closedBall (0:W) r),mul_pos (by exact_mod_cast hk) hb,?_⟩
  intro u v huv z
  let S := Icc u v ×ˢ closedBall z r
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : H₀ S = k • ν S :=
    measure_isAddInvariant_eq_smul_of_isCompact_closure H₀ ν hc.closure
  change H₀.real S = _
  have hreal : H₀.real S = (k:ℝ)*ν.real S := by
    simp only [measureReal_def,he,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]
  rw [hreal,show ν.real S = volume.real (Icc u v)*(Hₜ).real (closedBall z r) from measureReal_prod_prod _ _,
    Real.volume_real_Icc_of_le huv,addHaar_real_closedBall_center]
  ring

private theorem image_bound {Y Z : Type*}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {k : ℕ} {s : Set Y} {f : Y → Z} {L : ℝ≥0} (hf : LipschitzOnWith L f s)
    (small : μH[(k:ℝ)] s < ∞) :
    μH[(k:ℝ)] (f '' s) < ∞ ∧ μH[(k:ℝ)].real (f '' s) ≤ (L:ℝ)^k * μH[(k:ℝ)].real s := by
  have h := hf.hausdorffMeasure_image_le (Nat.cast_nonneg (α:=ℝ) k)
  rw [ENNReal.rpow_natCast] at h
  have finite : (L:ℝ≥0∞)^k * μH[(k:ℝ)] s < ∞ := by finiteness
  refine ⟨h.trans_lt finite,?_⟩
  simpa [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow] using ENNReal.toReal_mono finite.ne h

theorem rectangle_bounds (c : PatchChart (ℝ × W) X) {r : ℝ} (hr : 0 < r) :
    ∃ a > (0:ℝ), ∃ A > (0:ℝ), ∀ u v : ℝ, u ≤ v → ∀ z : W,
      let R := Icc u v ×ˢ closedBall z r
      (R ⊆ c.parametrization.source →
        MeasurableSet (c.parametrization '' R) ∧ a*(v-u) ≤ (H : Measure X).real (c.parametrization '' R)) ∧
      ∀ S ⊆ R, S ⊆ c.parametrization.source →
        (H : Measure X).real (c.parametrization '' S) ≤ A*(v-u) := by
  obtain ⟨K,hK,rect⟩ := coordinate_rectangle (W:=W) hr
  let B := max 1 (c.inverseConstant:ℝ)
  let L := max 1 (c.forwardConstant:ℝ)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨K/B^δ,div_pos hK (pow_pos hB _), L^δ*K,mul_pos (pow_pos hL _) hK,?_⟩
  intro u v huv z
  let R := Icc u v ×ˢ closedBall z r
  have hc : IsCompact R := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hf : (H : Measure (ℝ × W)) R < ∞ := hc.measure_lt_top
  have mass : (H : Measure (ℝ × W)).real R = K*(v-u) := rect u v huv z
  constructor
  · intro fit
    let e := c.parametrization
    have him := hc.image_of_continuousOn (e.continuousOn.mono fit)
    have fin := (image_bound (k:=δ) (c.forward.mono fit) hf).1
    have ht : e '' R ⊆ e.target := image_subset_iff.mpr (fun _ h => e.map_source (fit h))
    have inv : e.symm '' (e '' R) = R := by
      ext x
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        simpa only [e.left_inv (fit hy)] using hy
      · intro hx
        exact ⟨_,⟨x,hx,rfl⟩,e.left_inv (fit hx)⟩
    have hinv := (image_bound (k:=δ) (c.backward.mono ht) fin).2
    change (H : Measure (ℝ × W)).real (e.symm '' (e '' R)) ≤ _ at hinv
    rw [inv,mass] at hinv
    have up := hinv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.inverseConstant.coe_nonneg
      (show (c.inverseConstant:ℝ) ≤ B from le_max_right ..) _) measureReal_nonneg)
    refine ⟨him.isClosed.measurableSet,?_⟩
    apply (le_of_mul_le_mul_right (a:=B^δ) _ (pow_pos hB _))
    calc
      K / B^δ * (v-u) * B^δ = K*(v-u) := by field_simp
      _ ≤ _ := by linarith only [up]
  · intro S hSR hS
    have fin := (measure_mono hSR).trans_lt hf
    have hl := (image_bound (k:=δ) (c.forward.mono hS) fin).2
    have hle := measureReal_mono (μ:=H) hSR hf.ne
    calc
      _ ≤ (c.forwardConstant:ℝ)^δ * (H : Measure (ℝ × W)).real S := hl
      _ ≤ L^δ * (H : Measure (ℝ × W)).real R :=
        mul_le_mul (pow_le_pow_left₀ c.forwardConstant.coe_nonneg (le_max_right ..) _) hle
          measureReal_nonneg (pow_nonneg hL.le _)
      _ = _ := by rw [mass]; ring

theorem compact_belt_mass (axis : X → ℝ) {K : Set X} (hK : IsCompact K)
    (adapt : ∀ p ∈ K, ∃ c : PatchChart (ℝ × W) X, p ∈ c.parametrization.target ∧
      ∀ z ∈ c.parametrization.source, axis (c.parametrization z) = z.1) :
    ∃ A > (0:ℝ), ∀ u v : ℝ, u ≤ v →
      (H : Measure X) (K ∩ axis ⁻¹' Icc u v) < ∞ ∧
      (H : Measure X).real (K ∩ axis ⁻¹' Icc u v) ≤ A*(v-u) := by
  classical
  choose c mem axial using fun p : K => adapt p p.property
  let center (p : K) := (c p).parametrization.symm p
  let U (p : K) := (c p).parametrization '' (ball (center p) 1 ∩ (c p).parametrization.source)
  have hU (p : K) : IsOpen (U p) := (c p).parametrization.isOpen_image_of_subset_source
    (isOpen_ball.inter (c p).parametrization.open_source) inter_subset_right
  have hpU (p : K) : (p:X) ∈ U p := ⟨center p,
    ⟨mem_ball_self zero_lt_one,(c p).parametrization.map_target (mem p)⟩,
    (c p).parametrization.right_inv (mem p)⟩
  obtain ⟨F, cover⟩ := hK.elim_finite_subcover U hU
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hpU ⟨p,hp⟩⟩)
  choose a ha A hA bounds using fun p : K => rectangle_bounds (c p) (r:=1) zero_lt_one
  refine ⟨1 + ∑ p ∈ F, A p, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => (hA i).le)),?_⟩
  intro u v huv
  let B := K ∩ axis ⁻¹' Icc u v
  let T (p : K) := B ∩ U p
  have hBT : B = ⋃ p ∈ F, T p := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨p,hp,hm⟩ := mem_iUnion₂.mp (cover hx.1)
      exact mem_iUnion₂.mpr ⟨p,hp,hx,hm⟩
    · exact iUnion₂_subset (fun _ _ => inter_subset_left)
  have hT (p : K) : (H : Measure X) (T p) < ∞ ∧
      (H : Measure X).real (T p) ≤ A p*(v-u) := by
    let e := (c p).parametrization
    let S := {z | z ∈ ball (center p) 1 ∩ e.source ∧ e z ∈ B}
    let R := Icc u v ×ˢ closedBall (center p).2 1
    have hr : S ⊆ R := by
      intro z hz
      rcases hz with ⟨⟨hb,hs⟩,hB⟩
      refine ⟨?_,?_⟩
      · rw [← axial p z hs]
        exact hB.2
      · apply mem_closedBall.mpr
        exact (le_max_right (dist z.1 (center p).1) _).trans
          (by simpa only [Prod.dist_eq] using (mem_ball.mp hb).le)
    have hs : S ⊆ e.source := fun _ h => h.1.2
    have ht : T p = e '' S := by
      ext x
      constructor
      · rintro ⟨hx,z,hz,rfl⟩
        exact ⟨z,⟨hz,hx⟩,rfl⟩
      · rintro ⟨z,⟨hz,hx⟩,rfl⟩
        exact ⟨hx,z,hz,rfl⟩
    rw [ht]
    have finiteR : (H : Measure (ℝ × W)) R < ∞ :=
      (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top
    exact ⟨(image_bound (k:=δ) ((c p).forward.mono hs) ((measure_mono hr).trans_lt finiteR)).1,
      (bounds p u v huv (center p).2).2 S hr hs⟩
  change (H : Measure X) B < ∞ ∧ (H : Measure X).real B ≤ _
  rw [hBT]
  constructor
  · exact (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr (fun i _ => (hT i).1))
  · calc
      _ ≤ ∑ p ∈ F, (H : Measure X).real (T p) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ p ∈ F, A p*(v-u) := Finset.sum_le_sum (fun p _ => (hT p).2)
      _ ≤ _ := by rw [← Finset.sum_mul,add_mul,one_mul]; linarith

theorem regular_strip_belt_mass [CompactSpace X] (axis : X → ℝ) (hAxis : Continuous axis)
    {I L : Set ℝ} (hI : IsOpen I) (hL : IsCompact L) (hLI : L ⊆ I)
    (adapt : ∀ p, axis p ∈ I → ∃ c : PatchChart (ℝ × W) X, p ∈ c.parametrization.target ∧
      ∀ z ∈ c.parametrization.source, axis (c.parametrization z) = z.1) :
    ∃ A > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ v ∈ L, ∀ t ∈ Icc 0 t₀,
      let belt := {p | |axis p-v| ≤ t}
      belt ⊆ axis ⁻¹' I ∧ (H : Measure X) belt < ∞ ∧
      (H : Measure X).real belt ≤ A*t := by
  obtain ⟨ε,hε,hsub⟩ := hL.exists_cthickening_subset_open hI hLI
  let K := axis ⁻¹' cthickening ε L
  have hK : IsCompact K := (isClosed_cthickening.preimage hAxis).isCompact
  obtain ⟨C,hC,cover⟩ := compact_belt_mass axis hK (fun p hp => adapt p (hsub hp))
  refine ⟨2*C,by positivity,ε,hε,?_⟩
  intro v hv t ht
  let B := {p | |axis p-v| ≤ t}
  have inside : B ⊆ K := fun p hp => closedBall_subset_cthickening hv ε
    (mem_closedBall.mpr ((show dist (axis p) v ≤ t from by simpa only [Real.dist_eq] using (show |axis p - v| ≤ t from hp)).trans ht.2))
  have eq : B = K ∩ axis ⁻¹' Icc (v-t) (v+t) := by
    ext p
    constructor
    · intro hp
      have d := abs_le.mp (show |axis p-v| ≤ t from hp)
      exact ⟨inside hp, by change v-t ≤ axis p ∧ axis p ≤ v+t; constructor <;> linarith⟩
    · rintro ⟨_,lo,hi⟩
      change |axis p-v| ≤ t
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have mass := cover (v-t) (v+t) (by linarith [ht.1])
  change B ⊆ _ ∧ (H : Measure X) B < ∞ ∧ (H : Measure X).real B ≤ _
  refine ⟨(fun _ h => hsub (inside h)),?_⟩
  rw [eq]
  exact ⟨mass.1,by nlinarith only [mass.2]⟩

end Crossings.SliceProductMass
