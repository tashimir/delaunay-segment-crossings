-- Used in crossing counts along ellipsoid axes.
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

namespace Crossings.ChartMass

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

local notation "δ" => Module.finrank ℝ E
local notation "H" => μH[(δ : ℝ)]

noncomputable def unitMass (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] : ℝ :=
  (μH[(Module.finrank ℝ E : ℝ)] : Measure E).real (ball 0 1)

theorem unitMass_pos : 0 < unitMass E :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos (μ := H) (nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne

private theorem coordinate_ball_mass (x : E) {r : ℝ} (hr : 0 < r) :
    (H).real (ball x r) = r^δ * unitMass E := by
  rw [measureReal_def, addHaar_ball_of_pos H x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

private theorem image_real_le {Y Z : Type*}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {k : ℕ} {f : Y → Z} {s : Set Y} {L : ℝ≥0} (hf : LipschitzOnWith L f s)
    (hs : μH[(k : ℝ)] s < ∞) :
    μH[(k : ℝ)].real (f '' s) ≤ (L : ℝ)^k * μH[(k : ℝ)].real s := by
  have h := hf.hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) k)
  rw [ENNReal.rpow_natCast] at h
  have hfin : (L : ℝ≥0∞)^k * μH[(k : ℝ)] s ≠ ∞ := by finiteness
  have := ENNReal.toReal_mono hfin h
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow] using this

structure PatchChart (E X : Type*) [NormedAddCommGroup E] [MetricSpace X] where
  parametrization : OpenPartialHomeomorph E X
  forwardConstant : ℝ≥0
  inverseConstant : ℝ≥0
  forward : LipschitzOnWith forwardConstant parametrization parametrization.source
  backward : LipschitzOnWith inverseConstant parametrization.symm parametrization.target

omit [MeasurableSpace E] [BorelSpace E] in

theorem regular_parametrization_chart {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Set Y} (e : OpenPartialHomeomorph E V) (x : V) (hx : x ∈ e.target)
    (hC : ContDiffAt ℝ 1 (fun z => (e z : Y)) (e.symm x))
    (hreg : Function.Injective (fderiv ℝ (fun z => (e z : Y)) (e.symm x))) :
    ∃ c : PatchChart E V, x ∈ c.parametrization.target ∧
      (⇑c.parametrization : E → V) = e ∧ c.parametrization.source ⊆ e.source := by
  let f : E → Y := fun z => e z
  let D := fderiv ℝ f (e.symm x)
  have hd : HasStrictFDerivAt f D (e.symm x) := hC.hasStrictFDerivAt one_ne_zero
  obtain ⟨N, hN, hanti⟩ := D.toLinearMap.injective_iff_antilipschitz.mp hreg
  let η : ℝ≥0 := N⁻¹/2
  have hη : 0 < η := half_pos (inv_pos.mpr hN)
  have hsmall : η < N⁻¹ := half_lt_self (inv_pos.mpr hN)
  have hrem : HasStrictFDerivAt (fun z => f z - D z) (0 : E →L[ℝ] Y) (e.symm x) := by
    simpa only [sub_self, Pi.sub_def] using hd.sub D.hasStrictFDerivAt
  obtain ⟨s, hs, hres⟩ := hrem.exists_lipschitzOnWith_of_nnnorm_lt η (by simpa using hη)
  obtain ⟨K, t, ht, hfor⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r, hr, hrst⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs ht)
  let B := ball (e.symm x) r
  let u := e.restrOpen B isOpen_ball
  have hsrc : u.source ⊆ s ∩ t := inter_subset_right.trans hrst
  have hres' : LipschitzWith η ((u.source.domRestrict f) - (u.source.domRestrict D)) :=
    (hres.mono (hsrc.trans inter_subset_left)).to_restrict
  have ha : AntilipschitzWith (N⁻¹-η)⁻¹ (u.source.domRestrict f) :=
    (hanti.domRestrict u.source).add_sub_lipschitzWith hres' hsmall
  have hforward : LipschitzOnWith K u u.source := by
    apply LipschitzOnWith.of_dist_le_mul
    exact fun z hz w hw => hfor.dist_le_mul z (hsrc hz).2 w (hsrc hw).2
  have hback : LipschitzOnWith (N⁻¹-η)⁻¹ u.symm u.target := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    have h := ha.le_mul_dist ⟨u.symm p, u.map_target hp⟩ ⟨u.symm q, u.map_target hq⟩
    change dist (u.symm p) (u.symm q) ≤ _ * dist (u (u.symm p)) (u (u.symm q)) at h
    rwa [u.right_inv hp, u.right_inv hq] at h
  exact ⟨⟨u, K, _, hforward, hback⟩, ⟨hx, mem_ball_self hr⟩, rfl, inter_subset_left⟩

omit [MeasurableSpace E] [BorelSpace E] in

theorem embedded_chart_cover {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Set Y} (atlas : ∀ x : V, ∃ e : OpenPartialHomeomorph E V,
      x ∈ e.target ∧ ContDiffAt ℝ 1 (fun z => (e z : Y)) (e.symm x) ∧
        Function.Injective (fderiv ℝ (fun z => (e z : Y)) (e.symm x))) :
    ∃ c : V → PatchChart E V, ∀ x : V, x ∈ (c x).parametrization.target := by
  choose e htarget hC hreg using atlas
  choose c hc _ _ using fun x => regular_parametrization_chart (e x) x (htarget x) (hC x) (hreg x)
  exact ⟨c, hc⟩

theorem coordinate_patch_mass (c : PatchChart E X) (z : E) {r : ℝ} (hr : 0 < r)
    (hfit : ball z r ⊆ c.parametrization.source) :
    let P := c.parametrization '' ball z r
    MeasurableSet P ∧ H P < ∞ ∧
      r^δ * unitMass E ≤ (c.inverseConstant : ℝ)^δ * (H).real P ∧
      (H).real P ≤ (c.forwardConstant : ℝ)^δ * (r^δ * unitMass E) := by
  let e := c.parametrization
  let P := e '' ball z r
  have hsource : H (ball z r) < ∞ := measure_ball_lt_top
  have hupper := (c.forward.mono hfit).hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) δ)
  rw [ENNReal.rpow_natCast] at hupper
  have hfinite : H P < ∞ := hupper.trans_lt (by finiteness)
  have ht : P ⊆ e.target := image_subset_iff.mpr (fun _ h => e.map_source (hfit h))
  have hinv : e.symm '' P = ball z r := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      simpa only [e.left_inv (hfit hu)] using hu
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.left_inv (hfit hx)⟩
  have hl := image_real_le (k := δ) (c.backward.mono ht) hfinite
  change (H).real (e.symm '' P) ≤ _ at hl
  rw [hinv, coordinate_ball_mass z hr] at hl
  have hu := image_real_le (k := δ) (c.forward.mono hfit) hsource
  rw [coordinate_ball_mass z hr] at hu
  exact ⟨(e.isOpen_image_of_subset_source isOpen_ball hfit).measurableSet, hfinite, hl, hu⟩

theorem total_mass_pos_finite [Nonempty X] [CompactSpace X] {ι : Type*}
    (c : ι → PatchChart E X) (cover : ∀ x : X, ∃ i, x ∈ (c i).parametrization.target) :
    0 < (H : Measure X) univ ∧ (H : Measure X) univ < ∞ := by
  have localPatch (x : X) : ∃ P : Set X, x ∈ P ∧ IsOpen P ∧ 0 < H P ∧ H P < ∞ := by
    obtain ⟨i, hi⟩ := cover x
    let e := (c i).parametrization
    have hx : e.symm x ∈ e.source := e.map_target hi
    obtain ⟨r, hr, hfit⟩ := Metric.isOpen_iff.mp e.open_source _ hx
    obtain ⟨_, hfin, hlo, _⟩ := coordinate_patch_mass (c i) (e.symm x) hr hfit
    refine ⟨e '' ball (e.symm x) r, ⟨e.symm x, mem_ball_self hr, e.right_inv hi⟩,
      e.isOpen_image_of_subset_source isOpen_ball hfit, ?_, hfin⟩
    by_contra! hz
    have hzero := le_antisymm hz (bot_le)
    change _ ≤ _ * ((H : Measure X) (e '' ball (e.symm x) r)).toReal at hlo
    rw [hzero, ENNReal.toReal_zero, mul_zero] at hlo
    exact (mul_pos (pow_pos hr _) unitMass_pos).not_ge hlo
  let : IsLocallyFiniteMeasure (H : Measure X) := ⟨fun x => by
    obtain ⟨P, hx, ho, _, hf⟩ := localPatch x
    exact ⟨P, ho.mem_nhds hx, hf⟩⟩
  obtain ⟨P, _, _, hp, _⟩ := localPatch (Classical.arbitrary X)
  exact ⟨hp.trans_le (measure_mono (subset_univ P)), isCompact_univ.measure_lt_top⟩

def BoundedDensity (k : ℕ) (μ : Measure X) (m M : ℝ) : Prop :=
  ∀ S : Set X, MeasurableSet S →
    m * (μH[(k : ℝ)].real S / μH[(k : ℝ)].real (univ : Set X)) ≤ μ.real S ∧
    μ.real S ≤ M * (μH[(k : ℝ)].real S / μH[(k : ℝ)].real (univ : Set X))

noncomputable def normalizedIntrinsic (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (k : ℕ) : Measure X :=
  ((μH[(k : ℝ)] : Measure X) univ)⁻¹ • μH[(k : ℝ)]

theorem normalizedIntrinsic_probability {k : ℕ} (hpos : 0 < μH[(k : ℝ)] (univ : Set X))
    (hfin : μH[(k : ℝ)] (univ : Set X) < ∞) : IsProbabilityMeasure (normalizedIntrinsic X k) :=
  ⟨by simp [normalizedIntrinsic, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]⟩

theorem normalizedIntrinsic_real (k : ℕ) (S : Set X) :
    (normalizedIntrinsic X k).real S =
      μH[(k : ℝ)].real S / μH[(k : ℝ)].real (univ : Set X) := by
  simp only [normalizedIntrinsic, measureReal_def, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

omit [MetricSpace X] [BorelSpace X] in

theorem normalized_real_invariant (ν : Measure X) {b : ℝ≥0} (hb : 0 < b) (S : Set X) :
    (b • ν).real S / (b • ν).real univ = ν.real S / ν.real univ := by
  rw [measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    mul_div_mul_left _ _ (show (b : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hb).ne')]

theorem boundedDensity_of_ae {k : ℕ} {f : X → ℝ≥0∞} {m M : ℝ≥0}
    (hpos : 0 < μH[(k : ℝ)] (univ : Set X)) (hfin : μH[(k : ℝ)] (univ : Set X) < ∞)
    (hlo : ∀ᵐ x ∂normalizedIntrinsic X k, (m : ℝ≥0∞) ≤ f x)
    (hhi : ∀ᵐ x ∂normalizedIntrinsic X k, f x ≤ (M : ℝ≥0∞)) :
    BoundedDensity k ((normalizedIntrinsic X k).withDensity f) m M := by
  let ν := normalizedIntrinsic X k
  let : IsProbabilityMeasure ν := normalizedIntrinsic_probability hpos hfin
  have hl : (m : ℝ≥0∞) • ν ≤ ν.withDensity f := by
    simpa only [← withDensity_const] using (withDensity_mono hlo)
  have hu : ν.withDensity f ≤ (M : ℝ≥0∞) • ν := by
    simpa only [← withDensity_const] using (withDensity_mono hhi)
  intro S _
  rw [← normalizedIntrinsic_real k S]
  have huFin : ((M : ℝ≥0∞) • ν) S ≠ ∞ := by
    simp only [Measure.smul_apply, smul_eq_mul]
    finiteness
  have hμFin := ((hu S).trans_lt huFin.lt_top).ne
  have h₁ := ENNReal.toReal_mono hμFin (hl S)
  have h₂ := ENNReal.toReal_mono huFin (hu S)
  simpa only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal] using And.intro h₁ h₂

theorem closedBall_mass (c : PatchChart E X) (x : X) {r : ℝ} (hr : 0 < r)
    (hfit : closedBall x r ⊆ c.parametrization.target) :
    H (closedBall x r) < ∞ ∧
    (H).real (closedBall x r) ≤ (c.forwardConstant : ℝ)^δ *
      ((((c.inverseConstant : ℝ)+1)*r)^δ * unitMass E) := by
  let e := c.parametrization
  let s := e.symm '' closedBall x r
  let R := ((c.inverseConstant : ℝ)+1)*r
  have hR : 0 < R := by dsimp [R]; positivity
  have hs : s ⊆ ball (e.symm x) R := by
    rintro _ ⟨y, hy, rfl⟩
    apply lt_of_le_of_lt (c.backward.dist_le_mul y (hfit hy) x (hfit (mem_closedBall_self hr.le)))
    have hdist := mem_closedBall.mp hy
    dsimp [R]
    nlinarith [mul_le_mul_of_nonneg_left hdist c.inverseConstant.coe_nonneg]
  have hdom : s ⊆ e.source := image_subset_iff.mpr (fun _ h => e.map_target (hfit h))
  have hf : H s < ∞ := (measure_mono hs).trans_lt measure_ball_lt_top
  have him : e '' s = closedBall x r := by
    ext y
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      simpa only [e.right_inv (hfit hv)] using hv
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hfit hy)⟩
  have hu := (c.forward.mono hdom).hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) δ)
  rw [ENNReal.rpow_natCast] at hu
  change H (e '' s) ≤ _ at hu
  have hu' := image_real_le (k := δ) (c.forward.mono hdom) hf
  change (H).real (e '' s) ≤ _ at hu'
  rw [him] at hu hu'
  refine ⟨hu.trans_lt (by finiteness), hu'.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← coordinate_ball_mass (e.symm x) hR]
  exact measureReal_mono hs measure_ball_ne_top

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace X] [BorelSpace X] in

theorem uniform_chart_margins [Nonempty X] [CompactSpace X] {ι : Type*}
    (c : ι → PatchChart E X) (cover : ∀ x : X, ∃ i, x ∈ (c i).parametrization.target) :
    ∃ R > (0 : ℝ), ∃ L > (0 : ℝ), ∀ x : X, ∃ i,
      closedBall x R ⊆ (c i).parametrization.target ∧
      ball ((c i).parametrization.symm x) R ⊆ (c i).parametrization.source ∧
      ((c i).forwardConstant : ℝ) ≤ L ∧ ((c i).inverseConstant : ℝ)+1 ≤ L := by
  classical
  choose i hi using cover
  let e (x : X) := (c (i x)).parametrization
  have margin (x : X) : ∃ r > (0 : ℝ), ball x r ⊆ (e x).target ∧
      ball ((e x).symm x) r ⊆ (e x).source := by
    obtain ⟨a, ha, hat⟩ := Metric.isOpen_iff.mp (e x).open_target x (hi x)
    obtain ⟨b, hb, hbs⟩ := Metric.isOpen_iff.mp (e x).open_source _ ((e x).map_target (hi x))
    exact ⟨min a b, lt_min ha hb, (ball_subset_ball (min_le_left _ _)).trans hat,
      (ball_subset_ball (min_le_right _ _)).trans hbs⟩
  choose r hr ht hs using margin
  let U (x : X) := ball x (r x/2) ∩ (e x) '' ball ((e x).symm x) (r x/2)
  have hfit (x : X) : ball ((e x).symm x) (r x/2) ⊆ (e x).source :=
    (ball_subset_ball (by linarith [hr x] : r x/2 ≤ r x)).trans (hs x)
  have hopen x : IsOpen (U x) := isOpen_ball.inter
    ((e x).isOpen_image_of_subset_source isOpen_ball (hfit x))
  have hcov (x : X) : x ∈ U x :=
    ⟨mem_ball_self (half_pos (hr x)), ⟨(e x).symm x, mem_ball_self (half_pos (hr x)),
      (e x).right_inv (hi x)⟩⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x, hcov x⟩)
  have localCover (x : X) : ∃ w ∈ F, x ∈ U w := by
    simpa using hF (mem_univ x)
  obtain ⟨w, hw, _⟩ := localCover (Classical.arbitrary X)
  have hne : F.Nonempty := ⟨w, hw⟩
  let B (y : X) := ((c (i y)).forwardConstant : ℝ) + (c (i y)).inverseConstant + 1
  refine ⟨F.inf' hne (fun y => r y/2), (Finset.lt_inf'_iff _).mpr (fun y _ => half_pos (hr y)),
    F.sup' hne B, (show 0 < B w by dsimp [B]; positivity).trans_le (Finset.le_sup' B hw), ?_⟩
  intro x
  obtain ⟨y, hy, hx, u, hu, hux⟩ := localCover x
  have heq : (e y).symm x = u := hux ▸ (e y).left_inv (hfit y hu)
  have hR := Finset.inf'_le (fun w => r w/2) hy
  have hL := Finset.le_sup' B hy
  refine ⟨i y, (closedBall_subset_ball' ?_).trans (ht y),
    (ball_subset_ball' ?_).trans (hs y), ?_, ?_⟩
  · linarith [mem_ball.mp hx]
  · change _ + dist ((e y).symm x) _ ≤ _
    rw [heq]
    linarith [mem_ball.mp hu]
  · exact le_trans (by dsimp [B]; linarith [(c (i y)).inverseConstant.coe_nonneg]) hL
  · exact le_trans (by dsimp [B]; linarith [(c (i y)).forwardConstant.coe_nonneg]) hL

theorem prescribed_patch_lower (c : PatchChart E X) {μ : Measure X} {m M ε t L : ℝ}
    (hμ : BoundedDensity δ μ m M) (hm : 0 ≤ m) (hε : 0 < ε) (ht : 0 < t)
    (hL : 0 < L) (hi : (c.inverseConstant : ℝ) ≤ L)
    (hT : 0 < (H : Measure X).real univ) (z : E)
    (hfit : ball z (ε*t) ⊆ c.parametrization.source) :
    let P := c.parametrization '' ball z (ε*t)
    MeasurableSet P ∧
    (m * (ε^δ * unitMass E) / ((H : Measure X).real univ * L^δ))*t^δ ≤ μ.real P := by
  let P := c.parametrization '' ball z (ε*t)
  let T := (H : Measure X).real univ
  obtain ⟨hP, _, hlo, _⟩ := coordinate_patch_mass c z (mul_pos hε ht) hfit
  have hlo' : (ε*t)^δ * unitMass E ≤ (H).real P * L^δ := by
    rw [mul_comm ((H).real P)]
    exact hlo.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi δ)
      measureReal_nonneg)
  refine ⟨hP, ?_⟩
  calc
    (m*(ε^δ * unitMass E)/(T*L^δ))*t^δ = (m/T) * (((ε*t)^δ * unitMass E)/L^δ) := by
      rw [mul_pow]; ring
    _ ≤ (m/T) * (H).real P := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (pow_pos hL δ)).mpr hlo') (div_nonneg hm hT.le)
    _ = m * ((H).real P / T) := by ring
    _ ≤ μ.real P := (hμ P hP).1

theorem projected_patch_lower (e : OpenPartialHomeomorph E X) (g : X → E)
    (hg : LipschitzWith 1 g) {μ : Measure X} {m M ε t : ℝ}
    (hμ : BoundedDensity δ μ m M) (hm : 0 ≤ m) (hε : 0 < ε) (ht : 0 < t)
    (hpos : 0 < (H : Measure X) univ) (hfin : (H : Measure X) univ < ∞) (z : E)
    (hfit : ball z (ε*t) ⊆ e.source) (hinv : ∀ u ∈ ball z (ε*t), g (e u) = u) :
    let P := e '' ball z (ε*t)
    MeasurableSet P ∧ (m * ε^δ * unitMass E / (H : Measure X).real univ)*t^δ ≤ μ.real P := by
  let P := e '' ball z (ε*t)
  have hp : MeasurableSet P := (e.isOpen_image_of_subset_source isOpen_ball hfit).measurableSet
  have him : g '' P = ball z (ε*t) := by
    ext u
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      simpa only [hinv v hv] using hv
    · exact fun hu => ⟨e u, ⟨u, hu, rfl⟩, hinv u hu⟩
  have hl := image_real_le (k := δ) (s := P) hg.lipschitzOnWith
    ((measure_mono (subset_univ _)).trans_lt hfin)
  rw [him, coordinate_ball_mass z (mul_pos hε ht)] at hl
  simp only [NNReal.coe_one, one_pow, one_mul] at hl
  have hT : 0 < (H : Measure X).real univ := ENNReal.toReal_pos hpos.ne' hfin.ne
  refine ⟨hp, ?_⟩
  calc
    _ = m * (((ε*t)^δ * unitMass E) / (H : Measure X).real univ) := by rw [mul_pow]; ring
    _ ≤ m * ((H).real P / (H : Measure X).real univ) := by gcongr
    _ ≤ μ.real P := (hμ P hp).1

theorem uniform_patch_collector_mass [Nonempty X] [CompactSpace X] {ι : Type*}
    (c : ι → PatchChart E X) (cover : ∀ x : X, ∃ i, x ∈ (c i).parametrization.target)
    {m M ε K : ℝ} (hm : 0 < m) (hM : 0 < M) (hε : 0 < ε) (hK : 0 < K) :
    ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ x : X, ∃ i, ∀ μ : Measure X,
      BoundedDensity δ μ m M → ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (∀ z : E, dist z ((c i).parametrization.symm x) ≤ t →
        let P := (c i).parametrization '' ball z (ε*t)
        MeasurableSet P ∧ a*t^δ ≤ μ.real P) ∧
      μ.real (closedBall x (K*t)) ≤ A*t^δ := by
  obtain ⟨R, hR, L, hL, hcharts⟩ := uniform_chart_margins c cover
  obtain ⟨hpos, hfin⟩ := total_mass_pos_finite c cover
  let T := (H : Measure X).real univ
  have hT : 0 < T := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hU := unitMass_pos (E := E)
  let a := m * (ε^δ * unitMass E) / (T * L^δ)
  let A := (M/T) * (L^δ * ((L*K)^δ * unitMass E))
  refine ⟨a, by dsimp [a]; positivity, A, by dsimp [A]; positivity,
    R/(1+ε+K), by positivity, ?_⟩
  intro x
  obtain ⟨i, htarg, hsrc, hf, hi⟩ := hcharts x
  refine ⟨i, ?_⟩
  intro μ hμ t ht htt
  have hscale := (le_div_iff₀ (by positivity : 0 < 1+ε+K)).mp htt
  have hkt : K*t ≤ R := by nlinarith [mul_pos hε ht]
  constructor
  · intro z hz
    have hfit := (ball_subset_ball' (x := z) (by nlinarith [mul_pos hK ht] :
      ε*t + dist z ((c i).parametrization.symm x) ≤ R)).trans hsrc
    exact prescribed_patch_lower (c i) hμ hm.le hε ht hL (by linarith) hT z hfit
  · have hfit := (closedBall_subset_closedBall hkt).trans htarg
    obtain ⟨_, hu⟩ := closedBall_mass (c i) x (mul_pos hK ht) hfit
    have hu' : (H).real (closedBall x (K*t)) ≤ L^δ * ((L*(K*t))^δ * unitMass E) := by
      apply hu.trans
      gcongr
    calc
      μ.real (closedBall x (K*t)) ≤ M * ((H).real (closedBall x (K*t)) / T) :=
        (hμ _ measurableSet_closedBall).2
      _ = (M/T)*(H).real (closedBall x (K*t)) := by ring
      _ ≤ (M/T)*(L^δ * ((L*(K*t))^δ * unitMass E)) :=
        mul_le_mul_of_nonneg_left hu' (by positivity)
      _ = A*t^δ := by dsimp [A]; simp only [mul_pow]; ring

theorem collector_union_mass {j J k : ℕ} (hj : j ≤ J) {μ : Measure X} [IsFiniteMeasure μ]
    (x : Fin j → X) {r A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    (h : ∀ i, μ.real (closedBall (x i) r) ≤ A*t^k) :
    MeasurableSet (⋃ i, closedBall (x i) r) ∧
    μ.real (⋃ i, closedBall (x i) r) ≤ (J*A)*t^k := by
  refine ⟨MeasurableSet.iUnion (fun _ => measurableSet_closedBall), ?_⟩
  calc
    _ ≤ ∑ i, μ.real (closedBall (x i) r) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin j, A*t^k := Finset.sum_le_sum (fun i _ => h i)
    _ = (j : ℝ)*(A*t^k) := by simp
    _ ≤ (J : ℝ)*(A*t^k) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    _ = _ := by ring

theorem subtype_patch_mass (V : Set X) (k : ℕ) (S : Set V) :
    μH[(k : ℝ)] (Subtype.val '' S) = μH[(k : ℝ)] S :=
  isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg k)) S

end Crossings.ChartMass
