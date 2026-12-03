-- Used in crossing counts along ellipsoid axes.
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Crossings

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def interfaceDisk (z : E →ₗ[ℝ] ℝ) (r : ℝ) : Set E := {w | z w = 0 ∧ ‖w‖ ≤ r}

theorem closedBall_subset_convexHull_of_perturbation {S T : Set E} {r ε : ℝ}
    (hr : 0 < r) (hT : T.Finite) (hball : Metric.closedBall 0 r ⊆ convexHull ℝ S)
    (hpert : ∀ v ∈ S, ∃ w ∈ T, ‖v - w‖ ≤ ε) :
    Metric.closedBall 0 (r - ε) ⊆ convexHull ℝ T := by
  intro x hx
  by_contra hout
  obtain ⟨f, c, hsep, hcx⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ T) (hT.isClosed_convexHull ℝ) hout
  have hgen : S ⊆ {v | f v ≤ c + ‖f‖ * ε} := by
    intro v hv
    obtain ⟨w, hw, hdist⟩ := hpert v hv
    have hdiff := (f.le_opNorm (v - w)).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg f))
    rw [map_sub, Real.norm_eq_abs] at hdiff
    exact (by linarith [le_abs_self (f v - f w), hsep w (subset_convexHull _ _ hw)] :
      f v ≤ c + ‖f‖ * ε)
  have hhalf : ∀ v ∈ Metric.closedBall (0 : E) r, f v ≤ c + ‖f‖ * ε :=
    fun v hv => convexHull_min hgen (convex_halfSpace_le f.toLinearMap.isLinear _) (hball hv)
  have hunit : ∀ v ∈ Metric.closedBall (0 : E) 1, r * f v ≤ c + ‖f‖ * ε := by
    intro v hv
    have hv' : ‖v‖ ≤ 1 := by simpa using hv
    have hscaled : r • v ∈ Metric.closedBall (0 : E) r := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using
        (mul_le_of_le_one_right hr.le hv')
    simpa only [map_smul, smul_eq_mul] using hhalf _ hscaled
  have hnorm : ‖f‖ ≤ (c + ‖f‖ * ε) / r := by
    apply f.sSup_unitClosedBall_eq_norm.ge.trans
    apply csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
    rintro _ ⟨v, hv, rfl⟩
    change ‖f v‖ ≤ _
    rw [Real.norm_eq_abs, abs_le]
    have hv' : -v ∈ Metric.closedBall (0 : E) 1 := by simpa using hv
    have hminus := hunit (-v) hv'
    rw [map_neg] at hminus
    exact ⟨by rw [neg_le, le_div_iff₀ hr]; linarith, (le_div_iff₀ hr).2 (by linarith [hunit v hv])⟩
  have hx' : ‖x‖ ≤ r - ε := by simpa using hx
  have hlast := (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg f))
  rw [Real.norm_eq_abs] at hlast
  linarith [le_abs_self (f x), (le_div_iff₀ hr).1 hnorm]

theorem exists_cut_at_interface (z : E →ₗ[ℝ] ℝ) {base tip : E}
    (hb : 0 ≤ z base) (ht : z tip ≤ -1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ x : E, x = (1 - s) • base + s • tip ∧
      z x = 0 ∧ s ≤ z base ∧ ‖x - base‖ ≤ z base * ‖tip - base‖ ∧
      ∀ (B T ε G : ℝ), 0 ≤ ε → 0 ≤ G → B ≤ ε → T ≤ G →
        (1 - s) * B + s * T ≤ ε + z base * G := by
  let s := z base / (z base - z tip)
  have hd : 0 < z base - z tip := by linarith
  have hs : 0 ≤ s := div_nonneg hb hd.le
  have hs1 : s ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have hcut : s * (z base - z tip) = z base := div_mul_cancel₀ _ hd.ne'
  have hsbase : s ≤ z base := by
    calc
      s ≤ s * (z base - z tip) := le_mul_of_one_le_right hs (by linarith)
      _ = z base := hcut
  refine ⟨s, ⟨hs, hs1⟩, _, rfl, ?_, hsbase, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    linarith
  · have hdiff : (1 - s) • base + s • tip - base = s • (tip - base) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right hsbase (norm_nonneg _)
  · intro B T ε G hε hG hB hT
    calc
      (1 - s) * B + s * T ≤ (1 - s) * ε + s * G :=
        add_le_add (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hs1))
          (mul_le_mul_of_nonneg_left hT hs)
      _ ≤ ε + z base * G := add_le_add
        (mul_le_of_le_one_left hε (by linarith)) (mul_le_mul_of_nonneg_right hsbase hG)

theorem mem_interfaceCone_of_near_ray (z : E →ₗ[ℝ] ℝ)
    {tip x : E} {A M μ e r : ℝ} (hA : 0 ≤ A)
    (hz : ∀ w, |z w| ≤ A * ‖w‖) (htip : 1 ≤ z tip) (hM : ‖tip‖ ≤ M)
    (hside : 0 ≤ z x) (hnear : ‖x - μ • tip‖ ≤ e)
    (hheight : μ + A * e ≤ 1 / 2) (hr : 2 * (1 + A * M) * e ≤ r) :
    x ∈ convexHull ℝ (insert tip (interfaceDisk z r)) := by
  let s := z x / z tip
  have htip' : 0 < z tip := by linarith
  have hs : 0 ≤ s := div_nonneg hside htip'.le
  have hs_eq : s * z tip = z x := div_mul_cancel₀ _ htip'.ne'
  have hdiff : |s - μ| ≤ A * e := by
    have hz' := (hz (x - μ • tip)).trans (mul_le_mul_of_nonneg_left hnear hA)
    rw [map_sub, map_smul, smul_eq_mul, ← hs_eq, ← sub_mul, abs_mul,
      abs_of_pos htip'] at hz'
    exact (le_mul_of_one_le_right (abs_nonneg _) htip).trans hz'
  have hsbound : s ≤ 1 / 2 := by linarith [le_abs_self (s - μ)]
  have hslt : 0 < 1 - s := by linarith
  have hres : ‖x - s • tip‖ ≤ (1 + A * M) * e := by
    calc
      ‖x - s • tip‖ = ‖(x - μ • tip) + (μ - s) • tip‖ := by
        rw [sub_smul]; abel_nf
      _ ≤ ‖x - μ • tip‖ + ‖(μ - s) • tip‖ := norm_add_le _ _
      _ = ‖x - μ • tip‖ + |s - μ| * ‖tip‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm μ s]
      _ ≤ e + (A * e) * M := add_le_add hnear
        (mul_le_mul hdiff hM (norm_nonneg _) (hdiff.trans' (abs_nonneg _)))
      _ = _ := by ring
  let w := (1 - s)⁻¹ • (x - s • tip)
  have hw : w ∈ interfaceDisk z r := by
    constructor
    · simp [w, map_sub, map_smul, hs_eq]
    · have hInv : (1 - s)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hslt).2 (by linarith)
      calc
        ‖w‖ = (1 - s)⁻¹ * ‖x - s • tip‖ := by
          rw [show w = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hslt)]
        _ ≤ 2 * ‖x - s • tip‖ := mul_le_mul_of_nonneg_right hInv (norm_nonneg _)
        _ ≤ 2 * ((1 + A * M) * e) := by gcongr
        _ ≤ r := by linarith [hr]
  have hrecon : (1 - s) • w + s • tip = x := by
    simp [w, smul_smul, hslt.ne']
  rw [← hrecon]
  exact convex_convexHull ℝ _ (subset_convexHull _ _ (mem_insert_of_mem _ hw))
    (subset_convexHull _ _ (mem_insert _ _)) hslt.le hs (by ring)

@[simp]
theorem interfaceDisk_neg (z : E →ₗ[ℝ] ℝ) (r : ℝ) :
    interfaceDisk (-z) r = interfaceDisk z r := by
  ext w
  simp [interfaceDisk]

theorem mem_interfaceCones_of_near_ray (z : E →ₗ[ℝ] ℝ)
    {pos neg x : E} {A M μ e r : ℝ} (hA : 0 ≤ A)
    (hz : ∀ w, |z w| ≤ A * ‖w‖) (hpos : 1 ≤ z pos) (hneg : z neg ≤ -1)
    (hpM : ‖pos‖ ≤ M) (hnM : ‖neg‖ ≤ M) (hμ : 0 ≤ μ)
    (hnear : ‖x - μ • pos‖ ≤ e)
    (hheight : μ + A * ((1 + A * M) * e) ≤ 1 / 2)
    (hr : 2 * (1 + A * M) * ((1 + A * M) * e) ≤ r) :
    x ∈ convexHull ℝ (insert pos (interfaceDisk z r)) ∪
      convexHull ℝ (insert neg (interfaceDisk z r)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hpM
  have he : 0 ≤ e := (norm_nonneg _).trans hnear
  have he' : e ≤ (1 + A * M) * e :=
    le_mul_of_one_le_left he (by nlinarith [mul_nonneg hA hM])
  by_cases hside : 0 ≤ z x
  · exact Or.inl (mem_interfaceCone_of_near_ray z hA hz hpos hpM hside (hnear.trans he')
      hheight hr)
  · have hμe : μ ≤ A * e := by
      have hh := (hz (x - μ • pos)).trans (mul_le_mul_of_nonneg_left hnear hA)
      rw [map_sub, map_smul, smul_eq_mul] at hh
      linarith [(abs_le.mp hh).1, le_mul_of_one_le_right hμ hpos]
    have hx : ‖x - (0 : ℝ) • neg‖ ≤ (1 + A * M) * e := by
      simp only [zero_smul, sub_zero]
      calc
        ‖x‖ = ‖(x - μ • pos) + μ • pos‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - μ • pos‖ + ‖μ • pos‖ := norm_add_le _ _
        _ = ‖x - μ • pos‖ + μ * ‖pos‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
        _ ≤ e + (A * e) * M := add_le_add hnear
          (mul_le_mul hμe hpM (norm_nonneg _) (mul_nonneg hA he))
        _ = _ := by ring
    apply Or.inr
    rw [← interfaceDisk_neg z r]
    exact mem_interfaceCone_of_near_ray (-z) hA (by simpa using hz)
      (by change 1 ≤ -z neg; linarith) hnM (by change 0 ≤ -z x; linarith) hx
      (by linarith) hr

theorem exists_uniform_closedBall_subset_interfaceCones
    {A M C R : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hC : 0 ≤ C) (hR : 0 < R) :
    ∃ b > (0 : ℝ), ∃ μ₀ > (0 : ℝ), ∀ (z : E →ₗ[ℝ] ℝ),
      (∀ w, |z w| ≤ A * ‖w‖) → ∀ {pos neg p : E} {μ t : ℝ},
      1 ≤ z pos → z neg ≤ -1 → ‖pos‖ ≤ M → ‖neg‖ ≤ M →
      ‖p - pos‖ ≤ C * t → 0 ≤ μ → μ ≤ μ₀ → 0 ≤ t → t ≤ 1 →
      Metric.closedBall (μ • p) (b * t) ⊆
        convexHull ℝ (insert pos (interfaceDisk z (R * t))) ∪
        convexHull ℝ (insert neg (interfaceDisk z (R * t))) := by
  let K := 1 + A * M
  have hK : 0 < K := by dsimp [K]; positivity
  let η := min (1 / (4 * (1 + A) * K)) (R / (2 * K * K))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hc : 0 < 1 + C := by positivity
  refine ⟨η / 2, by positivity, min (1 / 4) (η / (2 * (1 + C))),
    lt_min (by norm_num) (by positivity), ?_⟩
  intro z hz pos neg p μ t hp hn hpM hnM hsample hμ hμsmall ht ht1 x hx
  have hμ' := hμsmall.trans (min_le_left _ _)
  have hμC : μ * C ≤ η / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (1 + C) by positivity)).mp
      (hμsmall.trans (min_le_right _ _))
    linarith
  have hnear : ‖x - μ • pos‖ ≤ η * t := by
    have hx' : ‖x - μ • p‖ ≤ (η / 2) * t := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    calc
      ‖x - μ • pos‖ = ‖(x - μ • p) + μ • (p - pos)‖ := by rw [smul_sub]; abel_nf
      _ ≤ ‖x - μ • p‖ + ‖μ • (p - pos)‖ := norm_add_le _ _
      _ = ‖x - μ • p‖ + μ * ‖p - pos‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
      _ ≤ η / 2 * t + μ * (C * t) := add_le_add hx' (mul_le_mul_of_nonneg_left hsample hμ)
      _ ≤ η * t := by linarith [mul_le_mul_of_nonneg_right hμC ht]
  have hη₁ := (le_div_iff₀ (show 0 < 4 * (1 + A) * K by positivity)).mp
    (min_le_left (1 / (4 * (1 + A) * K)) (R / (2 * K * K)))
  have hη₂ := (le_div_iff₀ (show 0 < 2 * K * K by positivity)).mp
    (min_le_right (1 / (4 * (1 + A) * K)) (R / (2 * K * K)))
  change η * _ ≤ _ at hη₁ hη₂
  have hscaled : A * K * η ≤ 1 / 4 := by nlinarith [mul_nonneg hη.le hK.le]
  apply mem_interfaceCones_of_near_ray z hA hz hp hn hpM hnM hμ hnear
  · change μ + A * (K * (η * t)) ≤ 1 / 2
    have hmono := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ A * K * η by positivity)
    linarith
  · change 2 * K * (K * (η * t)) ≤ R * t
    linarith [mul_le_mul_of_nonneg_right hη₂ ht]

theorem exists_closedBall_subset_interfaceCones (z : E →ₗ[ℝ] ℝ)
    {A M C R : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hC : 0 ≤ C) (hR : 0 < R)
    (hz : ∀ w, |z w| ≤ A * ‖w‖) :
    ∃ b > (0 : ℝ), ∃ μ₀ > (0 : ℝ), ∀ {pos neg p : E} {μ t : ℝ},
      1 ≤ z pos → z neg ≤ -1 → ‖pos‖ ≤ M → ‖neg‖ ≤ M →
      ‖p - pos‖ ≤ C * t → 0 ≤ μ → μ ≤ μ₀ → 0 ≤ t → t ≤ 1 →
      Metric.closedBall (μ • p) (b * t) ⊆
        convexHull ℝ (insert pos (interfaceDisk z (R * t))) ∪
        convexHull ℝ (insert neg (interfaceDisk z (R * t))) := by
  obtain ⟨b,hb,μ₀,hμ₀,hcover⟩ := exists_uniform_closedBall_subset_interfaceCones
    (E := E) hA hM hC hR
  exact ⟨b,hb,μ₀,hμ₀,fun hp hn hpM hnM hsample hμ hμsmall ht ht₁ =>
    hcover z hz hp hn hpM hnM hsample hμ hμsmall ht ht₁⟩

private theorem affine_bound_on_convexHull {S T : Set E} {F : E → ℝ}
    (ℓ : E →ᵃ[ℝ] ℝ) {ε : ℝ} (hF : ConvexOn ℝ T F)
    (hgen : ∀ x ∈ S, x ∈ T ∧ F x ≤ ℓ x + ε) {x : E} (hx : x ∈ convexHull ℝ S) :
    x ∈ T ∧ F x ≤ ℓ x + ε := by
  have hℓ : ConcaveOn ℝ T (ℓ : E → ℝ) :=
    ⟨hF.1, fun _ _ _ _ _ _ _ _ hab => (Convex.combo_affine_apply hab).ge⟩
  have hsub : S ⊆ {w ∈ T | (F - (ℓ : E → ℝ)) w ≤ ε} := by
    intro w hw
    obtain ⟨hwT, hwF⟩ := hgen w hw
    exact ⟨hwT, sub_le_iff_le_add'.2 hwF⟩
  obtain ⟨hxT, hxF⟩ := convexHull_min hsub ((hF.sub hℓ).convex_le ε) hx
  exact ⟨hxT, sub_le_iff_le_add'.1 hxF⟩

theorem crease_sandwich_on_interfaceCones {D T : Set E} {pos neg : E}
    (ℓpos ℓneg : E →ᵃ[ℝ] ℝ) {F : E → ℝ} {ε : ℝ} (hF : ConvexOn ℝ T F)
    (hlower : ∀ w ∈ T, max (ℓpos w) (ℓneg w) ≤ F w)
    (hbase : ∀ w ∈ D, w ∈ T ∧ ℓpos w = ℓneg w ∧ F w ≤ ℓpos w + ε)
    (hpos : pos ∈ T ∧ F pos ≤ ℓpos pos + ε) (hneg : neg ∈ T ∧ F neg ≤ ℓneg neg + ε)
    {x : E} (hx : x ∈ convexHull ℝ (insert pos D) ∪ convexHull ℝ (insert neg D)) :
    max (ℓpos x) (ℓneg x) ≤ F x ∧ F x ≤ max (ℓpos x) (ℓneg x) + ε := by
  rcases hx with hx | hx
  · have hgen : ∀ w ∈ insert pos D, w ∈ T ∧ F w ≤ ℓpos w + ε := by
      rintro w (rfl | hw)
      · exact hpos
      · obtain ⟨hT, _, hupper⟩ := hbase w hw
        exact ⟨hT, hupper⟩
    obtain ⟨hT, hupper⟩ := affine_bound_on_convexHull ℓpos hF hgen hx
    exact ⟨hlower _ hT, hupper.trans (add_le_add (le_max_left _ _) le_rfl)⟩
  · have hgen : ∀ w ∈ insert neg D, w ∈ T ∧ F w ≤ ℓneg w + ε := by
      rintro w (rfl | hw)
      · exact hneg
      · obtain ⟨hT, hagree, hupper⟩ := hbase w hw
        exact ⟨hT, hagree ▸ hupper⟩
    obtain ⟨hT, hupper⟩ := affine_bound_on_convexHull ℓneg hF hgen hx
    exact ⟨hlower _ hT, hupper.trans (add_le_add (le_max_right _ _) le_rfl)⟩

theorem closedBall_subset_convexHull_signed_witnesses {ι : Type*} [Fintype ι]
    (p : ι → E) (w : ι → ℝ) (D : ι → Set E)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1) (hbary : ∑ i, w i • p i = 0)
    (hne : ∀ i, (D i).Nonempty) (hsym : ∀ i e, e ∈ D i → -e ∈ D i)
    {R t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {S : Set E}
    (hsites : ∀ i e, e ∈ D i → p i + t • e ∈ S)
    (hball : Metric.closedBall 0 R ⊆ convexHull ℝ
      (range p ∪ ⋃ i, (fun e => w i • e) '' D i)) :
    Metric.closedBall 0 (R * t) ⊆ convexHull ℝ S := by
  classical
  let K := convexHull ℝ S
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hsite (i) (e) (he : e ∈ D i) : p i + t • e ∈ K := subset_convexHull _ _ (hsites i e he)
  have hp (i : ι) : p i ∈ K := by
    obtain ⟨e, he⟩ := hne i
    have hav := hK (hsite i e he) (hsite i (-e) (hsym i e he))
      (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    have heq : (1/2 : ℝ) • (p i + t • e) + (1/2 : ℝ) • (p i + t • (-e)) =
        ((1/2 : ℝ) + 1/2) • p i := by rw [smul_neg, smul_add, smul_add, smul_neg, add_smul]; abel
    simpa only [heq, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul] using hav
  have hzero : (0 : E) ∈ K := hbary ▸ hK.sum_mem (fun i _ => hw i) hwsum (fun i _ => hp i)
  have hframe : ∀ u ∈ convexHull ℝ (range p ∪ ⋃ i, (fun e => w i • e) '' D i), t • u ∈ K := by
    apply convexHull_min
    · rintro u (⟨i, rfl⟩ | hu)
      · change t • p i ∈ K
        simpa only [smul_zero, zero_add] using
          hK hzero (hp i) (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t)
      · obtain ⟨i, e, he, rfl⟩ := mem_iUnion.mp hu
        let q (j : ι) := p j + if j = i then t • e else 0
        have hq (j : ι) : q j ∈ K := by
          by_cases hj : j = i
          · subst j; simpa [q] using hsite i e he
          · simpa [q, hj] using hp j
        have hav := hK.sum_mem (fun j _ => hw j) hwsum (fun j _ => hq j)
        change t • (w i • e) ∈ K
        rw [smul_comm t (w i)]
        simpa [q, smul_add, Finset.sum_add_distrib, smul_ite, hbary] using hav
    · intro u hu v hv a b ha hb hab
      change t • (a • u + b • v) ∈ K
      rw [smul_add, smul_comm t a, smul_comm t b]
      exact hK hu hv ha hb hab
  intro x hx
  have hx' : ‖x‖ ≤ R * t := by simpa using hx
  have hin : t⁻¹ • x ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
    exact (div_le_iff₀ ht).2 hx'
  simpa [smul_smul, ht.ne'] using hframe _ (hball hin)

theorem exists_closedBall_in_signed_frame_of_span [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (p : ι → E) (w : ι → ℝ) (D : ι → Set E)
    (hw : ∀ i, 0 < w i) (hwsum : ∑ i, w i = 1) (hbary : ∑ i, w i • p i = 0)
    (hsym : ∀ i e, e ∈ D i → -e ∈ D i)
    (hspan : Submodule.span ℝ (range p ∪ ⋃ i, D i) = ⊤) :
    ∃ R > (0 : ℝ), Metric.closedBall 0 R ⊆ convexHull ℝ
      (range p ∪ ⋃ i, (fun e => w i • e) '' D i) := by
  classical
  let S := range p ∪ ⋃ i, (fun e => w i • e) '' D i
  let K := convexHull ℝ S
  have hK : Convex ℝ K := convex_convexHull ℝ S
  have hp (i) : p i ∈ S := Or.inl ⟨i, rfl⟩
  have hd (i) (e) (he : e ∈ D i) : w i • e ∈ S := Or.inr (mem_iUnion.mpr ⟨i, e, he, rfl⟩)
  have hzero : (0 : E) ∈ K := hbary ▸ hK.sum_mem (fun i _ => (hw i).le) hwsum
    (fun i _ => subset_convexHull _ _ (hp i))
  have span_le (L : Submodule ℝ E) (hL : S ⊆ L) : ⊤ ≤ L := by
    rw [← hspan]
    apply Submodule.span_le.2
    rintro x (⟨i, rfl⟩ | hx)
    · exact hL (hp i)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      simpa [smul_smul, (hw i).ne'] using L.smul_mem (w i)⁻¹ (hL (hd i x hi))
  let F := affineSpan ℝ K
  have hzF : (0 : E) ∈ F := mem_affineSpan _ hzero
  have htop : F = ⊤ := by
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, hzF⟩).1
    apply top_unique (span_le _ ?_)
    intro x hx
    have hxF : x ∈ F := mem_affineSpan _ (subset_convexHull _ _ hx)
    simpa using F.vsub_mem_direction hxF hzF
  have hfull := hK.interior_nonempty_iff_affineSpan_eq_top.2 htop
  have hin : (0 : E) ∈ interior K := by
    by_contra hout
    obtain ⟨f, hf, hsep⟩ := geometric_hahn_banach_of_nonempty_interior_point hK hout hfull
    have hnon (x) (hx : x ∈ S) : f x ≤ 0 := by
      simpa using hsep x (subset_convexHull _ _ hx)
    have hsumf : ∑ i, w i * f (p i) = 0 := by simpa using congrArg f hbary
    have hpzero (i) : f (p i) = 0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonpos
        (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j).le (hnon _ (hp j)))).1
        hsumf i (Finset.mem_univ _)
      exact (mul_eq_zero.mp hh).resolve_left (hw i).ne'
    have hzall := span_le f.toLinearMap.ker (by
      rintro x (⟨i, rfl⟩ | hx)
      · exact hpzero i
      · obtain ⟨i, e, he, rfl⟩ := mem_iUnion.mp hx
        have hpos := hnon _ (hd i e he)
        have hneg := hnon _ (hd i (-e) (hsym i e he))
        change f (w i • e) = 0
        rw [smul_neg, map_neg] at hneg
        linarith)
    apply hf
    ext x
    exact hzall (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ E))
  exact Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hin)

end Crossings
