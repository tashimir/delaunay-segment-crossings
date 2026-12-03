-- Quadratic growth at a compact family of ordinary chart minima.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

open Set Filter
open scoped Topology

noncomputable section

namespace Crossings.OrdinaryPower

private theorem monotone_of_slope {f d : ℝ → ℝ} {t : ℝ}
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt f (d s) s)
    (hn : ∀ s ∈ Icc 0 t, 0 ≤ d s) : MonotoneOn f (Icc 0 t) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => hn s (interior_subset hs))

private theorem lower_quadratic {f d h : ℝ → ℝ} {m t : ℝ} (ht : 0 ≤ t)
    (df : ∀ s ∈ Icc 0 t, HasDerivAt f (d s) s)
    (dd : ∀ s ∈ Icc 0 t, HasDerivAt d (h s) s)
    (hzero : d 0 = 0) (hm : ∀ s ∈ Icc 0 t, m ≤ h s) :
    f 0 + m / 2 * t^2 ≤ f t := by
  have hz : 0 ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have hy : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have hmono : MonotoneOn (fun s => d s - m * s) (Icc 0 t) :=
    monotone_of_slope (fun s hs => (dd s hs).sub ((hasDerivAt_id s).const_mul m))
      (fun s hs => by simpa using sub_nonneg.mpr (hm s hs))
  have hfirst (s : ℝ) (hs : s ∈ Icc 0 t) : m * s ≤ d s := by
    have := hmono hz hs hs.1
    simpa [hzero] using this
  have hmono' : MonotoneOn (fun s => f s - m / 2 * s^2) (Icc 0 t) := by
    apply monotone_of_slope
    · exact fun s hs => (df s hs).sub (((hasDerivAt_id s).pow 2).const_mul (m / 2))
    · intro s hs
      dsimp
      nlinarith [hfirst s hs]
  have he := hmono' hz hy ht
  dsimp at he
  linarith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def curvature (f : X → ℝ) (x v : X) : ℝ := fderiv ℝ (fderiv ℝ f) x v v

private theorem ray_quadratic {f : X → ℝ} {z v : X} {m M t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, ContDiffAt ℝ 2 f (z + s • v))
    (hcrit : fderiv ℝ f z v = 0)
    (hH : ∀ s ∈ Icc 0 t, m ≤ curvature f (z+s • v) v ∧ curvature f (z+s • v) v ≤ M) :
    f z + m / 2 * t^2 ≤ f (z + t • v) ∧
      f (z + t • v) ≤ f z + M / 2 * t^2 := by
  let F (s : ℝ) := f (z + s • v)
  let D (s : ℝ) := fderiv ℝ f (z + s • v) v
  let H (s : ℝ) := curvature f (z + s • v) v
  have hline (s : ℝ) : HasDerivAt (fun r : ℝ => z + r • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have dF (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F (D s) s :=
    ((hf s hs).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have dD (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt D (H s) s := by
    have hd := ((hf s hs).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have along : HasDerivAt (fun r : ℝ => fderiv ℝ f (z + r • v))
        (fderiv ℝ (fderiv ℝ f) (z + s • v) v) s :=
      hd.hasFDerivAt.comp_hasDerivAt s (hline s)
    change HasDerivAt (fun r : ℝ => fderiv ℝ f (z + r • v) v)
      (fderiv ℝ (fderiv ℝ f) (z + s • v) v v) s
    simpa only [map_zero, add_zero] using along.clm_apply (hasDerivAt_const s v)
  have h0 : D 0 = 0 := by simpa [D] using hcrit
  have lower := lower_quadratic ht dF dD h0 (fun s hs => (hH s hs).1)
  have upper := lower_quadratic (m := -M) ht
    (fun s hs => (dF s hs).neg) (fun s hs => (dD s hs).neg)
    (by simpa using h0) (fun s hs => neg_le_neg (hH s hs).2)
  simp [F] at lower upper
  exact ⟨lower, by linarith⟩

theorem compact_critical_rays {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (f : X → ℝ) (z v : S → X) (hz : Continuous z) (hv : Continuous v)
    (hf : ∀ q, ContDiffAt ℝ 2 f (z q))
    (hd : ∀ q, fderiv ℝ f (z q) (v q) = 0)
    (ho : ∀ q, 0 < curvature f (z q) (v q)) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ q (t : ℝ), 0 ≤ t → t < r →
      f (z q) + c * t^2 ≤ f (z q + t • v q) ∧
        f (z q + t • v q) ≤ f (z q) + C * t^2 := by
  classical
  cases isEmpty_or_nonempty S with
  | inl h => exact ⟨1, one_pos, 1, one_pos, 1, one_pos, fun q => isEmptyElim q⟩
  | inr h =>
    let a (w : S × ℝ) := z w.1 + w.2 • v w.1
    let H (w : S × ℝ) := curvature f (a w) (v w.1)
    have ha : Continuous a := (hz.comp continuous_fst).add
      (continuous_snd.smul (hv.comp continuous_fst))
    have contH (q : S) : ContinuousAt H (q, 0) := by
      have hfa : ContDiffAt ℝ 2 f (a (q, 0)) := by simpa [a] using hf q
      have hh := ((hfa.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
        (by norm_num)).continuousAt.comp ha.continuousAt
      exact (hh.clm_apply (hv.comp continuous_fst).continuousAt).clm_apply
        (hv.comp continuous_fst).continuousAt
    let h (q : S) := H (q, 0)
    have ch : Continuous h := by
      apply continuous_iff_continuousAt.mpr
      intro q
      have emb : ContinuousAt (fun s : S => (s, (0 : ℝ))) q :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact ContinuousAt.comp (f := fun s : S => (s, (0 : ℝ))) (x := q) (contH q) emb
    obtain ⟨q₁, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty ch.continuousOn
    obtain ⟨q₂, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty ch.continuousOn
    have hpos (q : S) : 0 < h q := by simpa [h, H, a] using ho q
    let m := h q₁ / 2
    let M := h q₂ + 1
    let good : Set (S × ℝ) := {w | ContDiffAt ℝ 2 f (a w) ∧ H w ∈ Ioo m M}
    have hg : good ∈ 𝓝ˢ ((univ : Set S) ×ˢ ({0} : Set ℝ)) := by
      apply mem_nhdsSet_iff_forall.mpr
      rintro ⟨q, t⟩ ⟨_, ht⟩
      obtain rfl : t = 0 := ht
      have reg : ContDiffAt ℝ 2 f (a (q, 0)) := by simpa [a] using hf q
      have below : m < h q := lt_of_lt_of_le (by dsimp [m]; linarith [hpos q₁])
        (hmin (mem_univ q))
      have above : h q < M := lt_of_le_of_lt (hmax (mem_univ q))
        (by dsimp [M]; linarith)
      exact (ha.continuousAt.tendsto.eventually (reg.eventually (by norm_num))).and
        ((contH q).preimage_mem_nhds (Ioo_mem_nhds below above))
    rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at hg
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp hg
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hm : 0 < m := half_pos (hpos q₁)
    have hM : 0 < M := by dsimp [M]; linarith [hpos q₂]
    refine ⟨r, hr, m/2, half_pos hm, M/2, half_pos hM, ?_⟩
    intro q t ht htr
    have good_ray (s : ℝ) (hs : s ∈ Icc 0 t) : (q, s) ∈ good := by
      apply hUV
      refine ⟨mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hU q (mem_univ q)), hball ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg hs.1] using hs.2.trans_lt htr
    exact ray_quadratic ht (fun s hs => (good_ray s hs).1) (hd q)
      (fun s hs => ⟨(good_ray s hs).2.1.le, (good_ray s hs).2.2.le⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

theorem compact_chart_critical (f : A × E → ℝ) (b : P → A) (z : P → E)
    (hb : Continuous b) (hz : Continuous z) (hf : ∀ q, ContDiffAt ℝ 2 f (b q, z q))
    (hd : ∀ q (u : E), fderiv ℝ f (b q, z q) (0,u) = 0)
    (ho : ∀ q (u : E), ‖u‖ = 1 → 0 < curvature f (b q, z q) (0,u)) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ q (x : E), ‖x-z q‖ < r →
      f (b q, z q) + c * ‖x-z q‖^2 ≤ f (b q, x) ∧
        f (b q, x) ≤ f (b q, z q) + C * ‖x-z q‖^2 := by
  let S := P × Metric.sphere (0 : E) 1
  let a (w : S) : A × E := (b w.1, z w.1)
  let v (w : S) : A × E := (0, w.2)
  have ha : Continuous a := (hb.prodMk hz).comp continuous_fst
  have hv : Continuous v := continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)
  obtain ⟨r, hr, c, hc, C, hC, h⟩ := compact_critical_rays f a v ha hv
    (fun w => hf w.1) (fun w => hd w.1 w.2)
    (fun w => ho w.1 w.2 (mem_sphere_zero_iff_norm.mp w.2.2))
  refine ⟨r, hr, c, hc, C, hC, ?_⟩
  intro q x hx
  by_cases he : x = z q
  · simp [he]
  have hd : x - z q ≠ 0 := sub_ne_zero.mpr he
  let u : Metric.sphere (0 : E) 1 :=
    ⟨‖x-z q‖⁻¹ • (x-z q), mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hd)⟩
  have hstep : z q + ‖x-z q‖ • (u : E) = x := by
    simp [u, smul_smul, norm_ne_zero_iff.mpr hd]
  have hpoint : a (q,u) + ‖x-z q‖ • v (q,u) = (b q,x) := by
    ext <;> simp [a, v, hstep]
  simpa only [hpoint, a] using h (q,u) ‖x-z q‖ (norm_nonneg _) hx

theorem compact_chart_minima (f : A × E → ℝ) (b : P → A) (z : P → E)
    (hb : Continuous b) (hz : Continuous z) (hf : ∀ q, ContDiffAt ℝ 2 f (b q, z q))
    (hmin : ∀ q, IsLocalMin (fun x => f (b q, x)) (z q))
    (ho : ∀ q (u : E), ‖u‖ = 1 → 0 < curvature f (b q, z q) (0,u)) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ q (x : E), ‖x-z q‖ < r →
      f (b q, z q) + c * ‖x-z q‖^2 ≤ f (b q, x) ∧
        f (b q, x) ≤ f (b q, z q) + C * ‖x-z q‖^2 := by
  apply compact_chart_critical f b z hb hz hf _ ho
  intro q u
  have chain := ((hf q).differentiableAt (by norm_num)).hasFDerivAt.comp (z q)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (b q) (z q))
  exact DFunLike.congr_fun ((hmin q).hasFDerivAt_eq_zero chain) u

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def chartPower (φ : E → F) (w : (F × ℝ) × E) :=
  ‖φ w.2 - w.1.1‖^2 - w.1.2^2

omit [ProperSpace E] in
theorem chartPower_contDiffAt {φ : E → F} (b : F × ℝ) (x : E) (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 2 (chartPower φ) (b,x) := by
  have hcoord : ContDiffAt ℝ 2 (fun w : (F × ℝ) × E => φ w.2) (b,x) :=
    ContDiffAt.comp (f := Prod.snd) (b,x) hφ contDiffAt_snd
  exact ((hcoord.sub (contDiffAt_fst.comp _ contDiffAt_fst)).norm_sq ℝ).sub
    ((contDiffAt_snd.comp _ contDiffAt_fst).pow 2)

theorem ordinary_graph_power (φ : E → F) {U : Set E} (hu : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) (π : F →L[ℝ] E) (k : E)
    (hπ : ∀ x ∈ U, π (φ x) = x + k)
    (b : P → F × ℝ) (z : P → E) (hb : Continuous b) (hz : Continuous z)
    (hU : ∀ q, z q ∈ U)
    (hmin : ∀ q, IsLocalMin (fun x => chartPower φ (b q,x)) (z q))
    (ho : ∀ q (u : E), ‖u‖ = 1 → 0 < curvature (chartPower φ) (b q, z q) (0,u)) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ q (x : E), x ∈ U →
      ‖φ x - φ (z q)‖ < r →
      chartPower φ (b q, z q) + c * ‖φ x - φ (z q)‖^2 ≤ chartPower φ (b q,x) ∧
      chartPower φ (b q,x) ≤ chartPower φ (b q, z q) + C * ‖φ x - φ (z q)‖^2 := by
  have power_smooth (q : P) : ContDiffAt ℝ 2 (chartPower φ) (b q, z q) :=
    chartPower_contDiffAt (b q) (z q) (hφ.contDiffAt (hu.mem_nhds (hU q)))
  obtain ⟨R, hR, c, hc, C, hC, hg⟩ := compact_chart_minima (chartPower φ)
    b z hb hz power_smooth hmin ho
  have hzK := isCompact_range hz
  obtain ⟨δ, hδ, hδU⟩ := hzK.exists_cthickening_subset_open hu (range_subset_iff.mpr hU)
  let T := Metric.cthickening δ (range z)
  have locLip : LocallyLipschitzOn T φ := by
    intro x hx
    have hs := (hφ.contDiffAt (hu.mem_nhds (hδU hx))).of_le (m := 1) (by norm_num)
    obtain ⟨K, V, hV, hL⟩ := hs.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hL⟩
  obtain ⟨K, hLip⟩ := locLip.exists_lipschitzOnWith_of_compact hzK.cthickening
  let L := (K : ℝ) + 1
  let J := ‖π‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨min R δ / J, div_pos (lt_min hR hδ) hJ, c / L^2, div_pos hc (by positivity),
    C * J^2, by positivity, ?_⟩
  intro q x hxU hx
  have hproj := π.le_opNorm (φ x - φ (z q))
  rw [map_sub, hπ x hxU, hπ (z q) (hU q), add_sub_add_right_eq_sub] at hproj
  have hcoord : ‖x - z q‖ ≤ J * ‖φ x - φ (z q)‖ :=
    hproj.trans (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) (norm_nonneg _))
  have hsmall : ‖x - z q‖ < min R δ := hcoord.trans_lt
    (by simpa [mul_comm] using (lt_div_iff₀ hJ).mp hx)
  have hxT : x ∈ T := Metric.closedBall_subset_cthickening (mem_range_self q) δ
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using (lt_min_iff.mp hsmall).2.le)
  have hzT : z q ∈ T := Metric.self_subset_cthickening _ (mem_range_self q)
  have hd := hLip.dist_le_mul x hxT (z q) hzT
  rw [dist_eq_norm, dist_eq_norm] at hd
  have hamb : ‖φ x - φ (z q)‖ ≤ L * ‖x - z q‖ :=
    hd.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  obtain ⟨lower, upper⟩ := hg q x (lt_min_iff.mp hsmall).1
  constructor
  · apply le_trans _ lower
    apply add_le_add_right
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hL)]
    calc
      c * ‖φ x - φ (z q)‖^2 ≤ c * (L * ‖x-z q‖)^2 := by gcongr
      _ = c * ‖x-z q‖^2 * L^2 := by ring
  · apply upper.trans
    apply add_le_add_right
    calc
      C * ‖x-z q‖^2 ≤ C * (J * ‖φ x - φ (z q)‖)^2 := by gcongr
      _ = C * J^2 * ‖φ x - φ (z q)‖^2 := by ring

end Crossings.OrdinaryPower
