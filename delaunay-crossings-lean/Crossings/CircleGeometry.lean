-- Used in tetrahedra at fourth-order contacts on smooth curves and analytic links.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Crossings.CircleGeometry

open scoped InnerProductSpace
open Submodule Set

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable section

theorem chord_equation (c x : Space) :
    ‖x - c‖ = ‖c‖ ↔ ⟪x, x⟫_ℝ = 2 * ⟪x, c⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

theorem chord_independence {c x y : Space} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hsx : ‖x - c‖ = ‖c‖) (hsy : ‖y - c‖ = ‖c‖) :
    LinearIndependent ℝ ![x, y] := by
  rw [linearIndependent_fin2]
  refine ⟨hy, ?_⟩
  change ∀ k : ℝ, k • y ≠ x
  intro k hk
  have hx' := (chord_equation c x).1 hsx
  have hy' := (chord_equation c y).1 hsy
  rw [← hk, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left] at hx'
  have hpos := real_inner_self_pos.mpr hy
  have he : k * (k - 1) * ⟪y, y⟫_ℝ = 0 := by linear_combination hx' - k * hy'
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hpos.ne') with hk0 | hk1
  · exact hx (by simpa [hk0] using hk.symm)
  · have : k = 1 := by linarith
    exact hxy (by simpa [this] using hk.symm)

theorem pair_spans_plane {x y n : Space} (hn : n ≠ 0) (hx : ⟪n, x⟫_ℝ = 0)
    (hy : ⟪n, y⟫_ℝ = 0) (hli : LinearIndependent ℝ ![x, y]) :
    span ℝ ({x, y} : Set Space) = (ℝ ∙ n)ᗮ := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    simp only [insert_subset_iff, singleton_subset_iff, SetLike.mem_coe,
      mem_orthogonal_singleton_iff_inner_right]
    exact ⟨hx, hy⟩
  · have hdim := finrank_span_eq_card hli
    have hr : range ![x, y] = ({x, y} : Set Space) := Matrix.range_cons_cons_empty x y ![]
    rw [hr] at hdim
    simpa [finrank_orthogonal_span_singleton (n := 2) hn] using hdim.ge

def gramDet (x y : Space) : ℝ := ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ ^ 2

def firstCoeff (x y v : Space) : ℝ :=
  (⟪v, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪v, y⟫_ℝ * ⟪x, y⟫_ℝ) / gramDet x y

def secondCoeff (x y v : Space) : ℝ :=
  (⟪v, y⟫_ℝ * ⟪x, x⟫_ℝ - ⟪v, x⟫_ℝ * ⟪x, y⟫_ℝ) / gramDet x y

theorem gramDet_ne_zero {x y : Space} (hli : LinearIndependent ℝ ![x, y]) : gramDet x y ≠ 0 := by
  have h := (Matrix.det_gram_ne_zero_iff_linearIndependent (v := ![x, y])).mpr hli
  simpa [Matrix.det_fin_two, Matrix.gram_apply, gramDet, real_inner_comm y x, pow_two] using h

theorem coefficients_unique {x y v : Space} (hli : LinearIndependent ℝ ![x, y])
    {a b : ℝ} (h : a • x + b • y = v) :
    firstCoeff x y v = a ∧ secondCoeff x y v = b := by
  have hd := gramDet_ne_zero hli
  subst v
  unfold firstCoeff secondCoeff
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm y x]
  constructor <;> apply (div_eq_iff hd).mpr <;> unfold gramDet <;> rw [real_inner_comm x y] <;> ring

theorem coefficients_resolve_tangent {c x y n v : Space} (hn : n ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hv : v ≠ 0)
    (hsx : ‖x - c‖ = ‖c‖) (hsy : ‖y - c‖ = ‖c‖)
    (hnx : ⟪n, x⟫_ℝ = 0) (hny : ⟪n, y⟫_ℝ = 0) (hnv : ⟪n, v⟫_ℝ = 0)
    (hcv : ⟪v, c⟫_ℝ = 0) :
    firstCoeff x y v • x + secondCoeff x y v • y = v ∧
      firstCoeff x y v * secondCoeff x y v < 0 := by
  have hli := chord_independence hx hy hxy hsx hsy
  have hm : v ∈ span ℝ ({x, y} : Set Space) := by
    rw [pair_spans_plane hn hnx hny hli]
    exact mem_orthogonal_singleton_iff_inner_right.mpr hnv
  obtain ⟨a, b, hab⟩ := mem_span_pair.mp hm
  obtain ⟨ha, hb⟩ := coefficients_unique hli hab
  rw [ha, hb]
  refine ⟨hab, ?_⟩
  have hxc : 0 < ⟪x, c⟫_ℝ := by linarith [(chord_equation c x).1 hsx, real_inner_self_pos.mpr hx]
  have hyc : 0 < ⟪y, c⟫_ℝ := by linarith [(chord_equation c y).1 hsy, real_inner_self_pos.mpr hy]
  rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hcv
  have ha0 : a ≠ 0 := by
    intro ha0
    have hb0 : b = 0 := by simpa [ha0, hyc.ne'] using hcv
    exact hv (by simpa [ha0, hb0] using hab.symm)
  rcases ha0.lt_or_gt with ha' | ha'
  · apply mul_neg_of_neg_of_pos ha'
    by_contra! hb'
    linarith [mul_neg_of_neg_of_pos ha' hxc, mul_nonpos_of_nonpos_of_nonneg hb' hyc.le]
  · apply mul_neg_of_pos_of_neg ha'
    by_contra! hb'
    linarith [mul_pos ha' hxc, mul_nonneg hb' hyc.le]

theorem continuous_coefficients_on_interval {T : ℝ} (hT : 0 ≤ T)
    (c x y n v : ℝ → Space) (hx : ContinuousOn x (Icc 0 T))
    (hy : ContinuousOn y (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, n t ≠ 0 ∧ x t ≠ 0 ∧ y t ≠ 0 ∧ x t ≠ y t ∧ v t ≠ 0 ∧
      ‖x t - c t‖ = ‖c t‖ ∧ ‖y t - c t‖ = ‖c t‖ ∧ ⟪n t, x t⟫_ℝ = 0 ∧
      ⟪n t, y t⟫_ℝ = 0 ∧ ⟪n t, v t⟫_ℝ = 0 ∧ ⟪v t, c t⟫_ℝ = 0) :
    let a := fun t => firstCoeff (x t) (y t) (v t)
    let b := fun t => secondCoeff (x t) (y t) (v t)
    ContinuousOn a (Icc 0 T) ∧ ContinuousOn b (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, a t • x t + b t • y t = v t) ∧
      ((∀ t ∈ Icc 0 T, 0 < a t ∧ b t < 0) ∨ (∀ t ∈ Icc 0 T, a t < 0 ∧ 0 < b t)) := by
  dsimp only
  let a := fun t => firstCoeff (x t) (y t) (v t)
  let b := fun t => secondCoeff (x t) (y t) (v t)
  have hi t (ht : t ∈ Icc 0 T) : LinearIndependent ℝ ![x t, y t] := by
    obtain ⟨_, h₁, h₂, h₃, _, h₄, h₅, _⟩ := h t ht
    exact chord_independence h₁ h₂ h₃ h₄ h₅
  have hD : ContinuousOn (fun t => gramDet (x t) (y t)) (Icc 0 T) :=
    ((hx.inner hx).mul (hy.inner hy)).sub ((hx.inner hy).pow 2)
  have hden t (ht : t ∈ Icc 0 T) := gramDet_ne_zero (hi t ht)
  have ha : ContinuousOn a (Icc 0 T) :=
    (((hv.inner hx).mul (hy.inner hy)).sub ((hv.inner hy).mul (hx.inner hy))).div hD hden
  have hb : ContinuousOn b (Icc 0 T) :=
    (((hv.inner hy).mul (hx.inner hx)).sub ((hv.inner hx).mul (hx.inner hy))).div hD hden
  have hpoint t (ht : t ∈ Icc 0 T) : a t • x t + b t • y t = v t ∧ a t * b t < 0 := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := h t ht
    exact coefficients_resolve_tangent h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  refine ⟨ha, hb, fun t ht => (hpoint t ht).1, ?_⟩
  have hzero t (ht : t ∈ Icc 0 T) : a t ≠ 0 := by
    intro ht0
    simpa [ht0] using (hpoint t ht).2
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have keep {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
      (hs' : a s ≤ 0) (ht' : 0 ≤ a t) : False := by
    obtain ⟨w, hw, hw0⟩ := isPreconnected_Icc.intermediate_value hs ht ha ⟨hs', ht'⟩
    exact hzero w hw hw0
  rcases (hzero 0 h0).lt_or_gt with hneg | hpos
  · right
    intro t ht
    have htneg : a t < 0 := lt_of_not_ge (keep h0 ht hneg.le)
    exact ⟨htneg, (mul_neg_iff.mp (hpoint t ht).2).resolve_left (by rintro ⟨hlt, _⟩; linarith) |>.2⟩
  · left
    intro t ht
    have htpos : 0 < a t := lt_of_not_ge (fun htneg => keep ht h0 htneg hpos.le)
    exact ⟨htpos, (mul_neg_iff.mp (hpoint t ht).2).resolve_right (by rintro ⟨hlt, _⟩; linarith) |>.2⟩

def projectedCentre (c n : Space) : Space := c - (⟪n, c⟫_ℝ / ⟪n, n⟫_ℝ) • n

theorem osculating_circle_of_jets {c n v a : Space} (hn : n ≠ 0) (hv : v ≠ 0)
    (hnv : ⟪n, v⟫_ℝ = 0) (hna : ⟪n, a⟫_ℝ = 0) (hvc : ⟪v, c⟫_ℝ = 0)
    (hac : ⟪a, c⟫_ℝ = ⟪v, v⟫_ℝ) :
    let q := projectedCentre c n
    span ℝ ({v, a} : Set Space) = (ℝ ∙ n)ᗮ ∧
      ⟪n, q⟫_ℝ = 0 ∧ ⟪v, q⟫_ℝ = 0 ∧ ⟪a, q⟫_ℝ = ⟪v, v⟫_ℝ ∧ 0 < ‖q‖ ∧
      (∀ p, ⟪n, p⟫_ℝ = 0 → (‖p - c‖ = ‖c‖ ↔ ‖p - q‖ = ‖q‖)) ∧
      (∀ z, ⟪n, z⟫_ℝ = 0 → ⟪v, z⟫_ℝ = 0 → ⟪a, z⟫_ℝ = ⟪v, v⟫_ℝ → z = q) := by
  dsimp only
  let q := projectedCentre c n
  have hnn := (real_inner_self_pos.mpr hn).ne'
  have hvv := real_inner_self_pos.mpr hv
  have hac' : 0 < ⟪a, c⟫_ℝ := by linarith
  have hli : LinearIndependent ℝ ![v,a] := by
    rw [linearIndependent_fin2]
    change a ≠ 0 ∧ ∀ k : ℝ, k • a ≠ v
    refine ⟨fun h => by simp [h] at hac', ?_⟩
    intro k hk
    have hk' := congrArg (fun z : Space => ⟪z, c⟫_ℝ) hk
    simp only [real_inner_smul_left, hvc] at hk'
    have : k = 0 := (mul_eq_zero.mp hk').resolve_right hac'.ne'
    exact hv (by simpa [this] using hk.symm)
  have hspan := pair_spans_plane hn hnv hna hli
  have hnq : ⟪n, q⟫_ℝ = 0 := by
    simp only [q, projectedCentre, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hnn, sub_self]
  have hproj (p : Space) (hp : ⟪n, p⟫_ℝ = 0) : ⟪p,q⟫_ℝ = ⟪p,c⟫_ℝ := by
    simp only [q, projectedCentre, inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm n p, hp, mul_zero, sub_zero]
  have hvq := (hproj v hnv).trans hvc
  have haq := (hproj a hna).trans hac
  refine ⟨hspan, hnq, hvq, haq, norm_pos_iff.mpr (fun hz => ?_), ?_, ?_⟩
  · change q = 0 at hz
    rw [hz, inner_zero_right] at haq
    linarith
  · intro p hp
    rw [chord_equation, chord_equation, hproj p hp]
  · intro z hnz hvz haz
    have hz : z - q ∈ span ℝ ({v,a} : Set Space) := by
      rw [hspan, mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hnz, hnq, sub_zero]
    obtain ⟨s,t,hst⟩ := mem_span_pair.mp hz
    have herr : ⟪z - q, z - q⟫_ℝ = 0 := by
      calc
        _ = ⟪s • v + t • a, z - q⟫_ℝ := congrArg (fun w : Space => ⟪w, z - q⟫_ℝ) hst.symm
        _ = 0 := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            inner_sub_right, inner_sub_right, hvz, hvq, haz, haq]
          ring
    exact sub_eq_zero.mp ((real_inner_self_nonpos).mp herr.le)

private theorem decompose_across_plane {n z : Space} (hz : ⟪n,z⟫_ℝ ≠ 0) (w : Space) :
    ⟪n, w - (⟪n,w⟫_ℝ / ⟪n,z⟫_ℝ) • z⟫_ℝ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hz, sub_self]

theorem contact_triangle_interior {Γ : Set Space} {c x y n : Space} (hn : n ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hsx : ‖x - c‖ = ‖c‖) (hsy : ‖y - c‖ = ‖c‖)
    (hnx : ⟪n, x⟫_ℝ = 0) (hny : ⟪n, y⟫_ℝ = 0) (h₀ : 0 ∈ Γ) (hxΓ : x ∈ Γ) (hyΓ : y ∈ Γ)
    {u w : Space} (hu : u ∈ Γ) (hw : w ∈ Γ) (hpos : 0 < ⟪n,u⟫_ℝ) (hneg : ⟪n,w⟫_ℝ < 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b < 1) :
    a • x + b • y ∈ interior (convexHull ℝ Γ) := by
  have hplane := pair_spans_plane hn hnx hny (chord_independence hx hy hxy hsx hsy)
  have coords z (hz : ⟪n,z⟫_ℝ = 0) : ∃ s t : ℝ, s • x + t • y = z := by
    apply mem_span_pair.mp
    rw [hplane, mem_orthogonal_singleton_iff_inner_right]
    exact hz
  have hfull : span ℝ Γ = ⊤ := by
    apply top_unique
    intro z _
    let k := ⟪n,z⟫_ℝ / ⟪n,u⟫_ℝ
    obtain ⟨s,t,hst⟩ := coords (z-k • u) (decompose_across_plane hpos.ne' z)
    have he : s • x + t • y + k • u = z := by rw [hst, sub_add_cancel]
    rw [← he]
    exact add_mem (add_mem (smul_mem _ _ (subset_span hxΓ)) (smul_mem _ _ (subset_span hyΓ)))
      (smul_mem _ _ (subset_span hu))
  have hK : (interior (convexHull ℝ Γ)).Nonempty := by
    apply (convex_convexHull ℝ Γ).interior_nonempty_iff_affineSpan_eq_top.mpr
    rw [affineSpan_convexHull]
    apply SetLike.coe_injective
    have heq := affineSpan_insert_zero (k := ℝ) Γ
    rwa [insert_eq_of_mem h₀, hfull] at heq
  by_contra hboundary
  obtain ⟨f,hf,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ Γ) hboundary hK
  let q := f (a • x + b • y)
  have hq : q = a * f x + b * f y := by simp [q]
  have bound (z : Space) (hz : z ∈ Γ) : f z ≤ q := hmax _ (subset_convexHull ℝ Γ hz)
  have hq₀ : 0 ≤ q := by simpa using bound 0 h₀
  have hqz : q = 0 := by
    apply le_antisymm _ hq₀
    by_contra! h'
    have h₁ := mul_le_mul_of_nonneg_left (bound x hxΓ) ha.le
    have h₂ := mul_le_mul_of_nonneg_left (bound y hyΓ) hb.le
    nlinarith [mul_pos (sub_pos.mpr hs) h']
  have hfx : f x = 0 := by
    have hx' := bound x hxΓ
    have hy' := bound y hyΓ
    rw [hqz] at hx' hy' hq
    apply le_antisymm hx'
    by_contra! hx''
    linarith [mul_neg_of_pos_of_neg ha hx'', mul_nonpos_of_nonneg_of_nonpos hb.le hy']
  have hfy : f y = 0 := by
    rw [hqz, hfx, mul_zero, zero_add] at hq
    exact (mul_eq_zero.mp hq.symm).resolve_left hb.ne'
  have vanish z (hz : ⟪n,z⟫_ℝ = 0) : f z = 0 := by
    obtain ⟨s,t,hst⟩ := coords z hz
    rw [← hst]
    simp [hfx, hfy]
  have formula z : f z = (⟪n,z⟫_ℝ / ⟪n,u⟫_ℝ) * f u := by
    have he := vanish _ (decompose_across_plane hpos.ne' z)
    simpa [sub_eq_zero] using he
  have hfu : f u = 0 := by
    apply le_antisymm ((bound u hu).trans_eq hqz)
    by_contra! hu'
    have hp := mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hneg hpos) hu'
    linarith [formula w, bound w hw]
  apply hf
  ext z
  simp [formula z, hfu]

open Filter Topology

private theorem leading_derivative_limit {U : Set ℝ} (ho : IsOpen U) (hconv : Convex ℝ U)
    {t : ℝ} (ht : t ∈ U) {f : ℝ → ℝ} (j : ℕ) (hf : ContDiffOn ℝ j f U)
    (hzero : ∀ i < j, iteratedDeriv i f t = 0) :
    Tendsto (fun u => f u / (u - t)^j) (𝓝[≠] t)
      (𝓝 ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f t)) := by
  have hO := taylor_isLittleO hconv ht hf
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds ht)] at hO
  have hlim := hO.tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
  let c := (j.factorial : ℝ)⁻¹ * iteratedDeriv j f t
  have hpoly (u : ℝ) : taylorWithinEval f j U t u = (u-t)^j*c := by
    rw [taylor_within_apply, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_self j))]
    · rw [iteratedDerivWithin_of_isOpen ho ht, smul_eq_mul]
      dsimp [c]
      ring
    · intro i hi hij
      have hlt : i < j := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hij
      rw [iteratedDerivWithin_of_isOpen ho ht, hzero i hlt, smul_zero]
  have hlim' : Tendsto (fun u => (f u - taylorWithinEval f j U t u)/(u-t)^j+c)
      (𝓝[≠] t) (𝓝 (0+c)) := hlim.add tendsto_const_nhds
  rw [zero_add] at hlim'
  apply hlim'.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - t ≠ 0 := sub_ne_zero.mpr hu
  rw [hpoly]
  field_simp
  ring

theorem exact_contact_derivatives {U : Set ℝ} (ho : IsOpen U) (hconv : Convex ℝ U)
    {t : ℝ} (ht : t ∈ U) {f A : ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ k f U)
    (hA : ContinuousAt A t) (hfactor : ∀ᶠ u in 𝓝 t, f u = A u * (u - t)^k) :
    (∀ j < k, iteratedDeriv j f t = 0) ∧ iteratedDeriv k f t = k.factorial * A t := by
  have step (j : ℕ) (hj : j ≤ k) (hz : ∀ i < j, iteratedDeriv i f t = 0) :
      iteratedDeriv j f t = j.factorial * (A t * (0:ℝ)^(k-j)) := by
    have hlead := leading_derivative_limit ho hconv ht j (hf.of_le (by exact_mod_cast hj)) hz
    have hA' := hA.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
    have hsub : Tendsto (fun u : ℝ => u - t) (𝓝[≠] t) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 t))).sub
        (tendsto_const_nhds (x := t)))
    have heq : Tendsto (fun u => f u / (u-t)^j) (𝓝[≠] t) (𝓝 (A t * 0^(k-j))) := by
      apply (hA'.mul (hsub.pow (k-j))).congr'
      filter_upwards [hfactor.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hne
      have hn : u - t ≠ 0 := sub_ne_zero.mpr hne
      rw [hu, show k = (k-j)+j by omega, pow_add]
      have hc : (k - j + j) - j = k-j := by omega
      simp only [hc]
      field_simp [hn]
    have he := tendsto_nhds_unique hlead heq
    have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp at he
    linarith
  have hz (j : ℕ) (hj : j < k) : iteratedDeriv j f t = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have h := step j hj.le (fun i hi => ih i hi (hi.trans hj))
      simpa [Nat.sub_ne_zero_of_lt hj] using h
  refine ⟨hz, ?_⟩
  simpa using step k le_rfl hz

theorem cubic_crosses {U : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) {t : ℝ} (ht : t ∈ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f U) (hz : ∀ j < 3, iteratedDeriv j f t = 0)
    (h3 : iteratedDeriv 3 f t ≠ 0) {W : Set ℝ} (hW : W ∈ 𝓝 t) :
    (∃ u ∈ W, 0 < f u) ∧ (∃ w ∈ W, f w < 0) := by
  let c : ℝ := ((3 : ℕ).factorial : ℝ)⁻¹ * iteratedDeriv 3 f t
  have hc' : c ≠ 0 := mul_ne_zero (inv_ne_zero (by norm_num)) h3
  have hl := leading_derivative_limit ho hc ht 3 hf hz
  have he : ∀ᶠ u in 𝓝[≠] t, 0 < (f u / (u-t)^3) * c := by
    apply (hl.mul (tendsto_const_nhds (x := c))).eventually (Ioi_mem_nhds ?_)
    exact mul_self_pos.mpr hc'
  have hr : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have hleft : 𝓝[<] t ≤ 𝓝[≠] t := nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have hr' : ∃ u ∈ W, 0 < f u * c := by
    apply Filter.Eventually.exists (f := 𝓝[>] t)
    filter_upwards [he.filter_mono hr, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hW] with u hu htu huW
    refine ⟨huW, ?_⟩
    have hpow : 0 < (u-t)^3 := pow_pos (sub_pos.mpr htu) _
    rwa [div_mul_eq_mul_div, div_pos_iff_of_pos_right hpow] at hu
  have hl' : ∃ u ∈ W, f u * c < 0 := by
    apply Filter.Eventually.exists (f := 𝓝[<] t)
    filter_upwards [he.filter_mono hleft, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hW] with u hu hut huW
    refine ⟨huW, ?_⟩
    have hpow : (u-t)^3 < 0 := by
      have hs : u-t < 0 := sub_neg.mpr (show u < t from hut)
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs.ne) hs
    rw [div_mul_eq_mul_div] at hu
    exact (div_pos_iff.mp hu).resolve_left (by rintro ⟨_,hp⟩; linarith) |>.1
  obtain ⟨r,hrW,hrv⟩ := hr'
  obtain ⟨l,hlW,hlv⟩ := hl'
  rcases hc'.lt_or_gt with hcn | hcp
  · exact ⟨⟨l,hlW,(mul_neg_iff.mp hlv).resolve_right (by rintro ⟨_,h⟩; linarith) |>.1⟩,
      ⟨r,hrW,(mul_pos_iff.mp hrv).resolve_left (by rintro ⟨_,h⟩; linarith) |>.1⟩⟩
  · exact ⟨⟨r,hrW,(mul_pos_iff.mp hrv).resolve_right (by rintro ⟨_,h⟩; linarith) |>.1⟩,
      ⟨l,hlW,(mul_neg_iff.mp hlv).resolve_left (by rintro ⟨_,h⟩; linarith) |>.1⟩⟩

def arcPower (c : ℝ → Space) (s : ℝ → ℝ) (b : ℝ → Space) (t u : ℝ) : ℝ :=
  s t + (⟪b u,b u⟫_ℝ - 2 * ⟪c t,b u⟫_ℝ)

structure ExactArc (U I : Set ℝ) (c : ℝ → Space) (s : ℝ → ℝ) (b : ℝ → Space) (k : ℕ) : Prop where
  smooth : ContDiffOn ℝ 4 b U
  factor : ∀ t ∈ I, ∃ A : ℝ → ℝ, ContinuousAt A t ∧ 0 < A t ∧
    ∀ᶠ u in 𝓝 t, arcPower c s b t u = A u * (u-t)^k

private theorem scalar_jet {b : ℝ → Space} {t : ℝ} (n : ℕ) (hb : ContDiffAt ℝ n b t) (v : Space) :
    iteratedDeriv n (fun u => ⟪v,b u⟫_ℝ) t = ⟪v,iteratedDeriv n b t⟫_ℝ := by
  let L := innerSL ℝ v
  change iteratedDeriv n (L ∘ b) t = L (iteratedDeriv n b t)
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hb le_rfl]
  rfl

private theorem jet_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → E} {U : Set ℝ} (ho : IsOpen U) (hb : ContDiffOn ℝ 4 b U) {t : ℝ} (ht : t ∈ U)
    {j : ℕ} (hj : j < 4) : HasDerivAt (iteratedDeriv j b) (iteratedDeriv (j+1) b t) t := by
  have hd := hb.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj) ho.uniqueDiffOn
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  exact ((hd.congr (fun u hu => (iteratedDerivWithin_of_isOpen ho hu).symm)) t ht).differentiableAt (ho.mem_nhds ht)

private theorem arcPower_jet {U : Set ℝ} (ho : IsOpen U) {c b : ℝ → Space} {s : ℝ → ℝ}
    (hb : ContDiffOn ℝ 4 b U) {u : ℝ} (hu : u ∈ U) (t : ℝ) {j : ℕ} (hj : 0 < j) (hj4 : j ≤ 4) :
    iteratedDeriv j (arcPower c s b t) u =
      iteratedDeriv j (fun z => ⟪b z,b z⟫_ℝ) u - 2 * ⟪c t,iteratedDeriv j b u⟫_ℝ := by
  have h : ContDiffAt ℝ j b u := (hb.contDiffAt (ho.mem_nhds hu)).of_le (by exact_mod_cast hj4)
  unfold arcPower
  rw [iteratedDeriv_const_add hj, iteratedDeriv_fun_sub (h.inner ℝ h)
    (contDiffAt_const.mul (contDiffAt_const.inner ℝ h)), iteratedDeriv_const_mul_field, scalar_jet j h]

private theorem ExactArc.diagonal_jets {U I : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) (hi : I ⊆ U)
    {c b : ℝ → Space} {s : ℝ → ℝ} {k : ℕ} (hk : k ≤ 4) (h : ExactArc U I c s b k)
    {t : ℝ} (ht : t ∈ I) :
    (∀ j < k, iteratedDeriv j (arcPower c s b t) t = 0) ∧ 0 < iteratedDeriv k (arcPower c s b t) t := by
  obtain ⟨A,hA,hpos,hfac⟩ := h.factor t ht
  have hf : ContDiffOn ℝ 4 (arcPower c s b t) U := contDiffOn_const.add
    ((h.smooth.inner ℝ h.smooth).sub (contDiffOn_const.mul (contDiffOn_const.inner ℝ h.smooth)))
  obtain ⟨hz,hk'⟩ := exact_contact_derivatives ho hc (hi ht) (hf.of_le (by exact_mod_cast hk)) hA hfac
  refine ⟨hz, ?_⟩
  rw [hk']
  positivity

theorem quartic_moving_normal {U : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) {T : ℝ}
    (hT : 0 < T) (hi : Icc 0 T ⊆ U) {c b : ℝ → Space} {s : ℝ → ℝ}
    (hcs : DifferentiableOn ℝ c (Icc 0 T)) (h : ExactArc U (Icc 0 T) c s b 4)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let n := derivWithin c (Icc 0 T) t
    ⟪n, iteratedDeriv 1 b t⟫_ℝ = 0 ∧ ⟪n, iteratedDeriv 2 b t⟫_ℝ = 0 ∧
      0 < ⟪n, iteratedDeriv 3 b t⟫_ℝ := by
  let I := Icc 0 T
  let W := fun z => ⟪b z,b z⟫_ℝ
  have hW := h.smooth.inner ℝ h.smooth
  have hcu := (hcs t ht).hasDerivWithinAt
  have diag (u : ℝ) (hu : u ∈ I) := h.diagonal_jets ho hc hi le_rfl hu
  have step (j : ℕ) (hl : 0 < j) (hj : j < 4) :
      iteratedDeriv (j+1) (arcPower c s b t) t = 2 * ⟪derivWithin c I t, iteratedDeriv j b t⟫_ℝ := by
    have hder := (jet_derivative ho hW (hi ht) hj).hasDerivWithinAt.sub
      ((hcu.inner ℝ (jet_derivative ho h.smooth (hi ht) hj).hasDerivWithinAt).const_mul 2)
    have hz : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) _ I t := hder.congr_of_mem (fun u hu => by
      simp only [Pi.sub_apply]
      rw [← arcPower_jet (c := c) (s := s) ho h.smooth (hi hu) u hl hj.le]
      exact ((diag u hu).1 j hj).symm) ht
    have he := hz.derivWithin (uniqueDiffOn_Icc hT t ht)
    have hz0 : derivWithin (fun _ : ℝ => (0:ℝ)) I t = 0 :=
      (hasDerivWithinAt_const t I (0:ℝ)).derivWithin (uniqueDiffOn_Icc hT t ht)
    rw [hz0] at he
    dsimp [I]
    rw [arcPower_jet ho h.smooth (hi ht) t (by omega) (by omega)]
    linarith
  obtain ⟨hz,h4⟩ := diag t ht
  dsimp only
  constructor
  · linarith [step 1 (by decide) (by decide), hz 2 (by decide)]
  constructor
  · linarith [step 2 (by decide) (by decide), hz 3 (by decide)]
  · linarith [step 3 (by decide) (by decide)]

private theorem first_height_jet {U : Set ℝ} (ho : IsOpen U) {b : ℝ → Space}
    (hb : ContDiffOn ℝ 4 b U) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv 1 (fun z => ⟪b z,b z⟫_ℝ) t = 2 * ⟪b t, iteratedDeriv 1 b t⟫_ℝ := by
  have hb' : HasDerivAt b (iteratedDeriv 1 b t) t := by simpa using jet_derivative ho hb ht (j := 0) (by decide)
  have he := (hb'.inner ℝ hb').deriv
  rw [real_inner_comm (b t) (iteratedDeriv 1 b t)] at he
  simpa only [iteratedDeriv_one, two_mul] using he

private theorem second_height_jet {U : Set ℝ} (ho : IsOpen U) {b : ℝ → Space}
    (hb : ContDiffOn ℝ 4 b U) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv 2 (fun z => ⟪b z,b z⟫_ℝ) t =
      2 * (⟪b t,iteratedDeriv 2 b t⟫_ℝ + ⟪iteratedDeriv 1 b t,iteratedDeriv 1 b t⟫_ℝ) := by
  have hb' : HasDerivAt b (iteratedDeriv 1 b t) t := by simpa using jet_derivative ho hb ht (j := 0) (by decide)
  have hd := (hb'.inner ℝ (jet_derivative ho hb ht (j := 1) (by decide))).const_mul 2
  have heq : (fun u => 2 * ⟪b u, iteratedDeriv 1 b u⟫_ℝ) =ᶠ[𝓝 t] iteratedDeriv 1 (fun z => ⟪b z,b z⟫_ℝ) := by
    filter_upwards [ho.mem_nhds ht] with u hu using (first_height_jet ho hb hu).symm
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
  exact (hd.congr_of_eventuallyEq heq.symm).deriv

private theorem moving_contact {U : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) {T : ℝ}
    (hT : 0 < T) (hi : Icc 0 T ⊆ U) {c b : ℝ → Space} {s : ℝ → ℝ} {k : ℕ} (hk : 1 < k) (hk4 : k ≤ 4)
    (hcs : DifferentiableOn ℝ c (Icc 0 T)) (hss : DifferentiableOn ℝ s (Icc 0 T))
    (h : ExactArc U (Icc 0 T) c s b k) {t : ℝ} (ht : t ∈ Icc 0 T) :
    arcPower c s b t t = 0 ∧ ⟪iteratedDeriv 1 b t, c t - b t⟫_ℝ = 0 ∧
      2 * ⟪derivWithin c (Icc 0 T) t,b t⟫_ℝ = derivWithin s (Icc 0 T) t := by
  let I := Icc 0 T
  have h0 (u : ℝ) (hu : u ∈ I) : arcPower c s b u u = 0 := (h.diagonal_jets ho hc hi hk4 hu).1 0 (by omega)
  have h1 := (h.diagonal_jets ho hc hi hk4 ht).1 1 hk
  rw [arcPower_jet ho h.smooth (hi ht) t (by decide) (by decide), first_height_jet ho h.smooth (hi ht)] at h1
  have hb' : HasDerivWithinAt b (iteratedDeriv 1 b t) I t := by
    simpa using (jet_derivative ho h.smooth (hi ht) (j := 0) (by decide)).hasDerivWithinAt (s := I)
  have hd := (hss t ht).hasDerivWithinAt.add ((hb'.inner ℝ hb').sub (((hcs t ht).hasDerivWithinAt.inner ℝ hb').const_mul 2))
  have hz : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) _ I t := hd.congr_of_mem (fun u hu => (h0 u hu).symm) ht
  have hdiff := hz.derivWithin (uniqueDiffOn_Icc hT t ht)
  have hz' : derivWithin (fun _ : ℝ => (0:ℝ)) I t = 0 :=
    (hasDerivWithinAt_const t I (0:ℝ)).derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [hz'] at hdiff
  rw [real_inner_comm (b t) (iteratedDeriv 1 b t)] at hdiff
  refine ⟨h0 t ht, ?_, by linarith⟩
  rw [inner_sub_right, real_inner_comm (c t) _, real_inner_comm (b t) _]
  linarith

private theorem quartic_acceleration {U I : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) (hi : I ⊆ U)
    {c b : ℝ → Space} {s : ℝ → ℝ} (h : ExactArc U I c s b 4) {t : ℝ} (ht : t ∈ I) :
    ⟪iteratedDeriv 2 b t,c t - b t⟫_ℝ = ⟪iteratedDeriv 1 b t,iteratedDeriv 1 b t⟫_ℝ := by
  have he := (h.diagonal_jets ho hc hi le_rfl ht).1 2 (by decide)
  rw [arcPower_jet ho h.smooth (hi ht) t (by decide) (by decide), second_height_jet ho h.smooth (hi ht)] at he
  rw [inner_sub_right, real_inner_comm (c t) _, real_inner_comm (b t) _]
  linarith

private theorem power_chord {c b r : ℝ → Space} {s : ℝ → ℝ} {t : ℝ}
    (hb : arcPower c s b t t = 0) (hr : arcPower c s r t t = 0) :
    ‖(r t - b t) - (c t - b t)‖ = ‖c t - b t‖ := by
  apply (chord_equation _ _).2
  simp only [inner_sub_left, inner_sub_right]
  unfold arcPower at hb hr
  linarith [real_inner_comm (r t) (b t), real_inner_comm (r t) (c t), real_inner_comm (b t) (c t)]

private theorem arc_crossings {U : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) {t : ℝ} (ht : t ∈ U)
    {b : ℝ → Space} (hb : ContDiffOn ℝ 4 b U) {n : Space}
    (h1 : ⟪n,iteratedDeriv 1 b t⟫_ℝ = 0) (h2 : ⟪n,iteratedDeriv 2 b t⟫_ℝ = 0)
    (h3 : 0 < ⟪n,iteratedDeriv 3 b t⟫_ℝ) :
    (∃ u ∈ U, 0 < ⟪n,b u - b t⟫_ℝ) ∧ (∃ w ∈ U, ⟪n,b w - b t⟫_ℝ < 0) := by
  let f := fun u => -⟪n,b t⟫_ℝ + ⟪n,b u⟫_ℝ
  have hf : ContDiffOn ℝ 3 f U := contDiffOn_const.add (contDiffOn_const.inner ℝ (hb.of_le (by decide)))
  have hj {j : ℕ} (hj₁ : 0 < j) (hj₂ : j ≤ 4) : iteratedDeriv j f t = ⟪n,iteratedDeriv j b t⟫_ℝ := by
    dsimp only [f]
    rw [iteratedDeriv_const_add hj₁, scalar_jet j ((hb.contDiffAt (ho.mem_nhds ht)).of_le (by exact_mod_cast hj₂))]
  have hz (j : ℕ) (hlt : j < 3) : iteratedDeriv j f t = 0 := by
    interval_cases j
    · simp [f]
    · exact (hj (by decide) (by decide)).trans h1
    · exact (hj (by decide) (by decide)).trans h2
  have h3' := hj (j := 3) (by decide) (by decide)
  obtain ⟨⟨u,hu,hpos⟩,⟨w,hw,hneg⟩⟩ := cubic_crosses ho hc ht hf hz (h3'.trans_ne h3.ne') (ho.mem_nhds ht)
  refine ⟨⟨u,hu,?_⟩,⟨w,hw,?_⟩⟩ <;> rw [inner_sub_right] <;> dsimp [f] at hpos hneg <;> linarith

private theorem family_frame {U : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) {T : ℝ}
    (hT : 0 < T) (hi : Icc 0 T ⊆ U) {c b r z : ℝ → Space} {s : ℝ → ℝ}
    (hcs : DifferentiableOn ℝ c (Icc 0 T)) (hss : DifferentiableOn ℝ s (Icc 0 T))
    (hb : ExactArc U (Icc 0 T) c s b 4) (hr : ExactArc U (Icc 0 T) c s r 2)
    (hz : ExactArc U (Icc 0 T) c s z 2) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hd : r t ≠ b t ∧ z t ≠ b t ∧ r t ≠ z t ∧ iteratedDeriv 1 b t ≠ 0) :
    let n := derivWithin c (Icc 0 T) t
    let x := r t - b t
    let y := z t - b t
    let v := iteratedDeriv 1 b t
    let C := c t - b t
    n ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ v ≠ 0 ∧ ‖x-C‖ = ‖C‖ ∧ ‖y-C‖ = ‖C‖ ∧
      ⟪n,x⟫_ℝ = 0 ∧ ⟪n,y⟫_ℝ = 0 ∧ ⟪n,v⟫_ℝ = 0 ∧ ⟪v,C⟫_ℝ = 0 := by
  obtain ⟨h1,_,h3⟩ := quartic_moving_normal ho hc hT hi hcs hb ht
  obtain ⟨b0,bt,bp⟩ := moving_contact ho hc hT hi (by decide) (by decide) hcs hss hb ht
  obtain ⟨r0,_,rp⟩ := moving_contact ho hc hT hi (by decide) (by decide) hcs hss hr ht
  obtain ⟨z0,_,zp⟩ := moving_contact ho hc hT hi (by decide) (by decide) hcs hss hz ht
  dsimp only
  refine ⟨fun h => by simp [h] at h3, sub_ne_zero.mpr hd.1, sub_ne_zero.mpr hd.2.1,
    fun h => hd.2.2.1 (sub_left_inj.mp h), hd.2.2.2, power_chord b0 r0, power_chord b0 z0,
    ?_, ?_, h1, bt⟩ <;> rw [inner_sub_right] <;> linarith

open scoped Pointwise

private theorem interior_from_translated_hull {Γ : Set Space} {p v : Space}
    (h : v ∈ interior (convexHull ℝ ((-p) +ᵥ Γ))) : p + v ∈ interior (convexHull ℝ Γ) := by
  rw [convexHull_vadd, interior_vadd] at h
  obtain ⟨w, hw, h⟩ := h
  change -p + w = v at h
  simpa [← h] using hw

def CurvatureCentre (v a q : Space) : Prop :=
  q ∈ span ℝ ({v,a} : Set Space) ∧ ⟪v,q⟫_ℝ = 0 ∧ ⟪a,q⟫_ℝ = ⟪v,v⟫_ℝ

def OnOsculatingCircle (v a q p : Space) : Prop :=
  p ∈ span ℝ ({v,a} : Set Space) ∧ ‖p-q‖ = ‖q‖

private theorem contact_conclusions {U : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) {T : ℝ}
    (hT : 0 < T) (hi : Icc 0 T ⊆ U) {c b r z : ℝ → Space} {s : ℝ → ℝ} {Γ : Set Space}
    (hcs : DifferentiableOn ℝ c (Icc 0 T)) (hss : DifferentiableOn ℝ s (Icc 0 T))
    (hb : ExactArc U (Icc 0 T) c s b 4) (hr : ExactArc U (Icc 0 T) c s r 2)
    (hz : ExactArc U (Icc 0 T) c s z 2) (hΓ : ∀ u ∈ U, b u ∈ Γ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hrΓ : r t ∈ Γ) (hzΓ : z t ∈ Γ) (hd : r t ≠ b t ∧ z t ≠ b t ∧ r t ≠ z t ∧ iteratedDeriv 1 b t ≠ 0) :
    let x := r t-b t
    let y := z t-b t
    let v := iteratedDeriv 1 b t
    let a := iteratedDeriv 2 b t
    (∃ q, CurvatureCentre v a q ∧ (∀ q', CurvatureCentre v a q' → q' = q) ∧ 0 < ‖q‖ ∧
      OnOsculatingCircle v a q 0 ∧ OnOsculatingCircle v a q x ∧ OnOsculatingCircle v a q y) ∧
    (∀ α β : ℝ, 0 < α → 0 < β → α+β < 1 → b t + (α • x + β • y) ∈ interior (convexHull ℝ Γ)) := by
  let n := derivWithin c (Icc 0 T) t
  obtain ⟨hn,hx,hy,hxy,hv,hsx,hsy,hnx,hny,hnv,hvc⟩ := family_frame ho hc hT hi hcs hss hb hr hz ht hd
  obtain ⟨_,hna,hnj⟩ := quartic_moving_normal ho hc hT hi hcs hb ht
  have hac := quartic_acceleration ho hc hi hb ht
  obtain ⟨hspan,hnq,hvq,haq,hqpos,hcircle,hunique⟩ := osculating_circle_of_jets hn hv hnv hna hvc hac
  have pmem (p : Space) : p ∈ span ℝ ({iteratedDeriv 1 b t,iteratedDeriv 2 b t} : Set Space) ↔ ⟪n,p⟫_ℝ = 0 := by
    rw [hspan, mem_orthogonal_singleton_iff_inner_right]
  dsimp only
  constructor
  · refine ⟨_,⟨(pmem _).2 hnq,hvq,haq⟩,fun p hp => hunique p ((pmem _).1 hp.1) hp.2.1 hp.2.2,
      hqpos, ⟨zero_mem _, by simp⟩, ⟨(pmem _).2 hnx, (hcircle _ hnx).1 hsx⟩,
      ⟨(pmem _).2 hny, (hcircle _ hny).1 hsy⟩⟩
  · intro α β hα hβ hsum
    apply interior_from_translated_hull
    have hshift (p : Space) (hp : p ∈ Γ) : p - b t ∈ (-b t) +ᵥ Γ :=
      ⟨p, hp, by simp [sub_eq_add_neg, add_comm]⟩
    have hzero : (0:Space) ∈ (-b t) +ᵥ Γ := by simpa using hshift _ (hΓ _ (hi ht))
    obtain ⟨⟨u,hu,hp⟩,⟨w,hw,hm⟩⟩ := arc_crossings ho hc (hi ht) hb.smooth hnv hna hnj
    exact contact_triangle_interior hn hx hy hxy hsx hsy hnx hny hzero (hshift _ hrΓ) (hshift _ hzΓ)
      (hshift _ (hΓ _ hu)) (hshift _ (hΓ _ hw)) hp hm hα hβ hsum

def sphereOffset (c : ℝ → Space) (ρ : ℝ → ℝ) (t : ℝ) : ℝ := ⟪c t,c t⟫_ℝ - (ρ t)^2

theorem arcPower_eq_sphere_power (c b : ℝ → Space) (ρ : ℝ → ℝ) (t u : ℝ) :
    arcPower c (sphereOffset c ρ) b t u = ‖b u-c t‖^2 - (ρ t)^2 := by
  rw [arcPower, sphereOffset, norm_sub_sq_real, real_inner_comm (b u) (c t),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private theorem triangle_weak_weights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p x y q : E} (hq : q ∈ convexHull ℝ ({p,x,y} : Set E)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ q = p + a • (x-p) + b • (y-p) := by
  let K : Set E := {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤1 ∧ z=p+a•(x-p)+b•(y-p)}
  apply convexHull_min (t := K) _ _ hq
  · intro z hz
    rcases hz with (rfl | rfl | hz)
    · exact ⟨0,0,le_rfl,le_rfl,by norm_num,by simp⟩
    · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by simp⟩
    · rcases hz with rfl
      exact ⟨0,1,le_rfl,by norm_num,by norm_num,by simp⟩
  · rintro z ⟨a,b,ha,hb,hab,rfl⟩ z' ⟨c,d,hc,hd,hcd,rfl⟩ l m hl hm hlm
    refine ⟨l*a+m*c,l*b+m*d,by positivity,by positivity,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hab hl, mul_le_mul_of_nonneg_left hcd hm]
    · match_scalars <;> nlinarith

theorem triangle_positive_weights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p x y q : E} (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ ({p,x,y} : Set E))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b < 1 ∧ q = p + a • (x-p) + b • (y-p) := by
  let K := convexHull ℝ ({p,x,y} : Set E)
  let A := affineSpan ℝ K
  obtain ⟨q', hq', rfl⟩ := hq
  let c := p + (1/3 : ℝ) • (x-p) + (1/3 : ℝ) • (y-p)
  have inA (z : E) (hz : z ∈ ({p,x,y} : Set E)) : z ∈ A :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ _ hz)
  have hpA := inA p (by simp)
  have hxA := inA x (by simp)
  have hyA := inA y (by simp)
  have hcA : c ∈ A := by
    have h₁ := A.smul_vsub_vadd_mem (1/3 : ℝ) hxA hpA hpA
    have h₂ := A.smul_vsub_vadd_mem (1/3 : ℝ) hyA hpA h₁
    simpa [c, vsub_eq_sub, vadd_eq_add, add_comm, add_assoc, add_left_comm] using h₂
  let L (t : ℝ) : A := ⟨t • ((q' : E)-c) + (q' : E),
    A.smul_vsub_vadd_mem t q'.property hcA q'.property⟩
  have hcont : Continuous L := by dsimp [L]; fun_prop
  have hL0 : L 0 = q' := by apply Subtype.ext; simp [L]
  have he : ∀ᶠ t in 𝓝 (0:ℝ), (L t : E) ∈ K := by
    have hN : (Subtype.val ⁻¹' K : Set A) ∈ 𝓝 (L 0) := by
      rw [hL0]
      exact mem_interior_iff_mem_nhds.mp hq'
    exact (hcont.continuousAt (x := (0:ℝ))).tendsto hN
  obtain ⟨t, ht, hz⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t)).exists
  obtain ⟨a,b,ha,hb,hab,heq⟩ := triangle_weak_weights ht
  have ht1 : 0 < 1+t := by linarith
  refine ⟨(a+t/3)/(1+t),(b+t/3)/(1+t),by positivity,by positivity,?_,?_⟩
  · rw [← add_div, div_lt_iff₀ ht1]
    linarith
  · calc
      (q' : E) = (1+t)⁻¹ • ((L t : E) + t • c) := by
        dsimp only [L]
        match_scalars <;> field_simp [ht1.ne'] <;> ring
      _ = _ := by
        rw [heq]
        dsimp only [c]
        match_scalars <;> field_simp [ht1.ne']
        ring

theorem lemma_D1 {U : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) {T : ℝ} (hT : 0 < T)
    (hi : Icc 0 T ⊆ U) {c b r z : ℝ → Space} {ρ : ℝ → ℝ} {Γ : Set Space}
    (hcs : DifferentiableOn ℝ c (Icc 0 T)) (hρ : DifferentiableOn ℝ ρ (Icc 0 T))
    (hb : ExactArc U (Icc 0 T) c (sphereOffset c ρ) b 4)
    (hr : ExactArc U (Icc 0 T) c (sphereOffset c ρ) r 2)
    (hz : ExactArc U (Icc 0 T) c (sphereOffset c ρ) z 2)
    (hΓ : ∀ u ∈ U, b u ∈ Γ) (hrΓ : ∀ t ∈ Icc 0 T, r t ∈ Γ) (hzΓ : ∀ t ∈ Icc 0 T, z t ∈ Γ)
    (hd : ∀ t ∈ Icc 0 T, r t ≠ b t ∧ z t ≠ b t ∧ r t ≠ z t ∧ iteratedDeriv 1 b t ≠ 0) :
    ∃ α β : ℝ → ℝ, ContinuousOn α (Icc 0 T) ∧ ContinuousOn β (Icc 0 T) ∧
      ((∀ t ∈ Icc 0 T, 0 < α t ∧ β t < 0) ∨ (∀ t ∈ Icc 0 T, α t < 0 ∧ 0 < β t)) ∧
      ∀ t ∈ Icc 0 T,
        let x := r t-b t
        let y := z t-b t
        let v := iteratedDeriv 1 b t
        let a := iteratedDeriv 2 b t
        (∀ A B : ℝ, A • x + B • y = v ↔ A = α t ∧ B = β t) ∧
        (∃ q, CurvatureCentre v a q ∧ (∀ q', CurvatureCentre v a q' → q' = q) ∧ 0 < ‖q‖ ∧
          OnOsculatingCircle v a q 0 ∧ OnOsculatingCircle v a q x ∧ OnOsculatingCircle v a q y) ∧
        intrinsicInterior ℝ (convexHull ℝ ({b t,r t,z t} : Set Space)) ⊆ interior (convexHull ℝ Γ) := by
  let I := Icc 0 T
  have hss : DifferentiableOn ℝ (sphereOffset c ρ) I := (hcs.inner ℝ hcs).sub (hρ.pow 2)
  have frame t (ht : t ∈ I) := family_frame ho hc hT hi hcs hss hb hr hz ht (hd t ht)
  have cv : ContinuousOn (iteratedDeriv 1 b) I := by
    have hw := hb.smooth.continuousOn_iteratedDerivWithin (m := 1) (by decide) ho.uniqueDiffOn
    exact (hw.congr (fun u hu => (iteratedDerivWithin_of_isOpen ho hu).symm)).mono hi
  obtain ⟨hA,hB,hdec,hsign⟩ := continuous_coefficients_on_interval hT.le (fun t => c t - b t)
    (fun t => r t-b t) (fun t => z t-b t) (derivWithin c I) (iteratedDeriv 1 b)
    ((hr.smooth.continuousOn.sub hb.smooth.continuousOn).mono hi)
    ((hz.smooth.continuousOn.sub hb.smooth.continuousOn).mono hi) cv frame
  refine ⟨_,_,hA,hB,hsign,?_⟩
  intro t ht
  obtain ⟨hcircle,htriangle⟩ := contact_conclusions ho hc hT hi hcs hss hb hr hz hΓ ht (hrΓ t ht) (hzΓ t ht) (hd t ht)
  refine ⟨?_, hcircle, ?_⟩
  swap
  · intro p hp
    obtain ⟨a,b',ha,hb',hs,rfl⟩ := triangle_positive_weights hp
    simpa only [add_assoc] using htriangle a b' ha hb' hs
  obtain ⟨_,hx,hy,hxy,_,hsx,hsy,_⟩ := frame t ht
  intro A B
  constructor
  · intro he
    obtain ⟨hA',hB'⟩ := coefficients_unique (chord_independence hx hy hxy hsx hsy) he
    exact ⟨hA'.symm,hB'.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact hdec t ht

end
end Crossings.CircleGeometry
