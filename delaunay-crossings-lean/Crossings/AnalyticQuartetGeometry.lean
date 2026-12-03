-- Uniform phase and geometric estimates for a perturbed quartet of sites.
import Crossings.HelixGlobal
import Crossings.AnalyticLinkGridCertificates

noncomputable section
namespace Crossings.AnalyticQuartetGeometry
open Set Filter Metric Real CircleGeometry HelicalAngularCharts HelicalContact HelixGlobal
open scoped Topology ContDiff

def width (n : ℕ) : ℝ := (n:ℝ) ^ (-(1/3:ℝ))

theorem scale_cube {n : ℕ} (hn : 0<n) : (width n)^3 = 1/(n:ℝ) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  unfold width
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  norm_num [one_div,Real.rpow_neg_one]

theorem scale_sq {n : ℕ} (hn : 0<n) : (width n)^2 = (n:ℝ)^(-(2/3:ℝ)) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  unfold width
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  norm_num

theorem width_pos {n : ℕ} (hn : 0<n) : 0 < width n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem width_zero : Tendsto width atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : 0<(1/3:ℝ))).comp tendsto_natCast_atTop_atTop

theorem phase_window {ε : ℝ} (ep : 0<ε) (es : ε<1/3) :
    ∀ᶠ n : ℕ in atTop, 0 < width n ∧ width n ≤ 1/8 ∧
      8*(width n)^2 ≤ (n:ℝ)^(-ε) := by
  have expPos : 0 < 2/3-ε := by linarith
  have rt : Tendsto (fun n : ℕ => (n:ℝ)^(-(2/3-ε))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop expPos).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),width_zero.eventually_lt_const (by norm_num : (0:ℝ)<1/8),
    rt.eventually_lt_const (by norm_num : (0:ℝ)<1/8)] with n hn hw hr
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  refine ⟨width_pos hn,hw.le,?_⟩
  rw [scale_sq hn,show -(2/3:ℝ) = -(2/3-ε)+(-ε) by ring,Real.rpow_add hp]
  have pos := Real.rpow_pos_of_pos hp (-ε)
  change (n:ℝ)^(-(2/3-ε)) < 1/8 at hr
  nlinarith [mul_lt_mul_of_pos_right hr pos]

theorem points_in_window {w T t : ℝ} (hw : 0<w) (ws : w≤1/8)
    (fit : 8*w^2 ≤ T) (ht : t∈Icc 0 (T/2)) :
    (∀ k∈Icc (0:ℝ) 4, t+k*w^3 ∈ Icc 0 T) ∧
    (∀ z∈Icc (1:ℝ) 2, t+z*w^2 ∈ Icc 0 T) := by
  have small : w^3 ≤ w^2 := by nlinarith [mul_nonneg (sq_nonneg w) (show 0≤1-w by linarith)]
  constructor
  · intro k hk
    constructor
    · exact add_nonneg ht.1 (mul_nonneg hk.1 (by positivity))
    · nlinarith [mul_le_mul_of_nonneg_right hk.2 (by positivity : 0≤w^3),ht.2]
  · intro z hz
    constructor
    · exact add_nonneg ht.1 (mul_nonneg (by linarith [hz.1]) (sq_nonneg w))
    · nlinarith [mul_le_mul_of_nonneg_right hz.2 (sq_nonneg w),ht.2]

theorem front_second_exact (τ u : ℝ) :
    iteratedDeriv 2 (fun v => power τ (helix 0 v)) u = 2*(1-cos (u-τ)) := by
  have d (v : ℝ) : HasDerivAt (fun s => front (s-τ)) (2*((v-τ)-sin (v-τ))) v := by
    simpa [Function.comp_def] using (front_deriv (v-τ)).comp v ((hasDerivAt_id v).sub_const τ)
  have d' (v : ℝ) := (front_second (v-τ)).comp v ((hasDerivAt_id v).sub_const τ)
  simp_rw [helix_power_front]
  rw [iteratedDeriv_succ,iteratedDeriv_one,show deriv (fun v => front (v-τ)) =
    (fun v => 2*((v-τ)-sin (v-τ))) from funext (fun v => (d v).deriv)]
  simpa [Function.comp_def] using (d' u).deriv

theorem front_lower {u τ : ℝ} (small : |u-τ|≤1) :
    (1/2:ℝ)*(u-τ)^2 ≤ iteratedDeriv 2 (fun v => power τ (helix 0 v)) u := by
  rw [front_second_exact]
  have er := (abs_le.mp (curvature_error small)).1
  have hp := pow_le_pow_of_le_one (abs_nonneg (u-τ)) small (by decide : 2 ≤ 4)
  rw [sq_abs] at hp
  linarith [sq_nonneg (u-τ)]

theorem combine_errors {u τ T E h raw model : ℝ} (ht : |τ|≤T)
    (exactLower : (1/2:ℝ)*(u-τ)^2 ≤ model)
    (near : |u| ≤ 2*T → |raw-model|≤E*h^2)
    (away : |raw-model| ≤ (1/16:ℝ)*|u|^2) (Epos : 0≤E) :
    (1/4:ℝ)*(u-τ)^2-E*h^2 ≤ raw := by
  by_cases inside : |u| ≤ 2*T
  · nlinarith [(abs_le.mp (near inside)).1,sq_nonneg (u-τ)]
  · have tri := abs_add_le (u-τ) τ
    rw [sub_add_cancel] at tri
    have comp : |u| ≤ 2*|u-τ| := by linarith
    have q := mul_self_le_mul_self (abs_nonneg _) comp
    nlinarith [(abs_le.mp away).1,sq_abs u,sq_abs (u-τ),mul_nonneg Epos (sq_nonneg h)]

def neighborhood (γ : Fin 3 → ℝ → Space) (r : ℝ) : Set Space :=
  ⋃ i, γ i '' Ioo (-r) r

theorem compact_remainder {Γ : Set Space} [ChartedSpace ℝ Γ] (compact : IsCompact Γ)
    {γ : Fin 3 → ℝ → Space} {r : ℝ}
    (cont : ∀ i, Continuous (γ i)) (inj : ∀ i, InjOn (γ i) (Ioo (-r) r))
    (sites : ∀ i, MapsTo (γ i) (Ioo (-r) r) Γ) : IsCompact (Γ \ neighborhood γ r) := by
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp compact
  have ho : IsOpen ((↑) ⁻¹' neighborhood γ r : Set Γ) := by
    simp only [neighborhood,preimage_iUnion]
    exact isOpen_iUnion fun i => ExactFamilyArcOpenness.relative_open isOpen_Ioo
      (cont i).continuousOn (inj i) (sites i)
  have eq : Γ \ neighborhood γ r =
      (Subtype.val : Γ→Space) '' (((↑) ⁻¹' neighborhood γ r : Set Γ)ᶜ) := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      exact ⟨⟨x,hx⟩,hn,rfl⟩
    · rintro ⟨x,hn,rfl⟩
      exact ⟨x.property,hn⟩
  rw [eq]
  exact ho.isClosed_compl.isCompact.image continuous_subtype_val

theorem uniform_exterior {E : Set Space} (hc : IsCompact E) (strict : ∀ x∈E, 0<power 0 x) :
    ∃ m>0, ∀ᶠ t in 𝓝 (0:ℝ), ∀ x∈E, m≤power t x := by
  by_cases ne : E.Nonempty
  · let f (q : ℝ×Space) := power q.1 q.2
    have ct : Continuous f :=
      ((continuous_snd.sub (center_smooth.continuous.comp continuous_fst)).norm.pow 2).sub continuous_const
    obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ne (ct.comp (continuous_const.prodMk continuous_id)).continuousOn
    let m := power 0 x / 2
    have pos := strict x hx
    refine ⟨m,by dsimp [m]; linarith,?_⟩
    have sub : ({0} : Set ℝ) ×ˢ E ⊆ f ⁻¹' Ioi m := by
      rintro ⟨t,y⟩ ⟨(rfl : t=0),hy⟩
      change power 0 x/2 < power 0 y
      have hv : power 0 x ≤ power 0 y := hmin hy
      linarith
    obtain ⟨U,V,uo,_,zu,ev,inc⟩ :=
      generalized_tube_lemma isCompact_singleton hc (isOpen_Ioi.preimage ct) sub
    filter_upwards [uo.mem_nhds (singleton_subset_iff.mp zu)] with t ht
    intro y hy
    exact le_of_lt (show (t,y) ∈ f ⁻¹' Ioi m from inc ⟨ht,ev hy⟩)
  · exact ⟨1,zero_lt_one,Eventually.of_forall (fun _ x hx => (ne ⟨x,hx⟩).elim)⟩

end Crossings.AnalyticQuartetGeometry
