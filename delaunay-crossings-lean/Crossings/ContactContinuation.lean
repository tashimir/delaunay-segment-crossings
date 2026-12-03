-- Continuation of an ordinary critical point as the ball parameters vary.
import Crossings.OrdinaryPower
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open Filter Set
open scoped Topology

noncomputable section

namespace Crossings.ContactContinuation

open OrdinaryPower

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def restrictToFibre : ((A × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E (A × E) ℝ).flip (ContinuousLinearMap.inr ℝ A E)

def fibreDifferential (f : A × E → ℝ) (w : A × E) : E →L[ℝ] ℝ :=
  restrictToFibre (fderiv ℝ f w)

theorem fibreDifferential_eq_fderiv {f : A × E → ℝ} {w : A × E}
    (hf : DifferentiableAt ℝ f w) :
    fibreDifferential f w = fderiv ℝ (fun x => f (w.1,x)) w.2 :=
  (hf.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)).fderiv.symm

private theorem critical_equation_smooth {f : A × E → ℝ} {w : A × E}
    (hf : ContDiffAt ℝ 2 f w) : ContDiffAt ℝ 1 (fibreDifferential f) w :=
  (restrictToFibre (A := A) (E := E)).contDiff.contDiffAt.comp w
    (hf.fderiv_right (m := 1) (by norm_num))

private theorem critical_equation_derivative {f : A × E → ℝ} {w : A × E}
    (hf : ContDiffAt ℝ 2 f w) :
    fderiv ℝ (fibreDifferential f) w =
      (restrictToFibre (A := A) (E := E)).comp (fderiv ℝ (fderiv ℝ f) w) :=
  ((restrictToFibre (A := A) (E := E)).hasFDerivAt.comp w
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv

variable [FiniteDimensional ℝ E]

private theorem vertical_hessian_invertible {f : A × E → ℝ} {w : A × E}
    (hf : ContDiffAt ℝ 2 f w)
    (hord : ∀ u : E, ‖u‖ = 1 → 0 < curvature f w (0,u)) :
    (fderiv ℝ (fibreDifferential f) w ∘L ContinuousLinearMap.inr ℝ A E).IsInvertible := by
  let H := fderiv ℝ (fibreDifferential f) w ∘L ContinuousLinearMap.inr ℝ A E
  have heval (u : E) : (H u) u = curvature f w (0,u) := by
    dsimp only [H]
    rw [critical_equation_derivative hf]
    rfl
  have hinj : Function.Injective H := by
    apply (injective_iff_map_eq_zero H).mpr
    intro u hu
    by_contra hne
    let v := ‖u‖⁻¹ • u
    have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hne
    have hvH : H v = 0 := by simp [v, hu]
    have := hord v hv
    rw [← heval, hvH] at this
    simp at this
  let e : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  let : FiniteDimensional ℝ (E →L[ℝ] ℝ) := e.finiteDimensional
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Module.finrank_linearMap_self ℝ ℝ E).symm.trans e.finrank_eq
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := H.toLinearMap) hdim).mp hinj
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv, rfl⟩

theorem continue_critical_point [CompleteSpace A] (f : A × E → ℝ) (b₀ : A) (x₀ : E)
    (hf : ContDiffAt ℝ 2 f (b₀,x₀))
    (hmin : IsLocalMin (fun x => f (b₀,x)) x₀)
    (hord : ∀ u : E, ‖u‖ = 1 → 0 < curvature f (b₀,x₀) (0,u)) :
    ∃ z : A → E, z b₀ = x₀ ∧ ContDiffAt ℝ 1 z b₀ ∧
      (∀ᶠ b in 𝓝 b₀, fibreDifferential f (b,z b) = 0) ∧
      ∀ᶠ w in 𝓝 (b₀,x₀), fibreDifferential f w = 0 ↔ z w.1 = w.2 := by
  have hd := critical_equation_smooth hf
  have hi := vertical_hessian_invertible hf hord
  have hzero : fibreDifferential f (b₀,x₀) = 0 := by
    rw [fibreDifferential_eq_fderiv (hf.differentiableAt (by norm_num))]
    exact hmin.fderiv_eq_zero
  refine ⟨hd.implicitFunction one_ne_zero hi, hd.implicitFunction_apply_self one_ne_zero hi,
    hd.contDiffAt_implicitFunction one_ne_zero hi, ?_, ?_⟩
  · simpa only [hzero] using hd.eventually_apply_implicitFunction one_ne_zero hi
  · simpa only [hzero] using hd.eventually_apply_eq_iff_implicitFunction one_ne_zero hi

private theorem eventually_positive_hessian {f : A × E → ℝ} {w₀ : A × E}
    (hf : ContDiffAt ℝ 2 f w₀)
    (hord : ∀ u : E, ‖u‖ = 1 → 0 < curvature f w₀ (0,u)) :
    ∀ᶠ w in 𝓝 w₀, ∀ u : E, ‖u‖ = 1 → 0 < curvature f w (0,u) := by
  let S := Metric.sphere (0 : E) 1
  let v (a : S × (A × E)) : A × E := (0, a.1.val)
  have hv : Continuous v := continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)
  let G : Set (S × (A × E)) := {a | 0 < curvature f a.2 (v a)}
  have good : G ∈ 𝓝ˢ ((univ : Set S) ×ˢ {w₀}) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨s,w⟩ ⟨_, hw⟩
    obtain rfl : w = w₀ := hw
    have hh : ContinuousAt (fun a : S × (A × E) => fderiv ℝ (fderiv ℝ f) a.2) (s,w) :=
      ContinuousAt.comp (f := Prod.snd) (x := (s,w))
        (((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
          (by norm_num)).continuousAt) continuous_snd.continuousAt
    exact ((hh.clm_apply hv.continuousAt).clm_apply hv.continuousAt).preimage_mem_nhds
      (Ioi_mem_nhds (hord s (mem_sphere_zero_iff_norm.mp s.2)))
  rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at good
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp good
  filter_upwards [hV] with w hw
  intro u hu
  let s : S := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  exact hUV (a := (s,w)) ⟨mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hU s (mem_univ s)),hw⟩

theorem continue_ordinary_minimum [ProperSpace A] (f : A × E → ℝ) (b₀ : A) (x₀ : E)
    (hf : ContDiffAt ℝ 2 f (b₀,x₀))
    (hmin : IsLocalMin (fun x => f (b₀,x)) x₀)
    (hord : ∀ u : E, ‖u‖ = 1 → 0 < curvature f (b₀,x₀) (0,u)) :
    ∃ z : A → E, z b₀ = x₀ ∧ ContDiffAt ℝ 1 z b₀ ∧
      (∀ᶠ w in 𝓝 (b₀,x₀), fibreDifferential f w = 0 ↔ z w.1 = w.2) ∧
      ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ b in 𝓝 b₀,
        IsLocalMin (fun x => f (b,x)) (z b) ∧ ∀ x : E, ‖x-z b‖ < r →
          f (b,z b) + c * ‖x-z b‖^2 ≤ f (b,x) ∧ f (b,x) ≤ f (b,z b) + C * ‖x-z b‖^2 := by
  obtain ⟨z, hz₀, hzs, hzcrit, hzunique⟩ := continue_critical_point f b₀ x₀ hf hmin hord
  refine ⟨z, hz₀, hzs, hzunique, ?_⟩
  have hgraph : Tendsto (fun b => (b,z b)) (𝓝 b₀) (𝓝 (b₀,x₀)) := by
    simpa [hz₀] using (continuousAt_id.prodMk hzs.continuousAt).tendsto
  let good : Set A := {b | ContinuousAt z b ∧ ContDiffAt ℝ 2 f (b,z b) ∧
    fibreDifferential f (b,z b) = 0 ∧ ∀ u : E, ‖u‖ = 1 → 0 < curvature f (b,z b) (0,u)}
  have hgood : good ∈ 𝓝 b₀ := by
    filter_upwards [hzs.eventually (by norm_num), hgraph.eventually (hf.eventually (by norm_num)),
      hzcrit, hgraph.eventually (eventually_positive_hessian hf hord)] with b h1 h2 h3 h4
    exact ⟨h1.continuousAt, h2, h3, h4⟩
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hgood
  let K := Metric.closedBall b₀ ε
  have hK (b : K) := hball b.2
  have hzK : Continuous (fun b : K => z b.val) := continuous_iff_continuousAt.mpr
    (fun b => (hK b).1.comp continuous_subtype_val.continuousAt)
  obtain ⟨r,hr,c,hc,C,hC,hquad⟩ := compact_chart_critical f (fun b : K => b.val)
    (fun b : K => z b.val) continuous_subtype_val hzK (fun b => (hK b).2.1)
    (fun b u => DFunLike.congr_fun (hK b).2.2.1 u) (fun b => (hK b).2.2.2)
  refine ⟨r,hr,c,hc,C,hC, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds b₀ hε] with b hb
  have quad := hquad (⟨b,hb⟩ : K)
  refine ⟨?_, quad⟩
  change ∀ᶠ x in 𝓝 (z b), f (b,z b) ≤ f (b,x)
  filter_upwards [Metric.ball_mem_nhds (z b) hr] with x hx
  have hl := (quad x (by simpa [Metric.mem_ball, dist_eq_norm] using hx)).1
  exact (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))).trans hl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem continue_graph_power (φ : E → F) {U : Set E} (hu : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) (π : F →L[ℝ] E) (k : E)
    (hπ : ∀ x ∈ U, π (φ x) = x + k) (b₀ : F × ℝ) (x₀ : E) (hx₀ : x₀ ∈ U)
    (hmin : IsLocalMin (fun x => chartPower φ (b₀,x)) x₀)
    (hord : ∀ u : E, ‖u‖ = 1 → 0 < curvature (chartPower φ) (b₀,x₀) (0,u)) :
    ∃ z : (F × ℝ) → E, z b₀ = x₀ ∧ ContDiffAt ℝ 1 z b₀ ∧
      (∀ᶠ w in 𝓝 (b₀,x₀), IsLocalMin (fun x => chartPower φ (w.1,x)) w.2 ↔ z w.1 = w.2) ∧
      ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ b in 𝓝 b₀,
        z b ∈ U ∧ IsLocalMin (fun x => chartPower φ (b,x)) (z b) ∧
        ∀ x ∈ U, ‖φ x - φ (z b)‖ < r →
          chartPower φ (b,z b) + c * ‖φ x - φ (z b)‖^2 ≤ chartPower φ (b,x) ∧
          chartPower φ (b,x) ≤ chartPower φ (b,z b) + C * ‖φ x - φ (z b)‖^2 := by
  let f := chartPower φ
  have hf : ContDiffAt ℝ 2 f (b₀,x₀) := chartPower_contDiffAt b₀ x₀
    (hφ.contDiffAt (hu.mem_nhds hx₀))
  obtain ⟨z, hz₀, hzs, huniq, _, _, _, _, _, _, hmins⟩ :=
    continue_ordinary_minimum f b₀ x₀ hf hmin hord
  have hlocal : ∀ᶠ b in 𝓝 b₀, IsLocalMin (fun x => f (b,x)) (z b) := hmins.mono fun _ hb => hb.1
  have hgraph : Tendsto (fun b => (b,z b)) (𝓝 b₀) (𝓝 (b₀,x₀)) := by
    simpa [hz₀] using (continuousAt_id.prodMk hzs.continuousAt).tendsto
  refine ⟨z,hz₀,hzs, ?_, ?_⟩
  · have hfst : Tendsto Prod.fst (𝓝 (b₀,x₀)) (𝓝 b₀) := continuous_fst.continuousAt
    filter_upwards [huniq, hf.eventually (by norm_num), hfst.eventually hlocal] with w hw hs hm
    constructor
    · intro h
      apply hw.mp
      rw [fibreDifferential_eq_fderiv (hs.differentiableAt (by norm_num))]
      exact h.fderiv_eq_zero
    · intro h
      simpa only [← h] using hm
  · let good : Set (F × ℝ) := {b | ContinuousAt z b ∧ z b ∈ U ∧
      IsLocalMin (fun x => f (b,x)) (z b) ∧ ∀ u : E, ‖u‖ = 1 → 0 < curvature f (b,z b) (0,u)}
    have hzu : ∀ᶠ b in 𝓝 b₀, z b ∈ U :=
      hzs.continuousAt.preimage_mem_nhds (hu.mem_nhds (hz₀ ▸ hx₀))
    have hgood : good ∈ 𝓝 b₀ := by
      filter_upwards [hzs.eventually (by norm_num), hzu, hlocal,
        hgraph.eventually (eventually_positive_hessian hf hord)] with b hs hU hm ho
      exact ⟨hs.continuousAt,hU,hm,ho⟩
    obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hgood
    let K := Metric.closedBall b₀ ε
    have hK (b : K) := hball b.2
    have hzK : Continuous (fun b : K => z b.val) := continuous_iff_continuousAt.mpr
      (fun b => (hK b).1.comp continuous_subtype_val.continuousAt)
    obtain ⟨r,hr,c,hc,C,hC,hq⟩ := ordinary_graph_power φ hu hφ π k hπ (fun b : K => b.val)
      (fun b : K => z b.val) continuous_subtype_val hzK (fun b => (hK b).2.1)
      (fun b => (hK b).2.2.1) (fun b => (hK b).2.2.2)
    refine ⟨r,hr,c,hc,C,hC, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds b₀ hε] with b hb
    exact ⟨(hball hb).2.1,(hball hb).2.2.1,hq (⟨b,hb⟩ : K)⟩

end Crossings.ContactContinuation
