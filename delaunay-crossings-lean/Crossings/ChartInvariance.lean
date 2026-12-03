-- Coordinate invariance of ordinary contacts.
import Crossings.OrdinaryLocus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

open Set Filter
open scoped Topology

noncomputable section

namespace Crossings.ChartInvariance

open OrdinaryPower OrdinaryLocus

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem hessian_comp_apply {f : D → ℝ} {τ : E → D} {x : E}
    (hf : ContDiffAt ℝ 2 f (τ x)) (ht : ContDiffAt ℝ 2 τ x) (u v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ τ)) x u v =
      fderiv ℝ f (τ x) (fderiv ℝ (fderiv ℝ τ) x u v) +
      fderiv ℝ (fderiv ℝ f) (τ x) (fderiv ℝ τ x u) (fderiv ℝ τ x v) := by
  have hnear : fderiv ℝ (f ∘ τ) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (τ y)).comp (fderiv ℝ τ y)) := by
    filter_upwards [ht.eventually (by norm_num),
      ht.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hy hfy
    exact fderiv_comp y (hfy.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have dsf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have dst := ((ht.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have chain := (dsf.comp x (ht.differentiableAt (by norm_num)).hasFDerivAt).clm_comp dst
  simp only [Function.comp_apply] at chain
  rw [hnear.fderiv_eq, chain.fderiv]
  rfl

theorem hessian_comp_at_critical {f : D → ℝ} {τ : E → D} {x : E}
    (hf : ContDiffAt ℝ 2 f (τ x)) (ht : ContDiffAt ℝ 2 τ x) (h0 : fderiv ℝ f (τ x) = 0)
    (u v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ τ)) x u v =
      fderiv ℝ (fderiv ℝ f) (τ x) (fderiv ℝ τ x u) (fderiv ℝ τ x v) := by
  simp [hessian_comp_apply hf ht, h0]

private theorem positive_units_iff (B : E →L[ℝ] (E →L[ℝ] ℝ)) :
    (∀ u : E, ‖u‖ = 1 → 0 < B u u) ↔ ∀ u : E, u ≠ 0 → 0 < B u u := by
  constructor
  · intro h u hu
    have hp := h _ (norm_smul_inv_norm (𝕜 := ℝ) hu)
    simp only [map_smul, smul_apply, smul_eq_mul] at hp
    by_contra! hn
    have hi := inv_nonneg.mpr (norm_nonneg u)
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos hi (mul_nonpos_of_nonneg_of_nonpos hi hn))
  · intro h u hu
    exact h u (fun hz => by simp [hz] at hu)

theorem positive_curvature_comp_iff {f : D → ℝ} {τ : E → D} {x : E}
    (hf : ContDiffAt ℝ 2 f (τ x)) (ht : ContDiffAt ℝ 2 τ x) (h0 : fderiv ℝ f (τ x) = 0)
    (hi : (fderiv ℝ τ x).IsInvertible) :
    (∀ u : E, ‖u‖ = 1 → 0 < curvature (f ∘ τ) x u) ↔
      ∀ v : D, ‖v‖ = 1 → 0 < curvature f (τ x) v := by
  unfold curvature
  rw [positive_units_iff, positive_units_iff]
  constructor
  · intro h v hv
    obtain ⟨u,hu⟩ := hi.surjective v
    have hne : u ≠ 0 := fun hzero => hv (by simpa [hzero] using hu.symm)
    simpa [hessian_comp_at_critical hf ht h0, hu] using h u hne
  · intro h u hu
    rw [hessian_comp_at_critical hf ht h0]
    exact h _ (fun hz => hu (hi.injective (by simpa using hz)))

theorem fibre_curvature {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : A × E → ℝ} {b : A} {x : E} (hf : ContDiffAt ℝ 2 f (b,x)) (u : E) :
    curvature (fun y => f (b,y)) x u = curvature f (b,x) (0,u) := by
  let τ (y : E) := (b,y)
  have ht : ContDiffAt ℝ 2 τ x := contDiffAt_const.prodMk contDiffAt_id
  have hd : fderiv ℝ τ = fun _ => ContinuousLinearMap.inr ℝ A E :=
    funext fun y => (hasFDerivAt_prodMk_right (𝕜 := ℝ) b y).fderiv
  have chain := hessian_comp_apply (τ := τ) hf ht u u
  rw [hd] at chain
  simpa [curvature, τ, Function.comp_def] using chain

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem chart_power_transition {φ : D → F} {ψ : E → F} {τ : E → D} {x : E} (b : F × ℝ)
    (hφ : ContDiffAt ℝ 2 φ (τ x)) (hψ : ContDiffAt ℝ 2 ψ x) (ht : ContDiffAt ℝ 2 τ x)
    (hi : (fderiv ℝ τ x).IsInvertible) (he : ψ =ᶠ[𝓝 x] φ ∘ τ)
    (hmin : IsLocalMin (fun y => chartPower φ (b,y)) (τ x)) :
    (∀ u : E, ‖u‖ = 1 → 0 < curvature (chartPower ψ) (b,x) (0,u)) ↔
      ∀ u : D, ‖u‖ = 1 → 0 < curvature (chartPower φ) (b,τ x) (0,u) := by
  let g (y : D) := chartPower φ (b,y)
  let h (y : E) := chartPower ψ (b,y)
  have hg := chartPower_contDiffAt b (τ x) hφ
  have hh := chartPower_contDiffAt b x hψ
  have hgs : ContDiffAt ℝ 2 g (τ x) := hg.comp (τ x) (contDiffAt_const.prodMk contDiffAt_id)
  have heq : h =ᶠ[𝓝 x] g ∘ τ := by
    filter_upwards [he] with y hy
    simp only [Function.comp_apply] at hy ⊢
    simp [h,g,chartPower,hy]
  have HH : fderiv ℝ (fderiv ℝ h) x = fderiv ℝ (fderiv ℝ (g ∘ τ)) x :=
    (heq.fderiv (𝕜 := ℝ)).fderiv_eq
  simp_rw [← fibre_curvature hh, ← fibre_curvature hg]
  change (∀ u : E, ‖u‖ = 1 → 0 < curvature h x u) ↔ ∀ u : D, ‖u‖ = 1 → 0 < curvature g (τ x) u
  unfold curvature
  rw [HH]
  exact positive_curvature_comp_iff hgs ht hmin.fderiv_eq_zero hi

theorem chartOrdinary_iff_on_overlap {V : Set F}
    (a : OpenPartialHomeomorph D V) (e : OpenPartialHomeomorph E V) (p : V) (b : F × ℝ)
    (ha : p ∈ a.target) (he : p ∈ e.target)
    (hφ : ContDiffAt ℝ 2 (fun y => (a y : F)) (a.symm p))
    (hψ : ContDiffAt ℝ 2 (fun y => (e y : F)) (e.symm p))
    (ht : ContDiffAt ℝ 2 (fun y => a.symm (e y)) (e.symm p))
    (hi : (fderiv ℝ (fun y => a.symm (e y)) (e.symm p)).IsInvertible)
    (hball : SupportSlopes.IsSupport V SphereSupport.height (SphereSupport.powerPlane b.1 (b.2^2)))
    (hp : (p : F) ∈ FiniteContacts.ballContacts V b) :
    ChartOrdinary e b p ↔ ChartOrdinary a b p := by
  let τ (y : E) := a.symm (e y)
  let φ (y : D) : F := a y
  let ψ (y : E) : F := e y
  have hpoint : τ (e.symm p) = a.symm p := congrArg a.symm (e.right_inv he)
  have htarget : ∀ᶠ y in 𝓝 (e.symm p), e y ∈ a.target :=
    (e.continuousAt (e.map_target he)).preimage_mem_nhds
      (a.open_target.mem_nhds (by simpa [e.right_inv he] using ha))
  have hchange : ψ =ᶠ[𝓝 (e.symm p)] φ ∘ τ :=
    htarget.mono fun y hy => (congrArg Subtype.val (a.right_inv hy)).symm
  have h0 : chartPower φ (b,a.symm p) = 0 := by
    simpa [chartPower,φ,a.right_inv ha] using (FiniteContacts.mem_ballContacts.mp hp).2
  have hm : IsLocalMin (fun y => chartPower φ (b,y)) (a.symm p) := by
    change ∀ᶠ y in 𝓝 (a.symm p), chartPower φ (b,a.symm p) ≤ chartPower φ (b,y)
    rw [h0]
    apply Eventually.of_forall
    intro y
    change 0 ≤ ‖(a y : F) - b.1‖^2 - b.2^2
    rw [← SphereSupport.gap_eq_power]
    exact sub_nonneg.mpr (hball _ (a y).2)
  have cov := chart_power_transition (φ := φ) (ψ := ψ) (τ := τ) (x := e.symm p) b
    (hpoint ▸ hφ) hψ ht hi hchange (hpoint ▸ hm)
  simpa only [ChartOrdinary, he, ha, true_and, hpoint, φ, ψ] using cov

end Crossings.ChartInvariance
