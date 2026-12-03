-- The same witness patch has both the desired tangent displacement and a uniform lower bound for its probability.
import Crossings.ChartWitness
import Crossings.ChartMass

noncomputable section

namespace Crossings.SignedPatchMass

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.ChartMass Crossings.ChartWitness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]

local notation "δ" => Module.finrank ℝ E
local notation "H" => μH[(δ : ℝ)]

theorem uniform_signed_patch {V : Set F} (c : PatchChart E V) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ c.parametrization.source)
    (hφ : ContDiffOn ℝ 1 (fun x => (c.parametrization x : F)) c.parametrization.source)
    (hinj : ∀ x ∈ K, Function.Injective (fderiv ℝ (fun y => (c.parametrization y : F)) x))
    (hpos : 0 < (H : Measure V).real univ) {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m) :
    ∃ a > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ z ∈ K,
      ∀ e ∈ (fderiv ℝ (fun y => (c.parametrization y : F)) z).range, ‖e‖ = 1 →
      ∀ t ∈ Ioc (0:ℝ) t₀, ∃ W : Set V, IsOpen W ∧
        (∀ y ∈ W, ‖(y:F) - ((c.parametrization z:F) + t • e)‖ ≤ ε*t) ∧
        ∀ (μ : Measure V) (M : ℝ), BoundedDensity δ μ m M → a*t^δ ≤ μ.real W := by
  obtain ⟨α,hα,t₀,ht₀,hp⟩ := intrinsic_shifted_patch c.parametrization.open_source hφ hK hKU hinj hε
  let B := max 1 (c.inverseConstant : ℝ)
  let total := (H : Measure V).real univ
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let a := m * (α^δ * unitMass E) / (B^δ * total)
  have ha : 0 < a := div_pos (mul_pos hm (mul_pos (pow_pos hα _) unitMass_pos))
    (mul_pos (pow_pos hB _) hpos)
  refine ⟨a,ha,t₀,ht₀,?_⟩
  intro z hz e he hen t ht
  obtain ⟨v,_,hv⟩ := hp z hz e he hen
  let W := c.parametrization '' ball (z+t • v) (α*t)
  have hfit : ball (z+t • v) (α*t) ⊆ c.parametrization.source :=
    fun y hy => (hv t ht y (ball_subset_closedBall hy)).1
  have hW : IsOpen W := c.parametrization.isOpen_image_of_subset_source isOpen_ball hfit
  refine ⟨W,hW,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hv t ht y (ball_subset_closedBall hy)).2
  · intro μ M hlaw
    have hbound := (coordinate_patch_mass c _ (mul_pos hα ht.1) hfit).2.2.1
    have hg : (α*t)^δ * unitMass E ≤ B^δ * (H : Measure V).real W :=
      hbound.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ c.inverseConstant.coe_nonneg (le_max_right 1 _) _) measureReal_nonneg)
    apply le_trans _ (hlaw W hW.measurableSet).1
    change (m * (α^δ * unitMass E) / (B^δ * total)) * t^δ ≤ m * ((H : Measure V).real W / total)
    have eqn : m * (α^δ * unitMass E) / (B^δ * total) * t^δ =
        m * (((α*t)^δ * unitMass E / B^δ) / total) := by rw [mul_pow]; ring
    rw [eqn]
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (pow_pos hB _)).mpr (by linarith only [hg, mul_comm (B^δ) ((H : Measure V).real W)])) hpos.le

end Crossings.SignedPatchMass
