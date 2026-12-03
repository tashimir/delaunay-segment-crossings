-- Continuous leading coefficients of the exact physical contact powers.
import Crossings.HelicalAngularCharts

noncomputable section

namespace Crossings.HelixGlobal
open Real Filter Set CircleGeometry HelicalAngularCharts HelicalContact
open scoped Topology ContDiff Asymptotics

def rearIndex (p : Bool) : Fin 3 := if p then 1 else 2
def rearHeight (p : Bool) : ℝ := if p then √2 else -√2

theorem rear_height_sq (p : Bool) : (rearHeight p)^2=2 := by
  cases p <;> simp [rearHeight]

theorem helix_injective (i : Fin 3) : Function.Injective (helix i) := by
  intro t s h
  have eq := congrArg (fun (x : Space) => x 2) h
  change (base i).2+t = (base i).2+s at eq
  linarith

theorem helix_regular (i : Fin 3) (t : ℝ) : deriv (helix i) t ≠ 0 := by
  let z : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
  have h := z.hasFDerivAt.comp_hasDerivAt t
    (((helix_smooth i).differentiable (by simp) t).hasDerivAt)
  have h' : HasDerivAt (fun u : ℝ => (base i).2+u) (z (deriv (helix i) t)) t := h
  have one := h'.unique ((hasDerivAt_id t).const_add (base i).2)
  intro eq
  simp [eq] at one

theorem center_smooth : ContDiff ℝ ∞ center := by
  apply (contDiff_piLp 2).2
  intro j
  fin_cases j <;> simp [HelicalContact.center,screw] <;> fun_prop

theorem helix_power_front (t u : ℝ) : power t (helix 0 u)=front (u-t) :=
  front_power t u

theorem helix_power_rear (p : Bool) (t u : ℝ) :
    power t (helix (rearIndex p) u)=rear (rearHeight p) (u-t) := by
  cases p
  · exact rear_power (rear_height_sq false) t u
  · exact rear_power (rear_height_sq true) t u

private theorem rear_jet (z : ℝ) :
    (fun w : ℝ => rear z w - 2*w^2) =o[𝓝 0] (fun w : ℝ => w^2) := by
  have tc (w : ℝ) : taylorWithinEval Real.cos 2 univ 0 w = 1-w^2/2 := by
    rw [taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0]
    norm_num [taylor_within_zero_eval,iteratedDerivWithin_univ,Real.iteratedDeriv_add_one_cos,
      Real.iteratedDeriv_add_one_sin,smul_eq_mul,Nat.factorial]
    ring
  have ts (w : ℝ) : taylorWithinEval Real.sin 2 univ 0 w = w := by
    rw [taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0]
    norm_num [taylor_within_zero_eval,iteratedDerivWithin_univ,Real.iteratedDeriv_add_one_cos,
      Real.iteratedDeriv_add_one_sin,smul_eq_mul,Nat.factorial]
  have c := taylor_isLittleO_univ (x₀:=0) (n:=2) Real.contDiff_cos
  have s := taylor_isLittleO_univ (x₀:=0) (n:=2) Real.contDiff_sin
  simp only [tc,sub_zero] at c
  simp only [ts,sub_zero] at s
  convert! (c.const_mul_left (-2:ℝ)).add (s.const_mul_left (-2*z)) using 1
  ext w
  simp [rear]
  ring

def coeff (f : ℝ → ℝ) (a : ℝ) (k : ℕ) (w : ℝ) : ℝ :=
  a+(f w-a*w^k)/w^k

private theorem coeff_continuous {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ)
    {k : ℕ} (hk : k ≠ 0) (jet : (fun w : ℝ => f w - a*w^k) =o[𝓝 0] (fun w : ℝ => w^k)) :
    Continuous (coeff f a k) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w=0
  · subst w
    have lim := (tendsto_const_nhds (x:=a) (f:=𝓝 (0:ℝ))).add jet.tendsto_div_nhds_zero
    change Tendsto (fun w => a+(f w-a*w^k)/w^k) (𝓝 0) (𝓝 (coeff f a k 0))
    simpa [coeff,hk] using lim
  · exact continuousAt_const.add
      ((hf.continuousAt.sub (continuousAt_const.mul (continuousAt_id.pow k))).div
        (continuousAt_id.pow k) (pow_ne_zero _ hw))

private theorem coeff_factor {f : ℝ→ℝ} (zero : f 0=0) (a : ℝ) {k : ℕ} (hk : k ≠ 0) (w : ℝ) :
    f w = coeff f a k w * w^k := by
  by_cases h : w=0
  · simp [h,zero,hk]
  · unfold coeff
    field_simp
    ring

def frontCoeff := coeff front (1/12) 4
def rearCoeff (p : Bool) := coeff (rear (rearHeight p)) 2 2

theorem frontCoeff_continuous : Continuous frontCoeff := by
  apply coeff_continuous (by unfold front; fun_prop) _ (by decide)
  convert! front_jet using 1
  ext w
  ring

theorem rearCoeff_continuous (p : Bool) : Continuous (rearCoeff p) :=
  coeff_continuous (by unfold rear; fun_prop) _ (by decide) (rear_jet _)

theorem front_factor (w : ℝ) : front w = frontCoeff w*w^4 :=
  coeff_factor (by simp [front]) _ (by decide) w

theorem rear_factor (p : Bool) (w : ℝ) : rear (rearHeight p) w = rearCoeff p w*w^2 :=
  coeff_factor (by simp [rear]) _ (by decide) w

theorem coefficients_positive : ∀ᶠ w in 𝓝 (0:ℝ), 0<frontCoeff w ∧ ∀ p, 0<rearCoeff p w := by
  have f : 0<frontCoeff 0 := by norm_num [frontCoeff,coeff]
  have r (p) : 0<rearCoeff p 0 := by norm_num [rearCoeff,coeff]
  filter_upwards [frontCoeff_continuous.continuousAt (lt_mem_nhds f),
    (rearCoeff_continuous true).continuousAt (lt_mem_nhds (r true)),
    (rearCoeff_continuous false).continuousAt (lt_mem_nhds (r false))] with w hw h₁ h₂
  exact ⟨hw,fun p => by cases p <;> assumption⟩

end Crossings.HelixGlobal
