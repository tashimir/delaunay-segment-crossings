-- Cubic-root tail and almost-sure consequence at both guard-grid scales.
import Crossings.CurveSimultaneousQuartets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

noncomputable section
namespace Crossings.CurveSimultaneousRates

open Set Filter MeasureTheory Asymptotics Real
open scoped Topology BigOperators ENNReal

private theorem polynomial_absorbed (k K : ℝ) (hK : 0≤K) {c : ℝ} (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^k ≤ exp (c*(n:ℝ)^(1/3:ℝ)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have h := ((isLittleO_rpow_exp_pos_mul_atTop (3*k) hc).comp_tendsto ht).bound
    (by positivity : 0<(K+1)⁻¹)
  filter_upwards [h] with n hn
  have p : 0≤(n:ℝ) := by positivity
  change ‖((n:ℝ)^(1/3:ℝ))^(3*k)‖ ≤ (K+1)⁻¹*‖exp (c*(n:ℝ)^(1/3:ℝ))‖ at hn
  rw [← rpow_mul p,show (1/3:ℝ)*(3*k)=k by ring,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg p _),
      Real.norm_eq_abs,abs_of_pos (exp_pos _),← div_eq_inv_mul] at hn
  have h' := (le_div_iff₀ (by linarith : 0<K+1)).mp hn
  nlinarith [rpow_nonneg p k]

theorem failure_rate {ε b t K : ℝ} (he : ε≤1/3) (hb : 0<b) (ht : 0<t) (hK : 0≤K) :
    ∃ c>0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ)≤K*n →
      exp (-(b*(n:ℝ)^(1-ε))^2/(16*n))+j*exp (-t*(n:ℝ)^(1/3:ℝ)) ≤
      exp (-c*(n:ℝ)^(1/3:ℝ)) := by
  let c := min (b^2/16) t / 2
  have hc : 0<c := by dsimp [c]; positivity
  have cp : 2*c≤b^2/16 := by dsimp [c]; linarith [min_le_left (b^2/16) t]
  have ct : 2*c≤t := by dsimp [c]; linarith [min_le_right (b^2/16) t]
  refine ⟨c,hc,?_⟩
  filter_upwards [polynomial_absorbed 1 (1+K) (by linarith) hc,eventually_ge_atTop 1] with n hab hn
  intro j hj
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ)<n := by linarith
  let N := (n:ℝ)^(1/3:ℝ)
  have pn : 0≤N := by positivity
  have low : 2*c*N ≤ (b*(n:ℝ)^(1-ε))^2/(16*n) := calc
    _ ≤ (b^2/16)*(n:ℝ)^((1-ε)*2-1) := mul_le_mul cp
      (rpow_le_rpow_of_exponent_le one (by linarith)) pn (by positivity)
    _ = _ := by
      rw [rpow_sub pos, rpow_mul pos.le, rpow_one]
      norm_num
      ring
  have p := exp_pos (-(2*c)*N)
  have eqN := (show 1+(j:ℝ)≤exp (c*N) by
    rw [rpow_one] at hab
    exact (by nlinarith : 1+(j:ℝ)≤(1+K)*n).trans hab)
  calc
    _ ≤ exp (-(2*c)*N)+(j:ℝ)*exp (-(2*c)*N) := by
      apply add_le_add
      · apply exp_le_exp.mpr; rw [neg_div]; linarith
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ct pn])
    _ = (1+(j:ℝ))*exp (-(2*c)*N) := by ring
    _ ≤ exp (c*N)*exp (-(2*c)*N) := mul_le_mul_of_nonneg_right eqN p.le
    _ = _ := by rw [← exp_add]; congr 1; dsimp [N]; ring

theorem fan_rate {ε b t : ℝ} (hb : 0<b) (ht : 0<t) :
    ∀ᶠ n : ℕ in atTop, (b*t/2)*(n:ℝ)^(4/3-ε) ≤
      (b*(n:ℝ)^(1-ε))*(t*(n:ℝ)^(1/3:ℝ)-1) := by
  have htend : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (2/t),eventually_ge_atTop 1] with n hn hn1
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h := (div_le_iff₀ ht).mp hn
  rw [show 4/3-ε=(1-ε)+(1/3:ℝ) by ring,rpow_add hp]
  calc
    _ = (b*(n:ℝ)^(1-ε))*(t*(n:ℝ)^(1/3:ℝ)/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem stretched_summable {c : ℝ} (hc : 0<c) :
    Summable (fun n : ℕ => exp (-c*(n:ℝ)^(1/3:ℝ))) := by
  let u := fun n : ℕ => 1/((n:ℝ)+1)
  have htel : Summable (fun n => u n-u (n+1)) :=
    summable_of_sum_range_le (c:=1) (fun n => by
      dsimp [u]; push_cast; have := (one_div_le_one_div_of_le (by positivity : 0<(n:ℝ)+1)
        (by linarith : (n:ℝ)+1≤n+1+1)); linarith) (fun n => by
      rw [Finset.sum_range_sub']; dsimp [u]; simp; positivity)
  apply htel.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [polynomial_absorbed 2 6 (by norm_num) hc,eventually_ge_atTop 1] with n hn hn1
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have den : ((n:ℝ)+1)*(n+1+1) ≤6*(n:ℝ)^2 := by
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hh : ((n:ℝ)+1)*(n+1+1) ≤ exp (c*(n:ℝ)^(1/3:ℝ)) :=
    den.trans (by simpa using hn)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),neg_mul,exp_neg]
  dsimp [u]; push_cast
  calc
    _ ≤ 1/(((n:ℝ)+1)*(n+1+1)) := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hh
    _ = _ := by field_simp; ring

theorem eventually_almost_sure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (bad : ℕ → Set Ω) {c : ℝ} (hc : 0<c)
    (tail : ∀ᶠ n : ℕ in atTop, μ.real (bad n) ≤ exp (-c*(n:ℝ)^(1/3:ℝ))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω∉bad n := by
  apply ae_eventually_notMem
  have summ : Summable (fun n => μ.real (bad n)) := (stretched_summable hc).of_norm_bounded_eventually (by
    rw [Nat.cofinite_eq_atTop]
    simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] using tail)
  have h := (ENNReal.tsum_coe_ne_top_iff_summable_coe (f:=fun n => (μ (bad n)).toNNReal)).mpr summ
  simpa only [ENNReal.coe_toNNReal (measure_ne_top _ _)] using h

theorem prefix_law {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun f : ℕ → X => fun i : Fin n => f i)
      (Measure.infinitePi (fun _ : ℕ => μ)) (Crossings.Occupancy.sampleLaw μ n) := by
  let S := Finset.range n
  let e : Fin n ≃ S :=
    ⟨fun i => ⟨i,Finset.mem_range.mpr i.isLt⟩,fun j => ⟨j,Finset.mem_range.mp j.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have p : MeasurePreserving S.restrict (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.pi (fun _ : S => μ)) := ⟨Measurable.of_eval (fun i => measurable_pi_apply (i:ℕ)),Measure.infinitePi_map_restrict _⟩
  exact (measurePreserving_piCongrLeft (fun _ : Fin n => μ) e.symm).comp p

theorem along_sequence {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (bad : (n : ℕ) → Set (Fin n → X)) {c : ℝ} (hc : 0<c)
    (tail : ∀ᶠ n : ℕ in atTop, (Crossings.Occupancy.sampleLaw μ n).real (bad n)
      ≤ exp (-c*(n:ℝ)^(1/3:ℝ))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
      (fun i : Fin n => ω i) ∉ bad n := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  apply eventually_almost_sure ν (fun n => (fun ω : ℕ → X => fun i : Fin n => ω i) ⁻¹' bad n) hc
  filter_upwards [tail] with n hn
  exact (ENNReal.toReal_mono (measure_ne_top _ _) ((prefix_law μ n).measure_preimage_le _)).trans hn

open Crossings.CurveSimultaneousQuartets Crossings.Occupancy

structure GuardGrid (X : Type*) (n : ℕ) where
  count : ℕ
  plus : Fin count → Set X
  minus : Fin count → Set X
  guard : Fin count → Set X
  front : Fin count → Set X
  phase : (Fin n → X) → Fin n → ℝ

def GuardGrid.Valid {X : Type*} [MeasurableSpace X] {n : ℕ} (B : GuardGrid X n)
    (μ : Measure X) [IsProbabilityMeasure μ] (cells : (Fin n → X) → Finset (Finset (Fin n)))
    (a A t : ℝ) : Prop :=
  Pairwise (Function.onFun Disjoint B.guard) ∧
  (∀ i, MeasurableSet (B.plus i) ∧ MeasurableSet (B.minus i) ∧ MeasurableSet (B.guard i) ∧
    MeasurableSet (B.front i)) ∧
  (∀ i, Disjoint (B.plus i) (B.minus i) ∧ B.plus i⊆B.guard i ∧ B.minus i⊆B.guard i) ∧
  (∀ i k, Disjoint (B.front i) (B.guard k)) ∧
  (∀ i, a/n≤μ.real (B.plus i) ∧ a/n≤μ.real (B.minus i) ∧ μ.real (B.guard i)≤A/n ∧
    2*t*(n:ℝ)^(1/3:ℝ)≤(1-exp (-1))*n*μ.real (B.front i)) ∧
  (∀ᵐ x ∂sampleLaw μ n, (∀ i, {v | x v∈B.front i}.InjOn (B.phase x)) ∧
    Realizes x B.plus B.minus B.guard B.front (B.phase x) (cells x))

theorem grid_conclusion {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (cells : (n : ℕ) → (Fin n → X) → Finset (Finset (Fin n)))
    {ε J K a A t : ℝ} (he₀ : 0≤ε) (he : ε≤1/3) (hJ : 0<J) (hK : 0≤K) (ha : 0<a) (ht : 0<t)
    (grids : ∀ᶠ n : ℕ in atTop, ∃ B : GuardGrid X n, J*(n:ℝ)^(1-ε) ≤ B.count ∧
      (B.count:ℝ)≤K*n ∧ B.Valid μ (cells n) a A t) :
    ∃ L>0, ∃ c>0,
      (∀ᶠ n : ℕ in atTop, (sampleLaw μ n).real {x | ((cells n x).card:ℝ) < L*(n:ℝ)^(4/3-ε)} ≤
        exp (-c*(n:ℝ)^(1/3:ℝ))) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
        L*(n:ℝ)^(4/3-ε) ≤ ((cells n (fun i : Fin n => ω i)).card:ℝ)) := by
  let d := a^2/2*exp (-2*A)
  let b := min 1 (J*d/2)
  have hd : 0<d := by dsimp [d]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  let L := b*t/2
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨c,hc,hc'⟩ := failure_rate he hb ht hK
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  let bad := fun n : ℕ => {x | ((cells n x).card:ℝ)<L*(n:ℝ)^(4/3-ε)}
  have tail : ∀ᶠ n : ℕ in atTop, (sampleLaw μ n).real (bad n) ≤ exp (-c*(n:ℝ)^(1/3:ℝ)) := by
    filter_upwards [grids,hc',fan_rate (ε:=ε) hb ht,eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*A),
      lim.eventually_ge_atTop (1/t)] with n gg rate fan hn hA hT
    obtain ⟨B,lower,upper,separate,meas,sep,disjoint,masses,physical⟩ := gg
    have one : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
    let q := b*(n:ℝ)^(1-ε)
    let T := t*(n:ℝ)^(1/3:ℝ)
    have m : 2*q ≤ B.count*(a^2/2*exp (-2*A)) := calc
      _ ≤ (J*d)*(n:ℝ)^(1-ε) := by
        dsimp [q]; have hh : 2*b ≤ J*d := by dsimp [b]; linarith [min_le_right (1:ℝ) (J*d/2)]
        nlinarith [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (by positivity : 0≤(n:ℝ)) (1-ε))]
      _ ≤ _ := by change J*d*(n:ℝ)^(1-ε) ≤ B.count*d; nlinarith only [mul_le_mul_of_nonneg_right lower hd.le]
    have scale : q≤4*n := calc
      _ ≤ 1*(n:ℝ)^(1:ℝ) := mul_le_mul (min_le_left ..)
        (rpow_le_rpow_of_exponent_le one (by linarith)) (by positivity) (by positivity)
      _ ≤ _ := by rw [rpow_one]; linarith
    have nt : 1≤T := by dsimp [T]; linarith [(div_le_iff₀ ht).mp hT]
    have base := high_probability μ hn B.plus B.minus B.guard B.front separate meas sep disjoint ha.le
      hA (fun i => ⟨(masses i).1,(masses i).2.1,(masses i).2.2.1,
        by dsimp [T]; linarith only [(masses i).2.2.2]⟩)
      (show 0≤q by positivity) nt m scale B.phase (cells n) physical
    apply le_trans (measureReal_mono (fun x hx => lt_of_lt_of_le hx fan) (measure_ne_top _ _))
    exact base.trans (by simpa only [q,T,neg_mul] using rate B.count upper)
  refine ⟨L,hL,c,hc,tail,?_⟩
  simpa only [bad,mem_ofPred_eq,not_lt] using along_sequence μ bad hc tail

theorem expectation_from_cells {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (cells : (n : ℕ) → (Fin n → X) → Finset (Finset (Fin n)))
    (visits : (n : ℕ) → (Fin n → X) → ℝ) {p L c : ℝ} (hL : 0<L) (hc : 0<c)
    (meas : ∀ n, Measurable (visits n)) (int : ∀ n, Integrable (visits n) (sampleLaw μ n))
    (dom : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂sampleLaw μ n, ((cells n x).card:ℝ) ≤ visits n x)
    (tail : ∀ᶠ n : ℕ in atTop, (sampleLaw μ n).real {x | ((cells n x).card:ℝ)<L*(n:ℝ)^p} ≤
        exp (-c*(n:ℝ)^(1/3:ℝ))) :
    ∀ η : ℝ, 0<η → ∀ᶠ n : ℕ in atTop, (L-η)*(n:ℝ)^p ≤ ∫ x, visits n x ∂sampleLaw μ n := by
  intro η hη
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have sm : ∀ᶠ n : ℕ in atTop, exp (-c*(n:ℝ)^(1/3:ℝ)) ≤ η/L := by
    filter_upwards [lim.eventually_ge_atTop (Real.log (L/η)/c)] with n hn
    rw [neg_mul,exp_neg]
    have h := (div_le_iff₀ hc).mp hn
    have hh : L/η ≤ exp (c*(n:ℝ)^(1/3:ℝ)) := by
      rw [← Real.exp_log (by positivity : 0<L/η)]
      apply exp_le_exp.mpr
      linarith
    rw [← one_div, div_le_div_iff₀ (exp_pos _) hL]
    linarith [(div_le_iff₀ hη).mp hh]
  filter_upwards [sm,tail,dom] with n smn tn dn
  let ν := sampleLaw μ n
  let y := L*(n:ℝ)^p
  let S := {x | y≤visits n x}
  have sub : Sᶜ ≤ᵐ[ν] {x | ((cells n x).card:ℝ)<L*(n:ℝ)^p} := by
    filter_upwards [dn] with x h
    intro bad
    exact lt_of_le_of_lt h (lt_of_not_ge bad)
  have pbad := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans (tn.trans smn)
  have hprob : 1-η/L ≤ ν.real S := by
    change ν.real Sᶜ ≤ η/L at pbad
    rw [probReal_compl_eq_one_sub (measurableSet_le measurable_const (meas n))] at pbad
    linarith
  have pos : 0≤ᵐ[ν] visits n := by
    filter_upwards [dn] with x h
    exact (Nat.cast_nonneg _).trans h
  calc
    _ = y*(1-η/L) := by dsimp [y]; field_simp
    _ ≤ y*ν.real S := mul_le_mul_of_nonneg_left hprob (by dsimp [y]; positivity)
    _ ≤ _ := mul_meas_ge_le_integral_of_nonneg pos (int n) y

end Crossings.CurveSimultaneousRates
