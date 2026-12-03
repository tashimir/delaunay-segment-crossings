-- The probability that an ordered rear pair is isolated in a guard.
import Crossings.Occupancy
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

noncomputable section

namespace Crossings.CurveQuartetGuards

open Set MeasureTheory Crossings.Occupancy
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X]

abbrev Pair (n : ℕ) := ↥((Finset.univ : Finset (Fin n)).offDiag)

def coordinate {n : ℕ} (P R G : Set X) (p : Pair n) (i : Fin n) : Set X :=
  if i = p.val.1 then P else if i = p.val.2 then R else Gᶜ

def assigned {n : ℕ} (P R G : Set X) (p : Pair n) : Set (Fin n → X) :=
  univ.pi (coordinate P R G p)

def successful (n : ℕ) (P R G : Set X) : Set (Fin n → X) :=
  ⋃ p : Pair n, assigned P R G p

private theorem ne_pair {n : ℕ} (p : Pair n) : p.val.1 ≠ p.val.2 :=
  (Finset.mem_offDiag.mp p.property).2.2

private theorem assigned_measurable {n : ℕ} {P R G : Set X} (p : Pair n)
    (hP : MeasurableSet P) (hR : MeasurableSet R) (hG : MeasurableSet G) :
    MeasurableSet (assigned P R G p) := by
  apply (measurableSet_pi Set.countable_univ).mpr
  left
  intro i _
  unfold coordinate
  split_ifs <;> first | exact hP | exact hR | exact hG.compl

theorem successful_measurable (n : ℕ) {P R G : Set X}
    (hP : MeasurableSet P) (hR : MeasurableSet R) (hG : MeasurableSet G) :
    MeasurableSet (successful n P R G) :=
  MeasurableSet.iUnion (fun p => assigned_measurable p hP hR hG)

omit [MeasurableSpace X] in
private theorem assigned_disjoint {n : ℕ} {P R G : Set X}
    (disj : Disjoint P R) (pG : P ⊆ G) (rG : R ⊆ G) :
    Pairwise (Function.onFun Disjoint (assigned (n:=n) P R G)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hp hq
  have force (s : Pair n) (h : x ∈ assigned P R G s) (i : Fin n) :
      (x i ∈ P ↔ i = s.val.1) ∧ (x i ∈ R ↔ i = s.val.2) := by
    have at_i := h i (mem_univ i)
    by_cases hp' : i = s.val.1
    · subst i
      have hit : x s.val.1 ∈ P := by simpa [coordinate] using at_i
      exact ⟨⟨fun _ => rfl,fun _ => hit⟩,⟨fun hr => (Set.disjoint_left.mp disj hit hr).elim,
        fun h => (ne_pair s h).elim⟩⟩
    · by_cases hr' : i = s.val.2
      · subst i
        have hit : x s.val.2 ∈ R := by simpa [coordinate,(ne_pair s).symm] using at_i
        exact ⟨⟨fun hp₀ => (Set.disjoint_left.mp disj hp₀ hit).elim,fun h => (hp' h).elim⟩,
          ⟨fun _ => rfl,fun _ => hit⟩⟩
      · have ng : x i ∉ G := by simpa [coordinate,hp',hr'] using at_i
        exact ⟨⟨fun t => (ng (pG t)).elim,fun t => (hp' t).elim⟩,
          ⟨fun t => (ng (rG t)).elim,fun t => (hr' t).elim⟩⟩
  have eq₁ := (force q hq p.val.1).1.mp ((force p hp p.val.1).1.mpr rfl)
  have eq₂ := (force q hq p.val.2).2.mp ((force p hp p.val.2).2.mpr rfl)
  exact hpq (Subtype.ext (Prod.ext eq₁ eq₂))

private theorem assigned_probability (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (p : Pair n) {P R G : Set X} (hG : MeasurableSet G) :
    (sampleLaw μ n).real (assigned P R G p) =
      μ.real P * μ.real R * (1-μ.real G)^(n-2) := by
  classical
  let i := p.val.1
  let j := p.val.2
  let U : Finset (Fin n) := Finset.univ
  let w := fun k => μ.real (coordinate P R G p k)
  have hi : i ∈ U := Finset.mem_univ _
  have hj : j ∈ U.erase i := Finset.mem_erase.mpr ⟨(ne_pair p).symm,Finset.mem_univ _⟩
  have hw : (sampleLaw μ n).real (assigned P R G p) = ∏ k ∈ U, w k := by
    simp [sampleLaw,assigned,measureReal_def,Measure.pi_pi,U,w,ENNReal.toReal_prod]
  have wi : w i = μ.real P := by simp [w,coordinate,i]
  have wj : w j = μ.real R := by simp [w,coordinate,j,(ne_pair p).symm]
  have hrest : ∏ k ∈ (U.erase i).erase j, w k =
      ∏ _k ∈ (U.erase i).erase j, (1-μ.real G) := by
    apply Finset.prod_congr rfl
    intro k hk
    obtain ⟨hkj,hki,_⟩ := show k ≠ j ∧ k ≠ i ∧ k ∈ U from by simpa only [Finset.mem_erase] using hk
    simp [w,coordinate,show k ≠ p.val.1 from hki,show k ≠ p.val.2 from hkj,probReal_compl_eq_one_sub hG]
  rw [hw, ← Finset.mul_prod_erase U w hi, ← Finset.mul_prod_erase (U.erase i) w hj,
    wi,wj,hrest,Finset.prod_const,Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi]
  simp [U,Nat.sub_sub,mul_assoc]

theorem success_probability (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ)
    {P R G : Set X} (hP : MeasurableSet P) (hR : MeasurableSet R) (hG : MeasurableSet G)
    (disj : Disjoint P R) (pG : P ⊆ G) (rG : R ⊆ G) :
    (sampleLaw μ n).real (successful n P R G) =
      ((n*(n-1):ℕ):ℝ)*μ.real P*μ.real R*(1-μ.real G)^(n-2) := by
  unfold successful
  rw [measureReal_iUnion_fintype (assigned_disjoint disj pG rG)
    (fun p => assigned_measurable p hP hR hG)]
  simp_rw [assigned_probability μ _ hG]
  have card : Fintype.card (Pair n) = n*(n-1) := by
    rw [Fintype.card_coe,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,Nat.mul_sub,Nat.mul_one]
  simp only [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
  ring

theorem uniform_success (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {P R G : Set X} (hP : MeasurableSet P) (hR : MeasurableSet R) (hG : MeasurableSet G)
    (disj : Disjoint P R) (pG : P ⊆ G) (rG : R ⊆ G) {a A : ℝ} (ha : 0 ≤ a)
    (leftMass : a/(n:ℝ) ≤ μ.real P) (rightMass : a/(n:ℝ) ≤ μ.real R)
    (guardMass : μ.real G ≤ A/(n:ℝ)) (small : 2*A ≤ n) :
    a^2/2*Real.exp (-2*A) ≤ (sampleLaw μ n).real (successful n P R G) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have ng := (le_div_iff₀ hnp).mp guardMass
  have hp := (div_le_iff₀ hnp).mp leftMass
  have hr := (div_le_iff₀ hnp).mp rightMass
  have gn : 0 ≤ μ.real G := measureReal_nonneg
  have gh : μ.real G ≤ 1/2 := le_of_not_gt (fun h => by
    nlinarith [mul_lt_mul_of_pos_right h hnp])
  have single : Real.exp (-(2*μ.real G)) ≤ 1-μ.real G := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have m := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*μ.real G))
      (by linarith : 0 ≤ 1-μ.real G)
    nlinarith [mul_nonneg gn (show 0 ≤ 1-2*μ.real G by linarith)]
  have exponent : ((n-2:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
  have avoid : Real.exp (-2*A) ≤ (1-μ.real G)^(n-2) := calc
    _ ≤ Real.exp ((n-2:ℕ)*(-(2*μ.real G))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right exponent gn]
    _ = Real.exp (-(2*μ.real G))^(n-2) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le single _
  have pair : a^2 ≤ (μ.real P*n)*(μ.real R*n) := by
    simpa [pow_two] using mul_le_mul hp hr ha (mul_nonneg measureReal_nonneg hnp.le)
  have hpR : 0 ≤ μ.real P * μ.real R := mul_nonneg measureReal_nonneg measureReal_nonneg
  have major := mul_le_mul_of_nonneg_right (show (n:ℝ)^2/2 ≤ n*(n-1) by
    nlinarith [mul_nonneg hnp.le (show 0 ≤ (n:ℝ)-2 by linarith)]) hpR
  rw [success_probability μ n hP hR hG disj pG rG,Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_one]
  apply mul_le_mul _ avoid (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg hnp.le (by linarith)) measureReal_nonneg) measureReal_nonneg)
  nlinarith only [major,pair]

omit [MeasurableSpace X] in
private theorem negative_weight (R : Set X) (x : X) :
    Real.exp (-R.indicator (fun _ => (1:ℝ)) x) =
      1+R.indicator (fun _ => Real.exp (-1)-1) x := by
  classical
  by_cases hx : x ∈ R <;> simp [hx]

theorem front_lower_tail (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
    {R : Set X} (hR : MeasurableSet R) {t : ℝ}
    (hmass : 2*t ≤ (1-Real.exp (-1))*n*μ.real R) :
    (sampleLaw μ n).real {x | countIn R x ≤ t} ≤ Real.exp (-t) := by
  let w := fun x : X => 1+R.indicator (fun _ => Real.exp (-1)-1) x
  let f := fun x : Fin n → X => Real.exp (-countIn R x)
  have hw (x : Fin n → X) : f x = ∏ i, w (x i) := by
    simp [f,w,countIn,← Finset.sum_neg_distrib,Real.exp_sum,negative_weight]
  have hi : Integrable w μ := (integrable_const _).add ((integrable_const _).indicator hR)
  have hf : Integrable f (sampleLaw μ n) := by
    simpa only [funext hw] using (Integrable.fintype_prod (fun _ : Fin n => hi))
  have mass : ∫ x, f x ∂sampleLaw μ n = (1+μ.real R*(Real.exp (-1)-1))^n := by
    simp_rw [hw]
    rw [integral_fintype_prod_eq_pow (ι:=Fin n) (μ:=μ) w]
    dsimp only [w]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hR), integral_const,
      integral_indicator_const _ hR]
    simp [smul_eq_mul]
  have hprob : μ.real R ≤ 1 := by
    have eq := probReal_compl_eq_one_sub (μ:=μ) hR
    linarith [show 0 ≤ μ.real Rᶜ from measureReal_nonneg]
  have hnn : 0 ≤ 1+μ.real R*(Real.exp (-1)-1) := by
    nlinarith [mul_nonneg (show 0 ≤ μ.real R from measureReal_nonneg) (Real.exp_pos (-1)).le]
  have hexp : ∫ x, f x ∂sampleLaw μ n ≤ Real.exp ((n:ℝ)*(μ.real R*(Real.exp (-1)-1))) := by
    rw [mass, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hnn (by linarith [Real.add_one_le_exp (μ.real R*(Real.exp (-1)-1))]) _
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=sampleLaw μ n)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos (-countIn R x)).le) hf (Real.exp (-t))
  apply le_of_mul_le_mul_left (a:=Real.exp (-t)) _ (Real.exp_pos _)
  calc
    _ ≤ Real.exp (-t)*(sampleLaw μ n).real {x | Real.exp (-t) ≤ f x} := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact measureReal_mono (fun x hx => Real.exp_le_exp.mpr (neg_le_neg hx)) (measure_ne_top _ _)
    _ ≤ ∫ x, f x ∂sampleLaw μ n := mark
    _ ≤ _ := hexp.trans (by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith)

theorem expected_fans (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {j : ℕ} (P R G W : Fin j → Set X)
    (meas : ∀ i, MeasurableSet (P i) ∧ MeasurableSet (R i) ∧
      MeasurableSet (G i) ∧ MeasurableSet (W i))
    (sep : ∀ i, Disjoint (P i) (R i) ∧ P i ⊆ G i ∧ R i ⊆ G i)
    {a A t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) (small : 2*A ≤ n)
    (masses : ∀ i, a/n ≤ μ.real (P i) ∧ a/n ≤ μ.real (R i) ∧ μ.real (G i) ≤ A/n ∧
      2*t ≤ (1-Real.exp (-1))*n*μ.real (W i))
    (visits : (Fin n → X) → ℝ) (int : Integrable visits (sampleLaw μ n))
    (charge : ∀ x, ∑ i, (successful n (P i) (R i) (G i)).indicator
      (fun y => max 0 (countIn (W i) y-1)) x ≤ visits x) :
    (j:ℝ)*((a^2/2*Real.exp (-2*A)-Real.exp (-t))*(t-1)) ≤
      ∫ x, visits x ∂sampleLaw μ n := by
  classical
  let law := sampleLaw μ n
  let S := fun i => successful n (P i) (R i) (G i)
  let bad := fun i => {x : Fin n → X | countIn (W i) x ≤ t}
  let joint := fun i => S i \ bad i
  have measurable (i) : MeasurableSet (joint i) := by
    have mCount : Measurable (fun x : Fin n → X => countIn (W i) x) :=
      Finset.measurable_fun_sum _ fun k _ =>
        (measurable_const.indicator (meas i).2.2.2).comp (measurable_pi_apply k)
    exact (successful_measurable n (meas i).1 (meas i).2.1 (meas i).2.2.1).diff
      (measurableSet_le mCount measurable_const)
  have prob (i) : a^2/2*Real.exp (-2*A)-Real.exp (-t) ≤ law.real (joint i) := by
    have h := uniform_success μ hn (meas i).1 (meas i).2.1 (meas i).2.2.1
      (sep i).1 (sep i).2.1 (sep i).2.2 ha (masses i).1 (masses i).2.1
      (masses i).2.2.1 small
    have b := front_lower_tail μ (meas i).2.2.2 (masses i).2.2.2
    have diff := le_measureReal_sdiff (μ:=law) (s₁:=S i) (s₂:=bad i) (measure_ne_top _ _)
    exact (sub_le_sub h b).trans diff
  let Y := fun i => (joint i).indicator (fun _ => t-1)
  have iY (i) : Integrable (Y i) law := (integrable_const _).indicator (measurable i)
  have point (x) : ∑ i, Y i x ≤ visits x := by
    apply le_trans _ (charge x)
    apply Finset.sum_le_sum
    intro i _
    by_cases hx : x ∈ joint i
    · have hyes : x ∈ S i := hx.1
      have hno : x ∉ bad i := hx.2
      have many : t < countIn (W i) x := lt_of_not_ge hno
      change (joint i).indicator _ x ≤ (S i).indicator _ x
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hyes]
      exact (sub_le_sub_right many.le 1).trans (le_max_right ..)
    · change (joint i).indicator _ x ≤ (S i).indicator _ x
      rw [Set.indicator_of_notMem hx]
      by_cases yes : x ∈ S i
      · rw [Set.indicator_of_mem yes]; exact le_max_left ..
      · rw [Set.indicator_of_notMem yes]
  calc
    _ = ∑ _i : Fin j, (a^2/2*Real.exp (-2*A)-Real.exp (-t))*(t-1) := by simp
    _ ≤ ∑ i, law.real (joint i)*(t-1) := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (prob i) (sub_nonneg.mpr ht))
    _ = ∑ i, ∫ x, Y i x ∂law := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [Y]
      rw [integral_indicator_const _ (measurable i),smul_eq_mul]
    _ = ∫ x, ∑ i, Y i x ∂law := (integral_finsetSum _ (fun i _ => iY i)).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ (fun i _ => iY i)) int point

end Crossings.CurveQuartetGuards
