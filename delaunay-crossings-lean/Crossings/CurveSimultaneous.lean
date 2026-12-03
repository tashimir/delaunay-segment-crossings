-- A single high-probability event for all front windows and isolated rear pairs.
import Crossings.CurveGuardConcentration

noncomputable section
namespace Crossings.CurveSimultaneous

open Set MeasureTheory Real Crossings.Occupancy Crossings.CurveQuartetGuards
open Crossings.CurveGuardConcentration
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X] {n j : ℕ}

abbrev rearCount (P R G : Fin j → Set X) (x : Fin n → X) : ℝ :=
  ∑ i, (successful n (P i) (R i) (G i)).indicator (fun _ => (1:ℝ)) x

private theorem rear_measurable (P R G : Fin j → Set X)
    (meas : ∀ i, MeasurableSet (P i) ∧ MeasurableSet (R i) ∧ MeasurableSet (G i)) :
    Measurable (rearCount (n:=n) P R G) :=
  Finset.measurable_fun_sum _ (fun i _ =>
    measurable_const.indicator (successful_measurable n (meas i).1 (meas i).2.1 (meas i).2.2))

omit [MeasurableSpace X] in
private theorem unchanged {P R G : Set X} (pG : P⊆G) (rG : R⊆G) {x y : Fin n → X}
    (k : Fin n) (eq : ∀ i, i≠k → x i=y i) (hx : x k∉G) (hy : y k∉G) :
    x∈successful n P R G ↔ y∈successful n P R G := by
  have dir (a b : Fin n → X) (outsideA : a k∉G) (outsideB : b k∉G)
      (agree : ∀ i, i≠k → a i=b i) (ha : a∈successful n P R G) : b∈successful n P R G := by
    obtain ⟨p,hp⟩ := mem_iUnion.mp ha
    apply mem_iUnion.mpr
    refine ⟨p,?_⟩
    intro i _
    have hi := hp i (mem_univ i)
    by_cases hik : i=k
    · subst i
      dsimp [coordinate] at hi ⊢
      split_ifs at hi ⊢ <;> first | exact (outsideA (pG hi)).elim | exact (outsideA (rG hi)).elim | exact outsideB
    · rwa [← agree i hik]
  exact ⟨dir x y hx hy eq,dir y x hy hx (fun i hi => (eq i hi).symm)⟩

omit [MeasurableSpace X] in
theorem rear_differences (P R G : Fin j → Set X) (sep : Pairwise (Function.onFun Disjoint G))
    (contained : ∀ i, P i⊆G i ∧ R i⊆G i) : Differences (rearCount (n:=n) P R G) 2 := by
  classical
  intro k x y h
  let hits (p : X) := Finset.univ.filter (fun i => p∈G i)
  have small (p : X) : (hits p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi i' hi'
    by_contra ne
    exact Set.disjoint_left.mp (sep ne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2
  let T := hits (x k) ∪ hits (y k)
  let v (i : Fin j) (a : Fin n → X) := (successful n (P i) (R i) (G i)).indicator (fun _ => (1:ℝ)) a
  have one (i) : |v i x-v i y| ≤ 1 := by
    dsimp [v]; simp only [Set.indicator]; split_ifs <;> norm_num
  have vanish (i) (hi : i∉T) : v i x-v i y = 0 := by
    have m : x k∉G i ∧ y k∉G i := by simpa [T,hits] using hi
    have eq := unchanged (contained i).1 (contained i).2 k h m.1 m.2
    by_cases sy : y∈successful n (P i) (R i) (G i)
    · simp [v,sy,eq.mpr sy]
    · simp [v,sy,mt eq.mp sy]
  change |(∑ i, v i x)-(∑ i, v i y)|≤2
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |v i x-v i y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ T, |v i x-v i y| := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [vanish i hi]
    _ ≤ ∑ _i ∈ T, (1:ℝ) := Finset.sum_le_sum (fun i _ => one i)
    _ ≤ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_union_le (hits (x k)) (hits (y k))).trans
        (Nat.add_le_add (small (x k)) (small (y k)))

omit [MeasurableSpace X] in
private theorem rear_abs (P R G : Fin j → Set X) (x : Fin n → X) : |rearCount P R G x| ≤ j := by
  classical
  let w := fun i => (successful n (P i) (R i) (G i)).indicator (fun _ => (1:ℝ)) x
  change |∑ i, w i| ≤ j
  calc
    _ ≤ ∑ i, |w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin j, (1:ℝ) := Finset.sum_le_sum (fun i _ => by dsimp [w]; simp [Set.indicator]; split_ifs <;> norm_num)
    _ = _ := by simp

theorem rear_lower_tail (μ : Measure X) [IsProbabilityMeasure μ] (hn : 2 ≤ n)
    (P R G : Fin j → Set X) (separate : Pairwise (Function.onFun Disjoint G))
    (meas : ∀ i, MeasurableSet (P i) ∧ MeasurableSet (R i) ∧ MeasurableSet (G i))
    (sep : ∀ i, Disjoint (P i) (R i) ∧ P i ⊆ G i ∧ R i ⊆ G i)
    {a A : ℝ} (ha : 0≤a) (small : 2*A ≤ n)
    (masses : ∀ i, a/n ≤ μ.real (P i) ∧ a/n ≤ μ.real (R i) ∧ μ.real (G i) ≤ A/n)
    {q : ℝ} (hq : 0≤q) (mean : 2*q ≤ j*(a^2/2*exp (-2*A))) (scale : q ≤ 4*n) :
    (sampleLaw μ n).real {x | rearCount P R G x ≤ q} ≤ exp (-q^2/(16*n)) := by
  let law := sampleLaw μ n
  let t := q/(8*n)
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have ht : 0≤t := by positivity
  have ts : t*2≤1 := by dsimp [t]; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
  have em : j*(a^2/2*exp (-2*A)) ≤ ∫ x, rearCount P R G x ∂law := by
    unfold rearCount
    rw [integral_finsetSum _ (fun i _ => (integrable_const 1).indicator
      (successful_measurable n (meas i).1 (meas i).2.1 (meas i).2.2))]
    calc
      _ = ∑ _i : Fin j, (a^2/2*exp (-2*A)) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        rw [integral_indicator_const _ (successful_measurable n (meas i).1 (meas i).2.1 (meas i).2.2)]
        simpa [law,smul_eq_mul] using uniform_success μ hn (meas i).1 (meas i).2.1 (meas i).2.2
          (sep i).1 (sep i).2.1 (sep i).2.2 ha (masses i).1 (masses i).2.1 (masses i).2.2 small)
  have b := lower_tail μ (n:=n) (rearCount P R G) (rear_measurable P R G meas) (t:=t) (u:=q) (rear_abs _ _ _)
    (rear_differences P R G separate (fun i => (sep i).2)) ht ts
  refine b.trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ -t*q+n*(t*2)^2 := by
      apply add_le_add_left
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht)
      linarith [mean.trans em]
    _ = _ := by dsimp [t]; field_simp; ring

theorem simultaneous_event (μ : Measure X) [IsProbabilityMeasure μ] (hn : 2 ≤ n)
    (P R G W : Fin j → Set X) (separate : Pairwise (Function.onFun Disjoint G))
    (meas : ∀ i, MeasurableSet (P i) ∧ MeasurableSet (R i) ∧ MeasurableSet (G i) ∧ MeasurableSet (W i))
    (sep : ∀ i, Disjoint (P i) (R i) ∧ P i ⊆ G i ∧ R i ⊆ G i)
    {a A t q : ℝ} (ha : 0≤a) (small : 2*A ≤ n)
    (masses : ∀ i, a/n ≤ μ.real (P i) ∧ a/n ≤ μ.real (R i) ∧ μ.real (G i) ≤ A/n ∧
      2*t ≤ (1-exp (-1))*n*μ.real (W i))
    (hq : 0≤q) (mean : 2*q ≤ j*(a^2/2*exp (-2*A))) (scale : q ≤ 4*n) :
    ∃ good : Set (Fin n → X), MeasurableSet good ∧
      (sampleLaw μ n).real goodᶜ ≤ exp (-q^2/(16*n))+j*exp (-t) ∧
      ∀ x∈good, q<rearCount P R G x ∧ ∀ i, t<countIn (W i) x := by
  let rear := {x : Fin n → X | rearCount P R G x ≤ q}
  let front := fun i => {x : Fin n → X | countIn (W i) x ≤ t}
  let law := sampleLaw μ n
  have mr : MeasurableSet rear := measurableSet_le
    (rear_measurable P R G (fun i => ⟨(meas i).1,(meas i).2.1,(meas i).2.2.1⟩)) measurable_const
  have mf (i) : MeasurableSet (front i) := measurableSet_le
    (Finset.measurable_fun_sum _ (fun k _ =>
        (measurable_const.indicator (meas i).2.2.2).comp (measurable_pi_apply k))) measurable_const
  refine ⟨(rear ∪ ⋃ i, front i)ᶜ,(mr.union (MeasurableSet.iUnion mf)).compl,?_,?_⟩
  · rw [compl_compl]
    calc
      _ ≤ law.real rear + law.real (⋃ i, front i) := measureReal_union_le _ _
      _ ≤ exp (-q^2/(16*n)) + ∑ i, law.real (front i) := add_le_add
        (rear_lower_tail μ hn P R G separate (fun i => ⟨(meas i).1,(meas i).2.1,(meas i).2.2.1⟩)
          sep ha small (fun i => ⟨(masses i).1,(masses i).2.1,(masses i).2.2.1⟩) hq mean scale)
        (measureReal_iUnion_fintype_le front)
      _ ≤ exp (-q^2/(16*n)) + ∑ _i : Fin j, exp (-t) := by
        gcongr with i
        exact front_lower_tail μ (meas i).2.2.2 (masses i).2.2.2
      _ = _ := by simp
  · intro x hx
    simp only [mem_compl_iff,mem_union,mem_iUnion,not_or,not_exists,rear,front,mem_ofPred_eq,not_le] at hx
    exact hx

end Crossings.CurveSimultaneous
