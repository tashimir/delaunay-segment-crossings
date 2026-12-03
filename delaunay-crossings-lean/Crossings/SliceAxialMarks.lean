-- Axially separated marks and their uniform probability of occupancy.
import Crossings.SliceSegmentCover
import Crossings.Occupancy

noncomputable section

namespace Crossings.SliceAxialMarks

open Set MeasureTheory Crossings.Occupancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem marks (x : E →ₗ[ℝ] ℝ) (a b : E) {w : ℝ} (hw : 0<w) :
    ∃ (k : ℕ) (q : Fin k → E), (1:ℝ) ≤ k ∧ |x b-x a|/w ≤ k ∧
      (∀ i, q i∈segment ℝ a b) ∧ ∀ i j, i≠j → w≤|x (q i)-x (q j)| := by
  let L := |x b-x a|/w
  let k := ⌊L⌋₊+1
  by_cases h : x b = x a
  · refine ⟨1,fun _ => a,by norm_num,by simp [h],fun _ => left_mem_segment ℝ _ _,?_⟩
    intro i j hn; exact (hn (Subsingleton.elim _ _)).elim
  have hL : 0<L := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) hw
  let q (i : Fin k) := AffineMap.lineMap a b (i.val/L)
  have floor := Nat.floor_le hL.le
  refine ⟨k,q,by exact_mod_cast (show 1 ≤ k from Nat.succ_le_succ (Nat.zero_le _)),?_,?_,?_⟩
  · exact (Nat.lt_floor_add_one L).le.trans_eq (by simp [k])
  · intro i
    apply lineMap_mem_segment
    exact ⟨div_nonneg (Nat.cast_nonneg _) hL.le,(div_le_one hL).mpr
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)).trans floor)⟩
  · intro i j hij
    have coord (i : Fin k) : x (q i) = x a + (i.val/L)*(x b-x a) := by
      simp [q,AffineMap.lineMap_apply_module,map_add,map_smul]; ring
    rw [coord,coord,show x a+i.val/L*(x b-x a)-(x a+j.val/L*(x b-x a)) =
      (((i.val:ℝ)-j.val)/L)*(x b-x a) by ring,abs_mul,abs_div,abs_of_pos hL]
    have delta : 1 ≤ |(i.val:ℝ)-j.val| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with lo|hi
      · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr lo.le))]
        exact_mod_cast (show (1:ℤ) ≤ -((i.val:ℤ)-j.val) by omega)
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.le))]
        exact_mod_cast (show (1:ℤ) ≤ (i.val:ℤ)-j.val by omega)
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    have len : w*L=|x b-x a| := by dsimp [L]; field_simp
    rw [len]
    exact le_mul_of_one_le_left (abs_nonneg _) delta

variable {X : Type*} [MeasurableSpace X]

theorem occupation_scale {c : ℝ} (hc : 0<c) (J : ℕ) :
    ∃ m > (0:ℝ), ∀ (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ), 0<n →
      ∀ P : Finset (Set X), P.card≤J → (∀ A∈P, MeasurableSet A ∧ c*(m/n)≤ν.real A) →
      ∃ B : Set (Fin n→X), MeasurableSet B ∧ 1/2 ≤ (sampleLaw ν n).real B ∧
        ∀ ω∈B, ∀ A∈P, ∃ i, ω i∈A := by
  classical
  let m := (2*J+1)/c
  have hm : 0<m := by dsimp [m]; positivity
  refine ⟨m,hm,?_⟩
  intro ν _ n hn P hJ masses
  let f : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (by simp)).symm
  let T (i : Fin P.card) := (f i).val
  let bad := ⋃ i, missed n (T i)
  have hbad : MeasurableSet bad := MeasurableSet.iUnion fun i =>
    MeasurableSet.univ_pi (fun _ => (masses _ (f i).property).1.compl)
  have up := any_miss_probability_le ν (n:=n) T (fun i => (masses _ (f i).property).1)
    (fun i => (masses _ (f i).property).2)
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have ex : -(n:ℝ)*(c*(m/n))= -(2*J+1) := by dsimp [m]; field_simp
  rw [ex,Real.exp_neg] at up
  have expBound : 2*(J:ℝ) ≤ Real.exp (2*J+1) := by linarith [Real.add_one_le_exp (2*J+1)]
  have ub : (sampleLaw ν n).real bad ≤ 1/2 := up.trans (by
    rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [(show (P.card:ℝ)≤J by exact_mod_cast hJ)])
  refine ⟨badᶜ,hbad.compl,?_,?_⟩
  · rw [probReal_compl_eq_one_sub hbad]; linarith
  · intro ω hω A hA
    by_contra! no
    apply hω
    apply mem_iUnion.mpr
    refine ⟨f.symm ⟨A,hA⟩,?_⟩
    intro j _
    simpa [T] using no j

end Crossings.SliceAxialMarks
