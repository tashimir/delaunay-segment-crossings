-- The deterministic phase intervals used in the lower bound for curves.
import Crossings.CurveQuartetGuards
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Crossings.CurvePhaseGrid

open Set Real

def count (scale ε : ℝ) (n : ℕ) : ℕ := ⌊scale*(n:ℝ)^(1-ε)⌋₊+1
def center (L : ℝ) (n j : ℕ) := (j:ℝ)*L/n
def guard (D L : ℝ) (n j : ℕ) := Icc (center L n j-D/n) (center L n j+D/n)
def plus (L : ℝ) (n j : ℕ) := Icc (center L n j) (center L n j+(1/4:ℝ)/n)
def minus (L : ℝ) (n j : ℕ) := Icc (center L n j+(3/2:ℝ)/n) (center L n j+(7/4:ℝ)/n)
def front (c₁ c₂ L : ℝ) (n j : ℕ) :=
  Icc (center L n j+c₁*(n:ℝ)^(-(2/3:ℝ))) (center L n j+c₂*(n:ℝ)^(-(2/3:ℝ)))

theorem size {S ε : ℝ} {n : ℕ} (hs : 0≤S) (he : 0≤ε) (hn : 1≤n) :
    S*(n:ℝ)^(1-ε) ≤ count S ε n ∧ (count S ε n:ℝ) ≤ (S+1)*n := by
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have nn : 0≤S*(n:ℝ)^(1-ε) := mul_nonneg hs (rpow_nonneg (by positivity) _)
  have le : (n:ℝ)^(1-ε) ≤ n := (rpow_le_rpow_of_exponent_le one (by linarith : 1-ε≤1)).trans_eq (rpow_one _)
  unfold count
  push_cast
  exact ⟨(Nat.lt_floor_add_one _).le,by nlinarith [Nat.floor_le nn,mul_le_mul_of_nonneg_left le hs]⟩

theorem center_in_range {T L ε : ℝ} {n : ℕ} (ht : 0<T) (hl : 0<L) (hn : 0<n)
    (j : Fin (count (T/(3*L)) ε n)) :
    center L n j.val ∈ Icc 0 (T*(n:ℝ)^(-ε)/3) := by
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  have hj : j.val ≤ ⌊T/(3*L)*(n:ℝ)^(1-ε)⌋₊ := Nat.le_of_lt_succ j.isLt
  have bound : (j.val:ℝ)≤T/(3*L)*(n:ℝ)^(1-ε) :=
    (by exact_mod_cast hj : (j.val:ℝ)≤(⌊T/(3*L)*(n:ℝ)^(1-ε)⌋₊:ℝ)).trans (Nat.floor_le (by positivity))
  rw [sub_eq_add_neg, rpow_add pos, rpow_one] at bound
  refine ⟨by unfold center; positivity,(div_le_iff₀ pos).mpr ?_⟩
  calc
    (j.val:ℝ)*L ≤ T/(3*L)*(n*(n:ℝ)^(-ε))*L := mul_le_mul_of_nonneg_right bound hl.le
    _ = T*(n:ℝ)^(-ε)/3*n := by field_simp

theorem separate {D L : ℝ} {n i j : ℕ} (hd : 0≤D) (hl : 2*D<L) (hn : 0<n) (ne : i≠j) :
    Disjoint (guard D L n i) (guard D L n j) := by
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  have one (u v : ℕ) (lt : u<v) : center L n u+D/n<center L n v-D/n := by
    have gap : (u:ℝ)+1 ≤ v := by exact_mod_cast lt
    unfold center
    rw [← add_div,← sub_div,div_lt_div_iff_of_pos_right pos]
    nlinarith [mul_le_mul_of_nonneg_right gap (show 0≤L by linarith)]
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact Set.disjoint_left.mpr fun x hx hy => (one i j lt).not_ge (hy.1.trans hx.2)
  · exact Set.disjoint_left.mpr fun x hx hy => (one j i gt).not_ge (hx.1.trans hy.2)

theorem rear_phases {L : ℝ} {n j : ℕ} {t u : ℝ} (hn : 0<n)
    (ht : t∈plus L n j) (hu : u∈minus L n j) :
    ∃ e∈Icc (1:ℝ) 2, u=t+e/n := by
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨t₀,t₁⟩ := ht
  obtain ⟨u₀,u₁⟩ := hu
  refine ⟨(u-t)*n,⟨?_,?_⟩,by field_simp; ring⟩
  · have : 1/(n:ℝ) ≤ u-t := by grind [div_eq_mul_inv,inv_pos.mpr pos]
    exact (div_le_iff₀ pos).mp this
  · have : u-t ≤ 2/(n:ℝ) := by grind [div_eq_mul_inv,inv_pos.mpr pos]
    exact (le_div_iff₀ pos).mp this

theorem front_phases {L c₁ c₂ c₃ c₄ : ℝ} (gap : c₁<c₂) (top : c₃≤c₄) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ j : ℕ, ∀ t∈plus L n j, ∀ f∈front c₂ c₃ L n j,
      f ∈ Icc (t+c₁*(n:ℝ)^(-(2/3:ℝ))) (t+c₄*(n:ℝ)^(-(2/3:ℝ))) := by
  have lim : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have d := lim.eventually_ge_atTop (1/(4*(c₂-c₁)))
  filter_upwards [d,Filter.eventually_ge_atTop 1] with n big hn
  intro j t ht f hf
  have p : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have v : 0<(n:ℝ)^(-(2/3:ℝ)) := Real.rpow_pos_of_pos p _
  have e : (n:ℝ)^(-(2/3:ℝ))*(n:ℝ)=(n:ℝ)^(1/3:ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add p]
    norm_num
  have bd : 1/(4:ℝ)/n ≤ (c₂-c₁)*(n:ℝ)^(-(2/3:ℝ)) := by
    apply (div_le_iff₀ p).mpr
    rw [mul_assoc,e]
    have h := (div_le_iff₀ (show 0<4*(c₂-c₁) by linarith)).mp big
    linarith
  obtain ⟨tlo,thi⟩ := ht
  obtain ⟨flo,fhi⟩ := hf
  exact ⟨by nlinarith,by nlinarith [mul_le_mul_of_nonneg_right top v.le]⟩

end Crossings.CurvePhaseGrid
