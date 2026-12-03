-- Uniform one-variable Taylor bounds with a compact parameter for the moving sphere.
import Crossings.CurveQuarticTaylor

noncomputable section
namespace Crossings.AnalyticBandTaylor
open Set Filter Metric CurveQuarticTaylor
open scoped ContDiff Topology

private theorem iterated_add (a b : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a+b) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

theorem uniform_bound {F : ℝ × ℝ → ℝ} {M : ℕ} (smooth : ContDiff ℝ ∞ F)
    (jets : ∀ t : ℝ, ∀ j ≤ M, spatialJet j F (t,0) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ M, ∀ t u : ℝ, |t| ≤ 1 → |u| ≤ 1 →
      |spatialJet j F (t,u)| ≤ C * |u|^(M+1-j) := by
  let K := Icc (-1:ℝ) 1
  have compact : IsCompact (K ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  have origin : (0:ℝ) ∈ K := ⟨by norm_num, by norm_num⟩
  have cts : Continuous (spatialJet (M+1) F) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (spatialJet_smooth smooth.contDiffAt _).continuousAt
  obtain ⟨p,_,maximal⟩ := compact.exists_isMaxOn (f := fun q => |spatialJet (M+1) F q|)
    ⟨(0,0),origin,origin⟩ cts.abs.continuousOn
  let C := |spatialJet (M+1) F p| + 1
  have pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C,pos,?_⟩
  intro j hj t u ht hu
  by_cases hzero : u = 0
  · subst u
    rw [jets t j hj,abs_zero]
    positivity
  let k := M-j
  have deg : k+1+j=M+1 := by dsimp [k]; omega
  have exponent : k+1=M+1-j := by omega
  let f := fun v => F (t,v)
  let g := iteratedDeriv j f
  have cg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    exact (spatialJet_smooth (smooth.contDiffAt (x:=(t,v))) j).comp v
      (contDiffAt_const.prodMk contDiffAt_id)
  have nz := Ne.symm hzero
  obtain ⟨w,hw,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f:=g) (n:=k) nz
    ((cg.of_le (by simp)).contDiffOn)
  have zero : taylorWithinEval g k (uIcc 0 u) 0 u = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro l hl
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc nz)
       ((cg.of_le (by simp)).contDiffAt) left_mem_uIcc]
    have lj : l+j≤M := by
      have := Finset.mem_range.mp hl
      dsimp [k] at this
      omega
    change _ • iteratedDeriv l (iteratedDeriv j f) 0 = 0
    rw [iterated_add,show iteratedDeriv (l+j) f 0 = 0 from jets t (l+j) lj,smul_zero]
  rw [zero,sub_zero,sub_zero] at eq
  change g u = iteratedDeriv (k+1) (iteratedDeriv j f) w * u^(k+1) / _ at eq
  rw [iterated_add,deg] at eq
  have wk : w ∈ K := ((convex_Icc (-1:ℝ) 1).ordConnected.uIcc_subset origin
    (abs_le.mp hu)) (Ioo_subset_Icc_self hw)
  have bound : |iteratedDeriv (M+1) f w| ≤ C :=
    (maximal (show (t,w) ∈ K ×ˢ K from ⟨abs_le.mp ht,wk⟩)).trans
      (by dsimp [C]; linarith)
  change |g u| ≤ _
  rw [eq,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((k+1).factorial : ℝ))]
  have fact : (1:ℝ) ≤ ((k+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k+1)
  calc
    _ ≤ |iteratedDeriv (M+1) f w| * |u|^(k+1) :=
      div_le_self (by positivity) fact
    _ ≤ _ := by rw [exponent]; gcongr

end Crossings.AnalyticBandTaylor
