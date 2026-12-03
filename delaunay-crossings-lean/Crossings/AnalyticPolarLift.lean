-- An outward polynomial perturbation that fixes the prescribed jets.
import Crossings.AnalyticHermite

noncomputable section
namespace Crossings.AnalyticPolarLift
open Set Metric Filter Real AnalyticHermite HelicalPolarCharts
open scoped Topology ContDiff BigOperators

private def bump : Poly := ∏ i : Fin 3,
  ((MvPolynomial.X 0 - MvPolynomial.C (pole i).1)^2+
    (MvPolynomial.X 1 - MvPolynomial.C (pole i).2)^2)

private theorem bump_val (q : ℝ×ℝ) : evalP bump q =
    ∏ i : Fin 3, ((q.1-(pole i).1)^2+(q.2-(pole i).2)^2) := by simp [bump,evalP]

private theorem bump_nonneg (q : ℝ×ℝ) : 0≤evalP bump q := by
  rw [bump_val]
  exact Finset.prod_nonneg (fun i _ => by positivity)

private theorem bump_pos {q : ℝ×ℝ} (away : q∉range pole) : 0<evalP bump q := by
  rw [bump_val]
  apply Finset.prod_pos
  intro i _
  by_contra! bad
  have x : q.1=(pole i).1 := by nlinarith [sq_nonneg (q.2-(pole i).2),sq_nonneg (q.1-(pole i).1)]
  have y : q.2=(pole i).2 := by nlinarith [sq_nonneg (q.2-(pole i).2),sq_nonneg (q.1-(pole i).1)]
  exact away ⟨i,(Prod.ext x y).symm⟩

private theorem at_mark (i : Fin 3) : evalP bump (arc i 0)=0 := by
  have eq : arc i 0=pole i := by fin_cases i <;> simp [arc,SmoothHelixAssembly.dir,offset,pole]
  rw [eq,bump_val]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

private theorem compact_unit : IsCompact {q : ℝ×ℝ | unit q} := by
  have closed : IsClosed {q : ℝ×ℝ | unit q} := isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  apply (isCompact_Icc (a:=((-1:ℝ),(-1:ℝ))) (b:=((1:ℝ),(1:ℝ)))).of_isClosed_subset closed
  intro q h
  change q.1^2+q.2^2=1 at h
  change (-1≤q.1 ∧ -1≤q.2) ∧ q.1≤1 ∧ q.2≤1
  constructor <;> constructor <;> nlinarith [sq_nonneg (q.1-1),sq_nonneg (q.2-1),
    sq_nonneg (q.1+1),sq_nonneg (q.2+1),sq_nonneg q.1,sq_nonneg q.2,
    sq_nonneg (|q.1|-1),sq_nonneg (|q.2|-1)]

theorem raise_radius (M : ℕ) (A H : Poly)
    (good : ∀ i, ∀ᶠ q in 𝓝 (pole i), unit q →
      0<evalP A q ∧ (q≠pole i → 4<(evalP A q)^2+(evalP H q)^2)) :
    ∃ Ap : Poly, (∀ q, unit q → 0<evalP Ap q ∧
      (q∉range pole → 4<(evalP Ap q)^2+(evalP H q)^2)) ∧
      ∀ i, ∃ E : ℝ→ℝ, ContDiffAt ℝ ω E 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ),
        evalP Ap (arc i x)=evalP A (arc i x)+x^(M+1)*E x := by
  let U := interior {q | unit q →
    0<evalP A q ∧ (q∉range pole → 4<(evalP A q)^2+(evalP H q)^2)}
  have mk (i) : pole i ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [good i] with q h
    exact fun hq => ⟨(h hq).1,fun hn => (h hq).2 (fun eq => hn ⟨i,eq.symm⟩)⟩
  let K := {q | unit q} \ U
  have ck : IsCompact K := compact_unit.diff isOpen_interior
  have away (q) (hq : q∈K) : q∉range pole := by rintro ⟨i,rfl⟩; exact hq.2 (mk i)
  let B (q : ℝ×ℝ) := (evalP bump q)^(M+1)
  have cb : Continuous B := (evalP_smooth bump).continuous.pow _
  have bpos (q) (hq : q∈K) : 0<B q := pow_pos (bump_pos (away q hq)) _
  have cont : ContinuousOn (fun q => (3-evalP A q)/B q) K :=
    (continuous_const.sub (evalP_smooth A).continuous).continuousOn.div cb.continuousOn
      (fun q hq => (bpos q hq).ne')
  obtain ⟨D,db⟩ := ck.exists_bound_of_continuousOn cont
  let d := |D|+1
  have dp : 0<d := by dsimp [d]; positivity
  let Ap := A+MvPolynomial.C d*bump^(M+1)
  have value (q) : evalP Ap q=evalP A q+d*B q := by simp [Ap,B,evalP]
  refine ⟨Ap,?_,?_⟩
  · intro q hq
    rw [value]
    by_cases h : q∈U
    · obtain ⟨ap,out⟩ := (interior_subset h : unit q → _) hq
      have inc : 0≤d*B q := mul_nonneg dp.le (pow_nonneg (bump_nonneg q) _)
      refine ⟨by linarith,fun nonmark => ?_⟩
      nlinarith [out nonmark,mul_nonneg ap.le inc,sq_nonneg (d*B q)]
    · have hk : q∈K := ⟨hq,h⟩
      have small := db q hk
      rw [Real.norm_eq_abs] at small
      have before : (3-evalP A q)/B q ≤ d :=
        (le_abs_self _).trans (small.trans ((le_abs_self D).trans (by dsimp [d]; linarith)))
      have out := (div_le_iff₀ (bpos q hk)).mp before
      refine ⟨by linarith,fun _ => ?_⟩
      nlinarith [sq_nonneg (evalP H q), sq_nonneg (evalP A q+d*B q-3)]
  · intro i
    obtain ⟨E,sm,eq⟩ := AnalyticHermite.factor (fun x => evalP bump (arc i x))
      (((evalP_smooth bump).comp (arc_smooth i)).contDiffAt) (at_mark i)
    refine ⟨fun x => d*E x^(M+1),contDiffAt_const.mul (sm.pow _),Eventually.of_forall (fun x => ?_)⟩
    rw [value]
    dsimp only [B]
    rw [eq, mul_pow]
    ring

end Crossings.AnalyticPolarLift
