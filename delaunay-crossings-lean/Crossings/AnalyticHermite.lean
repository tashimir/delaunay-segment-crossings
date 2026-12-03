-- Finite Hermite interpolation at the three marked directions on the circle.
import Crossings.SmoothHelixAssemblyCoordinates
import Crossings.HelicalPolarCharts
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Algebra.MvPolynomial.CommRing

noncomputable section
namespace Crossings.AnalyticHermite
open Real Filter Set SmoothHelixAssembly HelicalPolarCharts
open scoped Topology ContDiff

abbrev Poly := MvPolynomial (Fin 2) ℝ

def evalP (P : Poly) (q : ℝ×ℝ) : ℝ := MvPolynomial.eval ![q.1,q.2] P

theorem evalP_smooth (P : Poly) : ContDiff ℝ ω (evalP P) := by
  change ContDiff ℝ ω (fun q => evalP P q)
  induction P using MvPolynomial.induction_on with
  | C a => simpa [evalP] using (contDiff_const : ContDiff ℝ ω (fun _ : ℝ×ℝ => a))
  | add p q hp hq => simpa [evalP] using hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · simpa [evalP] using hp.mul (contDiff_fst : ContDiff ℝ ω (fun q : ℝ×ℝ => q.1))
    · simpa [evalP] using hp.mul (contDiff_snd : ContDiff ℝ ω (fun q : ℝ×ℝ => q.2))

theorem factor (f : ℝ→ℝ) (h : ContDiffAt ℝ ω f 0) (hz : f 0=0) :
    ∃ E : ℝ→ℝ, ContDiffAt ℝ ω E 0 ∧ ∀ x, f x=x*E x := by
  obtain ⟨p,hp⟩ := h.analyticAt
  refine ⟨dslope f 0,hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt,?_⟩
  intro x
  simpa using (sub_smul_dslope_of_zero hz x).symm

def arc (i : Fin 3) (x : ℝ) := dir (offset i+x)

theorem arc_smooth (i : Fin 3) : ContDiff ℝ ω (arc i) :=
  (contDiff_cos.prodMk contDiff_sin).comp (contDiff_const.add contDiff_id)

private def simple : Poly := MvPolynomial.X 0 * MvPolynomial.X 1

private theorem simple_zero (i : Fin 3) : evalP simple (arc i 0)=0 := by
  fin_cases i <;> simp [evalP,simple,arc,dir,offset]

private theorem simple_deriv (i : Fin 3) : deriv (fun x => evalP simple (arc i x)) 0 ≠ 0 := by
  have c := (Real.hasDerivAt_cos (offset i+(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).const_add (offset i))
  have s := (Real.hasDerivAt_sin (offset i+(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).const_add (offset i))
  have e : (fun x => evalP simple (arc i x)) =
      fun x : ℝ => cos (offset i+x)*sin (offset i+x) := by funext x; simp [evalP,simple,arc,dir]
  rw [e]
  have d := (c.mul s).deriv
  simp only [Pi.mul_def,Function.comp_def,add_zero,mul_one] at d
  rw [d]
  fin_cases i <;> norm_num [offset]

private def nodal (v : Fin 3 → ℝ) : Poly :=
  MvPolynomial.C (v 0)*MvPolynomial.X 0 +
    MvPolynomial.C ((v 1+v 2)/2)*MvPolynomial.X 1^2 +
    MvPolynomial.C ((v 1-v 2)/2)*MvPolynomial.X 1

private theorem nodal_eval (v : Fin 3 → ℝ) (i : Fin 3) :
    evalP (nodal v) (arc i 0) = v i := by
  fin_cases i <;> simp [evalP,nodal,arc,dir,offset] <;> ring

private theorem interpolate_order (k : ℕ) (F : Fin 3→ℝ→ℝ)
    (smooth : ∀ i, ContDiffAt ℝ ω (F i) 0) :
    ∃ P : Poly, ∀ i, ∃ E : ℝ→ℝ, ContDiffAt ℝ ω E 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), evalP P (arc i x)=F i x+x^k*E x := by
  induction k with
  | zero =>
    exact ⟨0,fun i => ⟨fun x => -F i x,(smooth i).neg,Eventually.of_forall (fun x => by simp [evalP])⟩⟩
  | succ k ih =>
    obtain ⟨P,old⟩ := ih
    choose E smoothE remainder using old
    let W (i : Fin 3) : ℝ → ℝ := dslope (fun x => evalP simple (arc i x)) 0
    have ws (i) : ContDiffAt ℝ ω (W i) 0 := by
      obtain ⟨p,hp⟩ := (show ContDiffAt ℝ ω (fun x => evalP simple (arc i x)) 0 from ((evalP_smooth simple).comp (arc_smooth i)).contDiffAt).analyticAt
      exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
    have wn (i) : W i 0 ≠ 0 := by simpa [W,dslope_same] using simple_deriv i
    have we (i) (x : ℝ) : evalP simple (arc i x) = x*W i x := by
      simpa [W] using (sub_smul_dslope_of_zero (f:=fun u => evalP simple (arc i u)) (simple_zero i) x).symm
    let v (i : Fin 3) := -E i 0/(W i 0)^k
    let V := nodal v
    refine ⟨P+simple^k*V,?_⟩
    intro i
    let A (x : ℝ) := E i x + W i x ^ k * evalP V (arc i x)
    have az : A 0=0 := by
      dsimp only [A,V]
      rw [nodal_eval]
      dsimp only [v]
      field_simp [(wn i)]
      ring
    have sa : ContDiffAt ℝ ω A 0 := (smoothE i).add (((ws i).pow k).mul
      (((evalP_smooth V).comp (arc_smooth i)).contDiffAt))
    obtain ⟨D,sd,ed⟩ := factor A sa az
    refine ⟨D,sd,?_⟩
    filter_upwards [remainder i] with x hx
    calc evalP (P+simple^k*V) (arc i x) = evalP P (arc i x)+evalP simple (arc i x)^k*evalP V (arc i x) := by simp [evalP]
      _ = F i x + x^k * A x := by rw [hx,we]; dsimp [A]; ring
      _ = F i x + x^(k+1)*D x := by rw [ed]; ring

theorem interpolate (M : ℕ) (F : Fin 3→ℝ→ℝ) (smooth : ∀ i, ContDiffAt ℝ ω (F i) 0) :
    ∃ P : Poly, ∀ i, ∃ E : ℝ→ℝ, ContDiffAt ℝ ω E 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ),
        evalP P (dir (offset i+x)) = F i x + x^(M+1)*E x :=
  interpolate_order (M+1) F smooth

end Crossings.AnalyticHermite
