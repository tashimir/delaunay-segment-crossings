-- Matching the Cartesian jets at the three helical contacts controls the physical power and all its spatial derivatives, uniformly in the center phase.
import Crossings.AnalyticBandTaylor
import Crossings.HelicalAngularCharts
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace Crossings.AnalyticBandJets
open Set Filter Metric CurveQuarticTaylor CircleGeometry HelicalAngularCharts HelicalContact
open scoped ContDiff Topology

def Matches (M : ℕ) (γ : Fin 3 → ℝ → Space) : Prop :=
  ∀ i (j : ℕ), j ≤ M → ∀ a : Fin 3,
    iteratedDeriv j (fun u => γ i u a) 0 = iteratedDeriv j (fun u => helix i u a) 0

def errorJet (γ : Fin 3 → ℝ → Space) (i : Fin 3) (j : ℕ) (t u : ℝ) : ℝ :=
  iteratedDeriv j (fun v => power t (γ i v) - power t (helix i v)) u

private theorem center_smooth : ContDiff ℝ ∞ center := by
  apply (contDiff_piLp 2).2
  intro a
  fin_cases a <;> simp [HelicalContact.center,screw] <;> fun_prop

private theorem power_smooth {f : ℝ → Space} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => power p.1 (f p.2)) :=
  (((h.comp contDiff_snd).sub (center_smooth.comp contDiff_fst)).norm_sq ℝ).sub contDiff_const

private theorem power_slice {f : ℝ → Space} (h : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (fun v => power t (f v)) :=
  (((h.sub contDiff_const).norm_sq ℝ).sub contDiff_const)

theorem errorJet_eq {γ : Fin 3 → ℝ → Space} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (i : Fin 3) (j : ℕ) (t u : ℝ) : errorJet γ i j t u =
      iteratedDeriv j (fun v => power t (γ i v)) u -
      iteratedDeriv j (fun v => power t (helix i v)) u :=
  iteratedDeriv_fun_sub ((power_slice (smooth i) t).of_le (by simp)).contDiffAt
    ((power_slice (helix_smooth i) t).of_le (by simp)).contDiffAt

private theorem shifted_sq {f g : ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : ∀ j ≤ m, iteratedDeriv j f 0 = iteratedDeriv j g 0)
    (c : ℝ) :
    iteratedDeriv m (fun u => (f u-c)^2) 0 = iteratedDeriv m (fun u => (g u-c)^2) 0 := by
  have sf (j : ℕ) : ContDiffAt ℝ j (fun u => f u-c) 0 :=
    ((hf.sub contDiff_const).of_le (by simp)).contDiffAt
  have sg (j : ℕ) : ContDiffAt ℝ j (fun u => g u-c) 0 :=
    ((hg.sub contDiff_const).of_le (by simp)).contDiffAt
  have same (j : ℕ) (hj : j≤m) :
      iteratedDeriv j (fun u => f u-c) 0 = iteratedDeriv j (fun u => g u-c) 0 := by
    rw [iteratedDeriv_fun_sub ((hf.of_le (by simp)).contDiffAt) contDiffAt_const,
      iteratedDeriv_fun_sub ((hg.of_le (by simp)).contDiffAt) contDiffAt_const,h j hj]
  simp only [pow_two,iteratedDeriv_fun_mul (sf m) (sf m),iteratedDeriv_fun_mul (sg m) (sg m)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [same k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),same (m-k) (Nat.sub_le ..)]

theorem power_jets {γ : Fin 3 → ℝ → Space} {M : ℕ} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (jets : Matches M γ) (i : Fin 3) (t : ℝ) (m : ℕ) (hm : m ≤ M) :
    errorJet γ i m t 0 = 0 := by
  rw [errorJet_eq smooth,sub_eq_zero]
  let A (f : ℝ → Space) (a : Fin 3) (u : ℝ) := (f u a - center t a)^2
  have coord {f : ℝ → Space} (sf : ContDiff ℝ ∞ f) (a : Fin 3) :
      ContDiff ℝ ∞ (fun u => f u a) := ((EuclideanSpace.proj (𝕜:=ℝ) a).contDiff).comp sf
  have cd {f : ℝ → Space} (sf : ContDiff ℝ ∞ f) (a : Fin 3) :
      ContDiffAt ℝ m (A f a) 0 :=
    ((((coord sf a).sub contDiff_const).pow 2).of_le (by simp)).contDiffAt
  have eqn (a : Fin 3) : iteratedDeriv m (A (γ i) a) 0 = iteratedDeriv m (A (helix i) a) 0 :=
    shifted_sq (coord (smooth i) a) (coord (helix_smooth i) a)
      (fun j hj => jets i j (hj.trans hm) a) _
  have expand (f : ℝ → Space) : (fun u => power t (f u)) =
      (fun u => A f 0 u + A f 1 u + A f 2 u - 4) := by
    funext u
    simp [A,power,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  have calcJet (f : ℝ → Space) (sf : ContDiff ℝ ∞ f) :
      iteratedDeriv m (fun u => power t (f u)) 0 =
        iteratedDeriv m (A f 0) 0 + iteratedDeriv m (A f 1) 0 +
        iteratedDeriv m (A f 2) 0 - iteratedDeriv m (fun _ : ℝ => (4:ℝ)) 0 := by
    rw [expand,iteratedDeriv_fun_sub (((cd sf 0).add (cd sf 1)).add (cd sf 2)) contDiffAt_const,
      iteratedDeriv_fun_add ((cd sf 0).add (cd sf 1)) (cd sf 2),
      iteratedDeriv_fun_add (cd sf 0) (cd sf 1)]
  rw [calcJet _ (smooth i),calcJet _ (helix_smooth i),eqn,eqn,eqn]

theorem uniform_taylor {γ : Fin 3 → ℝ → Space} {M : ℕ} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (jets : Matches M γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, j ≤ M → ∀ t u : ℝ, |t| ≤ 1 → |u| ≤ 1 →
      |errorJet γ i j t u| ≤ C * |u|^(M+1-j) := by
  have each (i : Fin 3) := AnalyticBandTaylor.uniform_bound
    ((power_smooth (smooth i)).sub (power_smooth (helix_smooth i)))
    (fun t j hj => power_jets smooth jets i t j hj)
  choose C positive bound using each
  refine ⟨(C 0 + C 1 + C 2),by linarith [positive 0,positive 1,positive 2],?_⟩
  intro i j hj t u ht hu
  apply (bound i j hj t u ht hu).trans
  gcongr
  fin_cases i
  · change C 0 ≤ _; linarith [positive 1,positive 2]
  · change C 1 ≤ _; linarith [positive 0,positive 2]
  · change C 2 ≤ _; linarith [positive 0,positive 1]

theorem small_quadratic {γ : Fin 3 → ℝ → Space} {M : ℕ} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (jets : Matches M γ) (hM : 4 ≤ M) {a : ℝ} (ha : 0<a) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, j ≤ 2 → ∀ t u : ℝ, |t| ≤ 1 → |u| ≤ r →
      |errorJet γ i j t u| ≤ a * u^2 := by
  obtain ⟨C,hC,bound⟩ := uniform_taylor smooth jets
  refine ⟨min 1 (a/C),lt_min zero_lt_one (div_pos ha hC),?_⟩
  intro i j hj t u ht hu
  have small := hu.trans (min_le_left ..)
  have scale := (le_div_iff₀ hC).mp (hu.trans (min_le_right ..))
  calc
    _ ≤ C * |u|^(M+1-j) := bound i j (by omega) t u ht small
    _ ≤ C * |u|^3 := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact pow_le_pow_of_le_one (abs_nonneg u) small (by omega)
    _ ≤ a * u^2 := by nlinarith [mul_le_mul_of_nonneg_right scale (sq_nonneg u),sq_abs u,
                                 congrArg (fun x : ℝ => C * |u| * x) (sq_abs u)]

end Crossings.AnalyticBandJets
