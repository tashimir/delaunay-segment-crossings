-- Hermite interpolation of the ordinary cylindrical radius and height of the three helices.
import Crossings.AnalyticPolarPhysical
import Crossings.AnalyticHermite

noncomputable section
namespace Crossings.AnalyticPolarInterpolation
open Set Filter Real CircleGeometry HelicalAngularCharts HelicalPolarCharts
open AnalyticPolarPhysical AnalyticPolarJets AnalyticHermite SmoothHelixAssembly
open scoped Topology ContDiff

def frame (φ : ℝ→ℝ) (u : ℝ) := dir (φ u)

theorem scalar (M : ℕ) (F : Fin 3→ℝ→ℝ) (Fsm : ∀ i, ContDiffAt ℝ ω (F i) 0)
    (φ : Fin 3→ℝ→ℝ) (agree : ∀ i, φ i =ᶠ[𝓝 (0:ℝ)] (fun u => offset i+angle i u)) :
    ∃ P : Poly, ∀ i, Same M (fun u => evalP P (frame (φ i) u)) (F i) := by
  choose v origin smooth left using inverse_angle
  have reg (i : Fin 3) : ContDiffAt ℝ ω (F i ∘ v i) 0 := by
    apply ContDiffAt.comp _ _ (smooth i)
    rw [origin]
    exact Fsm i
  obtain ⟨P,localP⟩ := interpolate M (fun i => F i ∘ v i) reg
  refine ⟨P,?_⟩
  intro i
  obtain ⟨E,sm,expansion⟩ := localP i
  have ang : ContDiffAt ℝ ω (angle i) 0 := angle_smooth i
  have tend : Tendsto (angle i) (𝓝 0) (𝓝 0) := by simpa only [angle_zero] using ang.continuousAt.tendsto
  apply factor (gS:=(Fsm i).of_le (by simp)) (aS:=ang.of_le (by simp))
    (E:=E ∘ angle i) (eS:=?_ ) (az:=angle_zero i)
  · filter_upwards [agree i,tend.eventually expansion,left i] with u eq he inv
    simpa only [frame,eq,Function.comp_apply,inv] using he
  · apply ContDiffAt.comp _ _ (ang.of_le (by simp))
    rw [angle_zero]
    exact sm.of_le (by simp)

theorem scalar_pair (M : ℕ) (φ : Fin 3→ℝ→ℝ)
    (agree : ∀ i, φ i =ᶠ[𝓝 (0:ℝ)] (fun u => offset i+angle i u)) :
    ∃ A H : Poly, ∀ i,
       Same M (fun u => evalP A (frame (φ i) u)) (cylRad i) ∧
       Same M (fun u => evalP H (frame (φ i) u)) (cylZ i) := by
  obtain ⟨A,hA⟩ := scalar M cylRad (fun i => len_smooth i) φ agree
  obtain ⟨H,hH⟩ := scalar M cylZ (fun i => (cylZ_analytic i).contDiffAt) φ agree
  exact ⟨A,H,fun i => ⟨hA i,hH i⟩⟩

private theorem minus {M : ℕ} {f g a b : ℝ→ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (ha : ContDiffAt ℝ ∞ a 0) (hb : ContDiffAt ℝ ∞ b 0)
    (p : Same M f g) (q : Same M a b) : Same M (fun u => f u-a u) (fun u => g u-b u) := by
  intro j jM
  rw [iteratedDeriv_fun_sub (hf.of_le (by simp)) (ha.of_le (by simp)),
    iteratedDeriv_fun_sub (hg.of_le (by simp)) (hb.of_le (by simp)),p j jM,q j jM]

private theorem divc {M : ℕ} {f g : ℝ→ℝ} (p : Same M f g) (c : ℝ) :
    Same M (fun u => f u/c) (fun u => g u/c) := by
  intro j hj
  rw [iteratedDeriv_div_const,iteratedDeriv_div_const,p j hj]

theorem vector_jets {M : ℕ} (A H : Poly) (φ : Fin 3→ℝ→ℝ) (φs : ∀ i, ContDiff ℝ ∞ (φ i))
    (ag : ∀ i, φ i =ᶠ[𝓝 (0:ℝ)] (fun u => offset i+angle i u))
    (fields : ∀ i, Same M (fun u => evalP A (frame (φ i) u)) (cylRad i) ∧
       Same M (fun u => evalP H (frame (φ i) u)) (cylZ i)) :
    AnalyticBandJets.Matches M (fun i u => AnalyticPolarPhysical.curve (evalP A) (evalP H) (φ i u)) := by
  intro i j hj l
  let q := frame (φ i)
  have qs : ContDiffAt ℝ ∞ q 0 := (dir_smooth.comp (φs i)).contDiffAt
  let a := fun u => evalP A (q u)
  let z := fun u => evalP H (q u)
  have sa : ContDiffAt ℝ ∞ a 0 := ((evalP_smooth A).of_le (by simp)).contDiffAt.comp 0 qs
  have sz : ContDiffAt ℝ ∞ z 0 := ((evalP_smooth H).of_le (by simp)).contDiffAt.comp 0 qs
  have sr : ContDiffAt ℝ ∞ (cylRad i) 0 := len_smooth i
  have sh : ContDiffAt ℝ ∞ (cylZ i) 0 := (cylZ_analytic i).contDiffAt.of_le (by simp)
  have fx := times sa sr qs.fst qs.fst (fields i).1 (of_germ (M:=M) (f:=fun u => (q u).1) EventuallyEq.rfl)
  have fy := times sa sr qs.snd qs.snd (fields i).1 (of_germ (M:=M) (f:=fun u => (q u).2) EventuallyEq.rfl)
  have eqn : ∀ᶠ u in 𝓝 (0:ℝ), site (q u) (cylRad i u) (cylZ i u)=helix i u := by
    filter_upwards [direction_eq i,ag i,recover_helix i] with u dq eq h
    change site (dir (φ i u)) _ _=_
    rw [eq]
    change direction i u=dir (offset i+angle i u) at dq
    rw [←dq]
    exact h
  have hel := (of_germ (M:=M) (eqn.mono fun _ h => congrArg (fun p : Space => p l) h)) j hj
  refine Eq.trans ?_ hel
  fin_cases l
  · exact minus (sa.mul qs.fst) (sr.mul qs.fst) contDiffAt_const contDiffAt_const fx
      (of_germ (M:=M) (f:=fun _ : ℝ => (1:ℝ)) EventuallyEq.rfl) j hj
  · exact divc (plus (sa.mul qs.snd) (sr.mul qs.snd) sz sh fy (fields i).2) _ j hj
  · exact divc (minus (sa.mul qs.snd) (sr.mul qs.snd) sz sh fy (fields i).2) _ j hj

end Crossings.AnalyticPolarInterpolation
