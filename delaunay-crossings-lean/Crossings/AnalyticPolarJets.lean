-- Finite scalar jets in the helical phase coordinate.
import Crossings.AnalyticQuartetExterior
import Crossings.HelicalPolarCharts
import Crossings.SmoothPolarGluing

noncomputable section
namespace Crossings.AnalyticPolarJets
open Set Function Filter Real HelicalAngularCharts HelicalPolarCharts
open scoped Topology ContDiff Manifold

def Same (M : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ j≤M, iteratedDeriv j f 0 = iteratedDeriv j g 0

theorem of_germ {M : ℕ} {f g : ℝ→ℝ} (h : f =ᶠ[𝓝 (0:ℝ)] g) : Same M f g :=
  fun j _ => (h.iteratedDeriv j).eq_of_nhds

theorem plus {M : ℕ} {f g a b : ℝ→ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (ha : ContDiffAt ℝ ∞ a 0) (hb : ContDiffAt ℝ ∞ b 0)
    (p : Same M f g) (q : Same M a b) : Same M (fun u => f u+a u) (fun u => g u+b u) := by
  intro j jM
  rw [iteratedDeriv_fun_add (hf.of_le (by simp)) (ha.of_le (by simp)),
    iteratedDeriv_fun_add (hg.of_le (by simp)) (hb.of_le (by simp)),p j jM,q j jM]

theorem times {M : ℕ} {f g a b : ℝ→ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (ha : ContDiffAt ℝ ∞ a 0) (hb : ContDiffAt ℝ ∞ b 0)
    (p : Same M f g) (q : Same M a b) : Same M (fun u => f u*a u) (fun u => g u*b u) := by
  intro j jM
  rw [iteratedDeriv_fun_mul (hf.of_le (by simp)) (ha.of_le (by simp)),
    iteratedDeriv_fun_mul (hg.of_le (by simp)) (hb.of_le (by simp))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [p k (by have := Finset.mem_range.mp hk; omega),q (j-k) (by omega)]

theorem small_power {a : ℝ → ℝ} (az : a 0=0) (smooth : ContDiffAt ℝ ∞ a 0)
    (k j : ℕ) (hj : j<k) : iteratedDeriv j (fun u => (a u)^k) 0=0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    simp_rw [pow_succ]
    rw [iteratedDeriv_fun_mul ((smooth.pow k).of_le (by simp)) (smooth.of_le (by simp))]
    apply Finset.sum_eq_zero
    intro i hi
    rcases lt_or_ge i k with low | high
    · rw [ih i low]
      ring
    · have hh : j-i=0 := by omega
      rw [hh,iteratedDeriv_zero]
      simp [az]

theorem factor {M : ℕ} {f g a E : ℝ → ℝ} (gS : ContDiffAt ℝ ∞ g 0)
    (aS : ContDiffAt ℝ ∞ a 0) (eS : ContDiffAt ℝ ∞ E 0) (az : a 0=0)
    (eqn : ∀ᶠ u in 𝓝 (0:ℝ), f u=g u+(a u)^(M+1)*E u) : Same M f g := by
  intro j hj
  have h : f =ᶠ[𝓝 (0:ℝ)] (fun u => g u+(a u)^(M+1)*E u) := eqn
  rw [(h.iteratedDeriv j).eq_of_nhds,
    iteratedDeriv_fun_add (gS.of_le (by simp)) (((aS.pow _).mul eS).of_le (by simp)),
    iteratedDeriv_fun_mul ((aS.pow _).of_le (by simp)) (eS.of_le (by simp))]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro k hk
  rw [small_power az aS (M+1) k (by have := Finset.mem_range.mp hk; omega)]
  ring

theorem smooth_phase (i : Fin 3) : ∃ φ : ℝ→ℝ, ContDiff ℝ ∞ φ ∧
    φ =ᶠ[𝓝 (0:ℝ)] (fun u => offset i + angle i u) := by
  let f := fun u => offset i+angle i u
  have localS : ContDiffAt ℝ ω f 0 := contDiffAt_const.add (angle_smooth i)
  obtain ⟨U,subset,op,at0⟩ := mem_nhds_iff.mp (localS.eventually (by simp))
  have dis : Disjoint Uᶜ ({0}:Set ℝ) := disjoint_singleton_right.mpr (fun n => n at0)
  obtain ⟨χ,zero,one,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,ℝ)
    op.isClosed_compl isClosed_singleton dis (n:=(⊤:ℕ∞))
  refine ⟨fun u => χ u*f u,contDiff_iff_contDiffAt.mpr (fun u => ?_),?_⟩
  · by_cases hu : u∈U
    · exact χ.contMDiff.contDiff.contDiffAt.mul ((show ContDiffAt ℝ ω f u from subset hu).of_le (by simp))
    · have hz := zero.filter_mono (nhds_le_nhdsSet (show u∈Uᶜ from hu))
      apply contDiffAt_const.congr_of_eventuallyEq (f:=fun _ : ℝ => (0:ℝ))
      filter_upwards [hz] with y hy
      simp [hy]
  · have h : ∀ᶠ u in 𝓝 (0:ℝ), χ u=1 := by simpa only [nhdsSet_singleton] using one
    filter_upwards [h] with u hu
    simp [hu,f]

end Crossings.AnalyticPolarJets
