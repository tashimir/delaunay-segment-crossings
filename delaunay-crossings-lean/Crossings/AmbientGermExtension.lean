-- Ambient smooth representatives of intrinsic scalar germs at immersed points.
import Crossings.InterfaceChartTransport
import Crossings.SmoothPerturbationGerms

noncomputable section
namespace Crossings.AmbientGermExtension

open Set Filter Function
open scoped Topology ContDiff Manifold

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem left_coordinates (φ : D → E) {U : Set D} (op : IsOpen U) {x : D} (hx : x∈U)
    (sm : ContDiffOn ℝ ∞ φ U) (imm : Injective (fderiv ℝ φ x)) :
    ∃ (O : Set E) (G : E → D), IsOpen O ∧ φ x ∈ O ∧ ContDiffOn ℝ ∞ G O ∧
      ∀ᶠ y in 𝓝 x, G (φ y)=y := by
  let _ : CompleteSpace D := FiniteDimensional.complete ℝ D
  let A := fderiv ℝ φ x
  obtain ⟨l,hl⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr imm)
  let P := l.toContinuousLinearMap
  let g := P ∘ φ
  let I := ContinuousLinearEquiv.refl ℝ D
  have inv : P.comp A=(I : D →L[ℝ] D) := by ext w; exact DFunLike.congr_fun hl w
  have hs {w} (hw : w∈U) : ContDiffAt ℝ ∞ g w :=
    P.contDiff.contDiffAt.comp w (sm.contDiffAt (op.mem_nhds hw))
  have hd : HasFDerivAt g (I : D →L[ℝ] D) x := by
    rw [← inv]
    exact P.hasFDerivAt.comp x ((sm.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  let e := (hs hx).toOpenPartialHomeomorph g hd (by simp)
  have ex : x∈e.source := (hs hx).mem_toOpenPartialHomeomorph_source hd (by simp)
  have iso : (fderiv ℝ g x).IsInvertible := hd.fderiv ▸ ⟨I,rfl⟩
  have near : ∀ᶠ w in 𝓝 x, (fderiv ℝ g w).IsInvertible :=
    ((hs hx).continuousAt_fderiv (by simp)).tendsto.eventually iso.eventually_nhds
  obtain ⟨B,hB,opB,xb⟩ := mem_nhds_iff.mp (inter_mem (op.mem_nhds hx) (show {w | (fderiv ℝ g w).IsInvertible} ∈ 𝓝 x from near))
  let T := e.target ∩ e.symm ⁻¹' B
  have hT : IsOpen T := e.symm.isOpen_inter_preimage opB
  have gx : g x∈T := ⟨e.map_source ex, show e.symm (e x)∈B by rw [e.left_inv ex]; exact xb⟩
  refine ⟨P ⁻¹' T,e.symm ∘ P,hT.preimage P.continuous,gx,?_,?_⟩
  · intro q hq
    have ht : P q∈T := hq
    have hh := hB ht.2
    obtain ⟨L,hL⟩ := hh.2
    have hdiff := ((hs hh.1).differentiableAt (by simp)).hasFDerivAt
    have hL' : HasFDerivAt e (L : D →L[ℝ] D) (e.symm (P q)) := by rw [hL]; exact hdiff
    exact ((e.contDiffAt_symm ht.1 hL' (hs hh.1)).comp q P.contDiff.contDiffAt).contDiffWithinAt
  · filter_upwards [e.open_source.mem_nhds ex] with y hy
    exact e.left_inv hy

theorem scalar (φ : D → E) {U : Set D} (op : IsOpen U) {x : D} (hx : x∈U)
    (sm : ContDiffOn ℝ ∞ φ U) (imm : Injective (fderiv ℝ φ x)) (g : D → ℝ) (sg : ContDiff ℝ ∞ g) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ (H ∘ φ) =ᶠ[𝓝 x] g := by
  obtain ⟨O,G,ho,member,smooth,left⟩ := left_coordinates φ op hx sm imm
  obtain ⟨H,hH,localH,_⟩ := SmoothPerturbationGerms.localize 𝓘(ℝ,E) (φ x) ho member (g ∘ G)
    (sg.comp_contDiffOn smooth).contMDiffOn
  refine ⟨H,hH.contDiff,?_⟩
  have tr := (sm.contDiffAt (op.mem_nhds hx)).continuousAt.tendsto
  filter_upwards [tr.eventually localH,left] with y hy eq
  exact hy.trans (congrArg g eq)

end Crossings.AmbientGermExtension
