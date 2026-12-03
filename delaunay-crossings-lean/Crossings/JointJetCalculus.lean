-- Calculus of direction-dependent smooth jet evaluations in a family.
import Crossings.GlobalIncidenceFieldsContinuity

noncomputable section
namespace Crossings.JointJetCalculus

open Filter Set Function GlobalIncidenceFieldsContinuity
open scoped ContDiff Topology InnerProductSpace
variable {M Z D E : Type*} [TopologicalSpace M] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fixedAt {g : Z → E} {z : Z} (hg : ContDiffAt ℝ 2 g z) (m : M) :
    Joint (fun _ : M => g) m z where
  value := hg.continuousAt.comp_of_eq continuousAt_snd rfl
  diff := continuous_snd.continuousAt.tendsto.eventually <|
    (hg.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  derivative := (hg.continuousAt_fderiv (by norm_num)).comp_of_eq continuousAt_snd rfl

theorem congr {f g : M → Z → E} {m : M} {z : Z} (hf : Joint f m z)
    {U : Set Z} (op : IsOpen U) (mem : z∈U) (eq : ∀ p y, y∈U → g p y=f p y) :
    Joint g m z := by
  have near : ∀ᶠ w : M × Z in 𝓝 (m,z), w.2∈U :=
    continuous_snd.continuousAt.tendsto.eventually (op.mem_nhds mem)
  have germ (p : M) (y : Z) (h : y∈U) : g p =ᶠ[𝓝 y] f p :=
    Filter.Eventually.mono (show ∀ᶠ t in 𝓝 y, t∈U from op.mem_nhds h) (fun t ht => eq p t ht)
  refine ⟨hf.value.congr_of_eventuallyEq (near.mono fun w hw => eq w.1 w.2 hw),?_,
    hf.derivative.congr_of_eventuallyEq (near.mono fun w hw => (germ w.1 w.2 hw).fderiv_eq)⟩
  filter_upwards [near,hf.diff] with w h hd
  exact hd.congr_of_eventuallyEq (germ w.1 w.2 h)

theorem evaluation {n : ℕ} (F : Z → D [×n]→L[ℝ] E) (v : Z → Fin n → D)
    (hF : ContDiff ℝ ∞ F) (hv : ∀ i, ContDiff ℝ ∞ (fun z => v z i)) :
    ContDiff ℝ ∞ (fun z => F z (v z)) := by
  induction n with
  | zero =>
    have eq : (fun z => F z (v z)) = (fun z => F z (fun _ => 0)) := by
      funext z; congr 1; funext i; exact i.elim0
    rw [eq]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => D) E (fun _ => (0:D))).contDiff.comp hF
  | succ n ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => D) E).toContinuousLinearEquiv.toContinuousLinearMap
    have H := ih (fun z => L (F z) (v z 0)) (fun z i => v z i.succ)
      ((hF.continuousLinearMap_comp L).clm_apply (hv 0)) (fun i => hv i.succ)
    convert H using 1
    funext z
    change F z (v z) = F z (Fin.cons (v z 0) (Fin.tail (v z)))
    rw [Fin.cons_self_tail]

theorem applyJet [FiniteDimensional ℝ Z] {n : ℕ} {f : M → Z → D [×n]→L[ℝ] E}
    {v : M → Z → Fin n → D} {m : M} {z : Z} (fJ : Joint f m z)
    (vJ : ∀ i, Joint (fun p y => v p y i) m z) :
    Joint (fun p y => f p y (v p y)) m z := by
  let B := D [×n]→L[ℝ] E
  exact (fixed (fun q : B × (Fin n → D) => q.1 q.2)
    (evaluation _ _ contDiff_fst (fun i => (contDiff_apply ℝ D i).comp contDiff_snd)) m _).comp
      (fJ.prod (joint_pi vJ))

end Crossings.JointJetCalculus
