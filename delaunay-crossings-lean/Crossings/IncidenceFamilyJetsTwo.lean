-- The complete finite-parameter derivative of the two-extra-contact equations.
import Crossings.IncidenceFamilyJets
import Crossings.SmoothEmbeddingSpace

noncomputable section
namespace Crossings.IncidenceFamilyJetsTwo

open Set Function Secant ExtraContacts SmoothEmbeddingSpace IncidenceFamilyJets
open scoped ContDiff Topology InnerProductSpace

variable {δ d r N : ℕ} {X ι : Type*} [TopologicalSpace X]
  {C : ι → OpenPartialHomeomorph (Site δ) X}

def chartMap (f : Map C (Site d)) (i : ι) (w : Site δ) : Site d := f.f (C i w)

def eval (a : Fin (r+1) → ι) (b : Fin 2 → ι) (f : Map C (Site d)) :=
  twoTests (fun i => chartMap f (a i)) (fun i => chartMap f (b i))

def variation (a : Fin (r+1) → ι) (b : Fin 2 → ι) (f : Map C (Site d))
    (z : Two δ r d) (Y : Map C (Site d)) : TwoTests δ r :=
  let V j x := firstJet (powerVariation (chartMap f j) (chartMap Y j) z.2.2.1) x
  (fun i => V (a i) (z.1.1 i),fun i => V (b i) (z.2.1 i))

theorem chart_smooth (f : Map C (Site d)) (i : ι) {w : Site δ} (hw : w∈(C i).source) :
    ContDiffAt ℝ ∞ (chartMap f i) w :=
  (f.smooth i).contDiffAt ((C i).open_source.mem_nhds hw)

theorem chart_line (f : Map C (Site d)) (Y : Fin N → Map C (Site d)) (t : Fin N → ℝ)
    (i : ι) (j : Fin N) (s : ℝ) :
    chartMap (perturb f Y (t+s • Pi.single j 1)) i =
      shift (chartMap (perturb f Y t) i) (chartMap (Y j) i) s := by
  classical
  funext x
  change f.f (C i x)+∑ h, (t h+s*((Pi.single j (1:ℝ) : Fin N → ℝ) h)) • (Y h).f (C i x)=
    (f.f (C i x)+∑ h, t h • (Y h).f (C i x))+s • (Y j).f (C i x)
  simp only [add_smul,Finset.sum_add_distrib,add_assoc]
  congr 2
  rw [Finset.sum_eq_single j]
  · simp
  · intro h _ hh
    simp [Pi.single_eq_of_ne hh]
  · simp

theorem chart_family_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : Map C (Site d)) (Y : Fin N → Map C (Site d)) (i : ι) (coeff : P → Fin N → ℝ)
    {p : P} {x : Site δ} (hc : ContDiffAt ℝ ∞ coeff p) (hx : x∈(C i).source) :
    ContDiffAt ℝ ∞ (uncurry (fun q => chartMap (perturb f Y (coeff q)) i)) (p,x) := by
  change ContDiffAt ℝ ∞ (fun w : P × Site δ =>
    f.f (C i w.2)+∑ j, coeff w.1 j • (Y j).f (C i w.2)) (p,x)
  refine ((chart_smooth f i hx).comp (p,x) contDiffAt_snd).add (ContDiffAt.sum fun j _ => ?_)
  exact ((contDiffAt_pi.mp hc j).comp (p,x) contDiffAt_fst).smul
    ((chart_smooth (Y j) i hx).comp (p,x) contDiffAt_snd)

theorem along (a : Fin (r+1) → ι) (b : Fin 2 → ι)
    (f : Map C (Site d)) (Y : Fin N → Map C (Site d)) (t : Fin N → ℝ) (z : Two δ r d)
    (U : ∀ i, z.1.1 i∈(C (a i)).source) (W : ∀ i, z.2.1 i∈(C (b i)).source) :
    let G := fun u : (Fin N → ℝ) × Two δ r d => eval a b (perturb f Y u.1) u.2
    ContDiffAt ℝ ∞ G (t,z) ∧ ∀ v, fderiv ℝ G (t,z) (v,0) =
      ∑ j, v j • variation a b (perturb f Y t) z (Y j) := by
  let G := fun u : (Fin N → ℝ) × Two δ r d => eval a b (perturb f Y u.1) u.2
  let sc (i : ι) (x : (Fin N → ℝ) × Two δ r d → Site δ) := fun u : (Fin N → ℝ) × Two δ r d =>
    sphereJet (chartMap (perturb f Y u.1) i) (x u) u.2.2.2.1 u.2.2.2.2
  have sm (i : ι) (x : (Fin N → ℝ) × Two δ r d → Site δ)
      (hx : ContDiffAt ℝ ∞ x (t,z)) (hu : x (t,z)∈(C i).source) :
      ContDiffAt ℝ ∞ (sc i x) (t,z) := by
    apply smooth_sphereJet _ x _ _ (chart_family_smooth f Y i Prod.fst contDiffAt_fst hu) hx
    all_goals fun_prop
  have smooth : ContDiffAt ℝ ∞ G (t,z) := by
    apply ContDiffAt.prodMk
    · apply contDiffAt_pi.mpr
      intro i
      exact sm (a i) (fun u => u.2.1.1 i) (by fun_prop) (U i)
    · apply contDiffAt_pi.mpr
      intro i
      exact sm (b i) (fun u => u.2.2.1 i) (by fun_prop) (W i)
  refine ⟨smooth,parameter_component (smooth.differentiableAt (by simp)) ?_⟩
  intro j
  have h (i : ι) (x : Site δ) (hx : x∈(C i).source) :
      HasDerivAt (fun s : ℝ => sphereJet (chartMap (perturb f Y (t+s • Pi.single j 1)) i)
        x z.2.2.1 z.2.2.2)
        (firstJet (powerVariation (chartMap (perturb f Y t) i) (chartMap (Y j) i) z.2.2.1) x) 0 := by
    simp_rw [chart_line]
    exact sphereJet_line (chart_smooth (perturb f Y t) i hx) (chart_smooth (Y j) i hx) _ _
  exact (hasDerivAt_pi.mpr fun i => h (a i) (z.1.1 i) (U i)).prodMk
    (hasDerivAt_pi.mpr fun i => h (b i) (z.2.1 i) (W i))

end Crossings.IncidenceFamilyJetsTwo
