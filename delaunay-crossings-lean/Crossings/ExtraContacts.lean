-- Exceptional queries with two extra tangencies or one extra contact in the base plane.
import Crossings.SubcriticalSecantsAvoidance

noncomputable section
namespace Crossings.ExtraContacts

open Set Function Module MeasureTheory MeasureTheory.Measure Secant
open scoped NNReal ENNReal ContDiff InnerProductSpace

variable {δ r d : ℕ}

abbrev Jet (δ : ℕ) := ℝ × (Fin δ → ℝ)

def sphereJet (φ : Site δ → Site d) (x : Site δ) (c : Site d) (R : ℝ) : Jet δ :=
  (‖φ x-c‖^2-R^2, fun i => 2*⟪φ x-c,fderiv ℝ φ x (EuclideanSpace.single i 1)⟫_ℝ)

def planeJet (φ : Site δ → Site d) (x : Site δ) (ν : Site d) (h : ℝ) : Jet δ :=
  (⟪ν,φ x⟫_ℝ-h,fun i => ⟪ν,fderiv ℝ φ x (EuclideanSpace.single i 1)⟫_ℝ)

abbrev Two (δ r d : ℕ) := Parameters δ r × ((Fin 2 → Site δ) × (Site d × ℝ))
abbrev TwoTests (δ r : ℕ) := (Fin (r+1) → Jet δ) × (Fin 2 → Jet δ)

def twoTests (φ : Fin (r+1) → Site δ → Site d) (ψ : Fin 2 → Site δ → Site d)
    (z : Two δ r d) : TwoTests δ r :=
  ((fun i => sphereJet (φ i) (z.1.1 i) z.2.2.1 z.2.2.2),
   (fun i => sphereJet (ψ i) (z.2.1 i) z.2.2.1 z.2.2.2))

abbrev Coplanar (δ r d : ℕ) := Parameters δ r × (Site δ × ((Site d × ℝ) × Site d))
abbrev CoplanarTests (δ r : ℕ) := (Fin (r+1) → Jet δ × Jet δ) × (Jet δ × ℝ)

def planeTests (φ : Fin (r+1) → Site δ → Site d) (ψ : Site δ → Site d)
    (normal : Site d → Site d) (offset : Site d → ℝ)
    (z : Coplanar δ r d) : CoplanarTests δ r :=
  let c := z.2.2.1.1
  let R := z.2.2.1.2
  let ν := normal z.2.2.2
  let h := offset z.2.2.2
  (fun i => (sphereJet (φ i) (z.1.1 i) c R, planeJet (φ i) (z.1.1 i) ν h),
   sphereJet ψ z.2.1 c R, ⟪ν,ψ z.2.1⟫_ℝ-h)

theorem avoiding {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {S : Set E} {f : E → F} {g : E → Site (k+1)}
    (zero : ∀ z∈S, f z=0)
    (reg : ∀ z∈S, ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z))
    (query : ∀ z∈S, ContDiffAt ℝ 1 g z)
    (dim : finrank ℝ E - finrank ℝ F < k) :
    (volume.prod volume) (badEndpoints (g '' S))=0 := by
  obtain ⟨T,sub,hc,hd⟩ := SubcriticalSecantsAvoidance.projected_fiber_carrier zero reg query
  have ht := hd.trans_lt (show ((finrank ℝ E-finrank ℝ F:ℕ):ℝ≥0∞)<k by exact_mod_cast dim)
  have hz := hausdorffMeasure_of_dimH_lt (d:=((k:ℕ):ℝ≥0)) (by exact_mod_cast ht)
  apply measure_mono_null _ (SubcriticalSecants.badEndpoints_null_of_sigmaCompact hc hz)
  rintro p ⟨t,hits⟩
  exact ⟨t,sub hits⟩

theorem two_extra {k : ℕ} (hk : 0<k) (φ : Fin (r+1) → Site δ → Site (k+1))
    (ψ : Fin 2 → Site δ → Site (k+1)) (S : Set (Two δ r (k+1)))
    (zero : ∀ z∈S, twoTests φ ψ z=0)
    (regular : ∀ z∈S, ContDiffAt ℝ 1 (twoTests φ ψ) z ∧ Surjective (fderiv ℝ (twoTests φ ψ) z))
    (charts : ∀ z∈S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i)) :
    (volume.prod volume) (badEndpoints ((fun z : Two δ r (k+1) => secantMap φ z.1) '' S))=0 := by
  apply avoiding zero regular (fun z hz => (contDiffAt_secantMap (charts z hz)).comp z contDiffAt_fst)
  simp only [Two,TwoTests,Parameters,Jet,finrank_prod,Module.finrank_pi_fintype,
    Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Nat.mul_one,finrank_euclideanSpace]
  simp [Nat.add_mul,Nat.mul_add]
  omega

theorem coplanar_extra {k : ℕ} (hk : 0<k) (critical : k+1=(r+1)*(δ+1))
    (φ : Fin (r+1) → Site δ → Site (k+1)) (ψ : Site δ → Site (k+1))
    (normal : Site (k+1) → Site (k+1)) (offset : Site (k+1) → ℝ)
    (S : Set (Coplanar δ r (k+1)))
    (zero : ∀ z∈S, planeTests φ ψ normal offset z=0)
    (regular : ∀ z∈S, ContDiffAt ℝ 1 (planeTests φ ψ normal offset) z ∧
      Surjective (fderiv ℝ (planeTests φ ψ normal offset) z))
    (charts : ∀ z∈S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i)) :
    (volume.prod volume) (badEndpoints ((fun z : Coplanar δ r (k+1) => secantMap φ z.1) '' S))=0 := by
  apply avoiding zero regular (fun z hz => (contDiffAt_secantMap (charts z hz)).comp z contDiffAt_fst)
  simp only [Coplanar,CoplanarTests,Parameters,Jet,finrank_prod,Module.finrank_pi_fintype,
    Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Nat.mul_one,finrank_euclideanSpace]
  simp [Nat.add_mul,Nat.mul_add] at critical ⊢
  omega

end Crossings.ExtraContacts
