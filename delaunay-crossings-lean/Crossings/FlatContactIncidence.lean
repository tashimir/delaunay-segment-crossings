-- The exceptional query count for an ordinary tangency system with a marked flat contact.
import Crossings.ExtraContacts
import Crossings.MinimumJetWitness

noncomputable section
namespace Crossings.FlatContactIncidence

open Set Function Module MeasureTheory MeasureTheory.Measure Secant ExtraContacts
open scoped ContDiff InnerProductSpace

variable {δ r d : ℕ}

abbrev Config (δ r d : ℕ) := Parameters (δ+1) r × ((Site d × ℝ) × Site δ)
abbrev Tests (δ r : ℕ) := (Fin (r+1) → Jet (δ+1)) × ((Fin (δ+1) → ℝ) × ℝ)

def equations (φ : Fin (r+1) → Site (δ+1) → Site d) (m : Fin (r+1))
    (dir : Site δ → Site (δ+1)) (z : Config δ r d) : Tests δ r :=
  let c := z.2.1.1
  let R := z.2.1.2
  let v := dir z.2.2
  let u (x : Site (δ+1)) := ‖φ m x-c‖^2-R^2
  let x := z.1.1 m
  ((fun i => sphereJet (φ i) (z.1.1 i) c R),
    (fun i => fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single i 1)),
    iteratedFDeriv ℝ 3 u x (fun _ => v))

theorem flat_avoided {k : ℕ} (hk : 0<k)
    (φ : Fin (r+1) → Site (δ+1) → Site (k+1)) (m : Fin (r+1)) (dir : Site δ → Site (δ+1))
    (S : Set (Config δ r (k+1))) (zero : ∀ z∈S, equations φ m dir z=0)
    (regular : ∀ z∈S, ContDiffAt ℝ 1 (equations φ m dir) z ∧ Surjective (fderiv ℝ (equations φ m dir) z))
    (charts : ∀ z∈S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i)) :
    (volume.prod volume) (badEndpoints ((fun z : Config δ r (k+1) => secantMap φ z.1) '' S))=0 := by
  apply avoiding zero regular (fun z hz => (contDiffAt_secantMap (charts z hz)).comp z contDiffAt_fst)
  simp only [Config,Tests,Parameters,Jet,finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one,finrank_euclideanSpace]
  simp [Nat.add_mul,Nat.mul_add]
  omega

end Crossings.FlatContactIncidence
