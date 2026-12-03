-- Used in generic crossings on a smooth manifold.
import Crossings.ExtraContactsPhysical
import Crossings.FlatContactIncidence

noncomputable section

namespace Crossings.IncidenceCarriers

open Set Function Module MeasureTheory MeasureTheory.Measure Secant RegularManifold RegularContacts
open scoped ContDiff ENNReal NNReal

def HasCarrier {k : ℕ} (S : Set (Site (k+1))) : Prop :=
  ∃ T : Set (Site (k+1)), S⊆T ∧ IsSigmaCompact T ∧ μH[(k:ℝ)] T=0

theorem HasCarrier.null {k : ℕ} {S : Set (Site (k+1))} (h : HasCarrier S) :
    μH[(k:ℝ)] S=0 := by
  obtain ⟨T,sub,_,hn⟩ := h
  exact measure_mono_null sub hn

theorem HasCarrier.mono {k : ℕ} {S U : Set (Site (k+1))} (h : HasCarrier U) (sub : S⊆U) :
    HasCarrier S := by
  obtain ⟨T,hT,hc,hn⟩ := h
  exact ⟨T,sub.trans hT,hc,hn⟩

theorem countable {k : ℕ} {ι : Type*} [Countable ι] {S : ι → Set (Site (k+1))}
    (h : ∀ i, HasCarrier (S i)) : HasCarrier (⋃ i, S i) := by
  choose T incl compact null using h
  exact ⟨⋃ i,T i,iUnion_mono incl,isSigmaCompact_iUnion T compact,measure_iUnion_null_iff.mpr null⟩

private theorem projected {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {S : Set E} {f : E → F} {g : E → Site (k+1)}
    (zero : ∀ z∈S, f z=0)
    (regular : ∀ z∈S, ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z))
    (query : ∀ z∈S, ContDiffAt ℝ 1 g z)
    (dim : finrank ℝ E - finrank ℝ F < k) : HasCarrier (g '' S) := by
  obtain ⟨T,sub,hc,hd⟩ := SubcriticalSecantsAvoidance.projected_fiber_carrier zero regular query
  have ht := hd.trans_lt (show ((finrank ℝ E-finrank ℝ F:ℕ):ℝ≥0∞)<k by exact_mod_cast dim)
  exact ⟨T,sub,hc,hausdorffMeasure_of_dimH_lt (d:=((k:ℕ):ℝ≥0)) (by exact_mod_cast ht)⟩

variable {k r δ : ℕ} {I : Type*} {V : Set (Site (k+1))}

theorem low (A : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
    (small : (r+1)*(δ+1)<k+1) : HasCarrier (SubcriticalSecants.secants r V) :=
  ⟨_,Subset.rfl,SubcriticalSecants.secants_sigmaCompact compact r,
   by simpa only [Nat.add_sub_cancel] using SubcriticalSecants.secants_null A compact small⟩

theorem deficient (A : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
    (positive : 0<δ) (critical : k+1=(r+1)*(δ+1)) :
    HasCarrier (SubcriticalSecants.deficient r V) := by
  simpa only [HasCarrier,Nat.add_sub_cancel] using
    SubcriticalSecants.deficient_carrier A compact positive critical

open ExtraContacts in
theorem two_extra (hk : 0<k) (φ : Fin (r+1) → Site δ → Site (k+1))
    (ψ : Fin 2 → Site δ → Site (k+1)) (S : Set (Two δ r (k+1)))
    (zero : ∀ z∈S, twoTests φ ψ z=0)
    (regular : ∀ z∈S, ContDiffAt ℝ 1 (twoTests φ ψ) z ∧ Surjective (fderiv ℝ (twoTests φ ψ) z))
    (charts : ∀ z∈S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i)) :
    HasCarrier ((fun z : Two δ r (k+1) => secantMap φ z.1) '' S) := by
  apply projected zero regular (fun z hz => (contDiffAt_secantMap (charts z hz)).comp z contDiffAt_fst)
  simp only [Two,TwoTests,Parameters,Jet,finrank_prod,Module.finrank_pi_fintype,
    Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Nat.mul_one,finrank_euclideanSpace]
  simp [Nat.add_mul,Nat.mul_add]
  omega

open ExtraContacts in
theorem coplanar (hk : 0<k) (critical : k+1=(r+1)*(δ+1))
    (φ : Fin (r+1) → Site δ → Site (k+1)) (ψ : Site δ → Site (k+1))
    (normal : Site (k+1) → Site (k+1)) (offset : Site (k+1) → ℝ)
    (S : Set (ExtraContacts.Coplanar δ r (k+1)))
    (zero : ∀ z∈S, planeTests φ ψ normal offset z=0)
    (regular : ∀ z∈S, ContDiffAt ℝ 1 (planeTests φ ψ normal offset) z ∧
      Surjective (fderiv ℝ (planeTests φ ψ normal offset) z))
    (charts : ∀ z∈S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i)) :
    HasCarrier ((fun z : ExtraContacts.Coplanar δ r (k+1) => secantMap φ z.1) '' S) := by
  apply projected zero regular (fun z hz => (contDiffAt_secantMap (charts z hz)).comp z contDiffAt_fst)
  simp only [ExtraContacts.Coplanar,CoplanarTests,Parameters,Jet,finrank_prod,Module.finrank_pi_fintype,
    Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Nat.mul_one,finrank_euclideanSpace]
  simp [Nat.add_mul,Nat.mul_add] at critical ⊢
  omega

open ExtraContacts FlatContactIncidence in
theorem flat (hk : 0<k) (φ : Fin (r+1) → Site (δ+1) → Site (k+1))
    (m : Fin (r+1)) (dir : Site δ → Site (δ+1))
    (S : Set (Config δ r (k+1))) (zero : ∀ z∈S, equations φ m dir z=0)
    (regular : ∀ z∈S, ContDiffAt ℝ 1 (equations φ m dir) z ∧ Surjective (fderiv ℝ (equations φ m dir) z))
    (charts : ∀ z∈S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i)) :
    HasCarrier ((fun z : Config δ r (k+1) => secantMap φ z.1) '' S) := by
  apply projected zero regular (fun z hz => (contDiffAt_secantMap (charts z hz)).comp z contDiffAt_fst)
  simp only [Config,Tests,Parameters,Jet,finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one,finrank_euclideanSpace]
  simp [Nat.add_mul,Nat.mul_add]
  omega

open SubcriticalSecantsConstraints in
theorem sphere_plane {φ : Fin (r+1) → Site δ → Site (k+1)} {G : SpherePlaneChart (k+1)}
    {S : Set (Config δ r (k+1))} (level : ∀ z ∈ S, equations φ G z=0)
    (regular : ∀ z ∈ S, ContDiffAt ℝ 1 (equations φ G) z ∧ Surjective (fderiv ℝ (equations φ G) z))
    (charts : ∀ z ∈ S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i))
    (hk : 0<k) (supercritical : k+1<(r+1)*(δ+1)) : HasCarrier (query φ '' S) := by
  apply projected level regular (fun z hz => (contDiffAt_secantMap (charts z hz)).comp z contDiffAt_fst)
  simp only [Config,Parameters,finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one,finrank_euclideanSpace]
  simp [Nat.add_mul,Nat.mul_add] at supercritical ⊢
  omega

open ExtraContactsPhysical ExtraContacts in
theorem physical_two_extra [Countable I] (hk : 0<k) (A : EmbeddedAtlas (Site δ) V I)
    (regular : ∀ (a : Fin (r+1) → I) (b : Fin 2 → I) (z : Two δ r (k+1)), z∈incidence A a b →
      let f := twoTests (fun i => patch A (a i)) (fun i => patch A (b i))
      ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z)) :
    HasCarrier (bad r V) := by
  apply HasCarrier.mono _ (covered A)
  apply countable
  intro a
  apply countable
  intro b
  exact two_extra hk _ _ _ (fun z h => h.2.2.2.2.2) (regular a b) (fun z h i =>
    ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
      ((A.chart (a i)).open_source.mem_nhds (h.1 i)))

open SubcriticalSecantsPhysical SubcriticalSecantsConstraints in
theorem physical_sphere_plane [Countable I] (hk : 0<k) (A : EmbeddedAtlas (Site δ) V I)
    (crit : k+1<(r+1)*(δ+1))
    (regular : ∀ (a : Fin (r+1)→I) (b : Fin (k+1)) z, z∈incidence A a b →
      ContDiffAt ℝ 1 (equations (maps A a) (SubcriticalSecantsCharts.chart b)) z ∧
      Surjective (fderiv ℝ (equations (maps A a) (SubcriticalSecantsCharts.chart b)) z)) :
    HasCarrier (bad r V) := by
  apply HasCarrier.mono _ (covered A)
  apply countable
  intro a
  apply countable
  intro b
  exact sphere_plane (fun z hz => hz.2.2) (regular a b)
    (fun z hz i => ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
      ((A.chart (a i)).open_source.mem_nhds (hz.1 i))) hk crit

end Crossings.IncidenceCarriers
