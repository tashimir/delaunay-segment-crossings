-- Dimensions of contact configurations for supporting balls.
import Crossings.GenericManifoldTheorem

noncomputable section
namespace Crossings.SoCG.ContactDimensions

open Set Function Filter Module MeasureTheory MeasureTheory.Measure Secant
open RegularManifold RegularContacts ExtraContacts
open scoped ENNReal ContDiff Topology

variable {δ k r : ℕ} {I : Type*} [Countable I] {V : Set (Site (k+1))}

private theorem union_bound {E J : Type*} [EMetricSpace E] [Countable J]
    {S : J → Set E} {B : ℝ≥0∞} (h : ∀ i, dimH (S i) ≤ B) : dimH (⋃ i, S i) ≤ B := by
  rw [dimH_iUnion]
  exact iSup_le h

theorem flat_queries (A : EmbeddedAtlas (Site (δ+1)) V I)
    (smooth : ∀ a, ContDiffOn ℝ 3 (ExtraContactsPhysical.patch A a) (A.chart a).source)
    (trans : FlatContactPhysical.Transverse A) (Q : Set (Site (k+1))) :
    dimH (OrdinaryLocus.exceptional A.chart Q) ≤ ((k-1 : ℕ) : ℝ≥0∞) := by
  apply (dimH_mono (FlatContactPhysical.covered A smooth Q)).trans
  refine union_bound fun rr => union_bound fun a => union_bound fun m => union_bound fun j => ?_
  let φ := fun i => ExtraContactsPhysical.patch A (a i)
  let S := FlatContactPhysical.incidence A a m j
  let f := FlatContactIncidence.equations φ m (FlatContactPhysical.direction j)
  let g := fun z : FlatContactIncidence.Config δ rr.val (k+1) => secantMap φ z.1
  have bound := SubcriticalSecantsIncidence.projected_fiber_dimH (S:=S) (f:=f) (g:=g)
    (fun _ hz => hz.2.2.2.2) (trans rr.val (by have := rr.isLt; omega) a m j)
    (fun z hz => (contDiffAt_secantMap (fun i =>
      ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
        ((A.chart (a i)).open_source.mem_nhds (hz.1 i)))).comp z contDiffAt_fst)
  apply bound.trans
  exact_mod_cast (show finrank ℝ (FlatContactIncidence.Config δ rr.val (k+1)) -
      finrank ℝ (FlatContactIncidence.Tests δ rr.val) ≤ k-1 by
    simp only [FlatContactIncidence.Config, FlatContactIncidence.Tests, Parameters, Jet, finrank_prod,
      Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.mul_one, finrank_euclideanSpace]
    simp [Nat.mul_add,Nat.add_mul]
    omega)

theorem two_extra_queries (A : EmbeddedAtlas (Site (δ+1)) V I)
    (tests : FixedEmbeddingTests.Tests A) (critical : k+1=(r+1)*((δ+1)+1)) :
    dimH (ExtraContactsPhysical.bad r V) ≤ ((k-1 : ℕ) : ℝ≥0∞) := by
  apply (dimH_mono (ExtraContactsPhysical.covered A)).trans
  refine union_bound fun a => union_bound fun b => ?_
  let φ := fun i => ExtraContactsPhysical.patch A (a i)
  let ψ := fun i => ExtraContactsPhysical.patch A (b i)
  let S := ExtraContactsPhysical.incidence A a b
  let g := fun z : Two (δ+1) r (k+1) => secantMap φ z.1
  have bound := SubcriticalSecantsIncidence.projected_fiber_dimH (S:=S) (f:=twoTests φ ψ) (g:=g)
    (fun _ hz => hz.2.2.2.2.2) (tests.twoExtra r critical a b)
    (fun z hz => (contDiffAt_secantMap (fun i =>
      ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
        ((A.chart (a i)).open_source.mem_nhds (hz.1 i)))).comp z contDiffAt_fst)
  apply bound.trans
  exact_mod_cast (show finrank ℝ (Two (δ+1) r (k+1)) - finrank ℝ (TwoTests (δ+1) r) ≤ k-1 by
    simp only [Two, TwoTests, Parameters, Jet, finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_one, finrank_euclideanSpace]
    simp [Nat.mul_add,Nat.add_mul]
    omega)

theorem coplanar_extra_queries (A : EmbeddedAtlas (Site (δ+1)) V I)
    (tests : FixedEmbeddingTests.Tests A) (critical : k+1=(r+1)*((δ+1)+1)) :
    dimH (CoplanarContactPhysical.bad r V) ≤ ((k-1 : ℕ) : ℝ≥0∞) := by
  apply (dimH_mono (CoplanarContactPhysical.covered A)).trans
  refine union_bound fun a => union_bound fun b => union_bound fun j => ?_
  let φ := fun i => ExtraContactsPhysical.patch A (a i)
  let S := CoplanarContactPhysical.incidence A a b j
  let g := fun z : Coplanar (δ+1) r (k+1) => secantMap φ z.1
  have bound := SubcriticalSecantsIncidence.projected_fiber_dimH (S:=S)
    (f:=CoplanarContactPhysical.tests A a b j) (g:=g)
    (fun _ hz => hz.2.2.2.2) (tests.coplanarExtra r critical a b j)
    (fun z hz => (contDiffAt_secantMap (fun i =>
      ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
        ((A.chart (a i)).open_source.mem_nhds (hz.1 i)))).comp z contDiffAt_fst)
  apply bound.trans
  exact_mod_cast (show finrank ℝ (Coplanar (δ+1) r (k+1)) -
      finrank ℝ (CoplanarTests (δ+1) r) ≤ k-1 by
    simp only [ExtraContacts.Coplanar, CoplanarTests, Parameters, Jet, finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_one, finrank_euclideanSpace]
    simp [Nat.add_mul,Nat.mul_add] at critical ⊢
    omega)

theorem deficient_queries (A : EmbeddedAtlas (Site (δ+1)) V I) (compact : IsCompact V)
    (tests : FixedEmbeddingTests.Tests A) (hr : r ≤ k+1) :
    let count := (r+1)*((δ+1)+1)
    let d := k+1
    dimH (SubcriticalSecantsPhysical.bad r V) ≤ ((d-1-(max d count-min d count) : ℕ) : ℝ≥0∞) ∧
      ((SubcriticalSecantsPhysical.bad r V).Nonempty → count ≤ 2*d-1) := by
  let B := SubcriticalSecantsPhysical.bad r V
  have low : dimH B ≤ (((r+1)*((δ+1)+1)-1 : ℕ) : ℝ≥0∞) := by
    have sub : B ⊆ SubcriticalSecants.secants r V := by
      rintro q ⟨_,_,F,_,hF,m,card,_⟩
      exact SubcriticalSecants.mem_secants_of_minimal m card (fun y hy => (hF hy).1)
    exact (dimH_mono sub).trans ((SubcriticalSecants.secants_dimH_le A compact r).trans_eq (by
      exact_mod_cast (show (r+1)*(δ+1)+r=(r+1)*((δ+1)+1)-1 by simp only [Nat.mul_add, Nat.mul_one]; omega)))
  by_cases hi : k+1 < (r+1)*((δ+1)+1)
  · have reg := tests.supercritical r hr hi
    have high : dimH B ≤ ((2*(k+1)-(r+1)*((δ+1)+1)-1 : ℕ) : ℝ≥0∞) := by
      apply (dimH_mono (SubcriticalSecantsPhysical.covered A)).trans
      refine union_bound fun a => union_bound fun b => ?_
      exact SubcriticalSecantsConstraints.query_dimH (fun _ hz => hz.2.2) (reg a b)
        (fun z hz i => ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
          ((A.chart (a i)).open_source.mem_nhds (hz.1 i)))
    constructor
    · apply high.trans
      exact_mod_cast (show 2*(k+1)-(r+1)*((δ+1)+1)-1 ≤ k+1-1-(max (k+1) ((r+1)*((δ+1)+1))-min (k+1) ((r+1)*((δ+1)+1))) by
        rw [max_eq_right hi.le, min_eq_left hi.le]; omega)
    · rintro ⟨q,hq⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp (SubcriticalSecantsPhysical.covered A hq)
      obtain ⟨b,z,hz,_⟩ := mem_iUnion.mp ha
      have rank := LinearMap.finrank_le_finrank_of_surjective (f:=(fderiv ℝ
        (SubcriticalSecantsConstraints.equations (SubcriticalSecantsPhysical.maps A a)
          (SubcriticalSecantsCharts.chart b)) z).toLinearMap) (reg a b z hz).2
      simp only [SubcriticalSecantsConstraints.Config,
        Parameters, finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one, finrank_euclideanSpace] at rank
      simp [Nat.mul_add,Nat.add_mul] at rank ⊢
      omega
  · constructor
    · apply low.trans
      exact_mod_cast (show ((r+1)*((δ+1)+1))-1 ≤ k+1-1-(max (k+1) ((r+1)*((δ+1)+1))-min (k+1) ((r+1)*((δ+1)+1))) by
        rw [max_eq_left (by omega), min_eq_right (by omega)]
        have pos : 0<(r+1)*((δ+1)+1) := by positivity
        omega)
    · intro _
      omega

theorem nonresonant (A : EmbeddedAtlas (Site (δ+1)) V I) (compact : IsCompact V)
    (dim : δ+1<k+1) (nodiv : ¬ ((δ+1)+1) ∣ (k+1))
    (smooth : ∀ a, ContDiffOn ℝ 3 (ExtraContactsPhysical.patch A a) (A.chart a).source)
    (tests : FixedEmbeddingTests.Tests A) :
    μH[(k:ℝ)] (interior (convexHull ℝ V) \ regular A)=0 ∧
      ∀ᵐ ab : Site (k+1) × Site (k+1) ∂(volume.prod volume),
        ab.1∈interior (convexHull ℝ V) → ab.2∈interior (convexHull ℝ V) →
          segment ℝ ab.1 ab.2 ⊆ regular A := by
  have eqn : GeometricInterfaceWalk.classified A = regular A := by
    ext q
    constructor
    · rintro (mem | other)
      · exact mem
      · obtain ⟨iface⟩ := (show Nonempty (GeometricInterfaceWalk.PhysicalInterface A q) from other)
        exact False.elim (nodiv ⟨iface.r+1,by rw [mul_comm]; exact iface.resonance⟩)
    · exact Or.inl
  have null := GenericClassification.unclassified_null A compact (Nat.succ_pos _) dim
    (FixedEmbeddingTests.carriers (by omega) A smooth tests)
  rw [eqn] at null
  exact ⟨null,ae_segment_subset_of_hausdorff_null isOpen_interior
    (convex_convexHull ℝ V).interior (isOpen_regular A compact) null⟩

end Crossings.SoCG.ContactDimensions
