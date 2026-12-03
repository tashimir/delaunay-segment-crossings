-- Classification of physical support configurations outside the exceptional incidences.
import Crossings.CommonInterfaceDomain
import Crossings.InterfaceFromIncidence
import Crossings.CoplanarContactPhysical

noncomputable section

namespace Crossings.GenericClassification

open Set Metric MeasureTheory MeasureTheory.Measure Secant RegularManifold RegularContacts
open SupportFamily OrdinaryLocus IncidenceCarriers GeometricInterfaceWalk
open scoped InnerProductSpace

variable {δ k : ℕ} {I : Type*} {V : Set (Site (k+1))}

def badAt (δ r : ℕ) (V : Set (Site (k+1))) : Set (Site (k+1)) :=
  if (r+1)*(δ+1)<k+1 then SubcriticalSecants.secants r V
  else if k+1<(r+1)*(δ+1) then SubcriticalSecantsPhysical.bad r V
  else SubcriticalSecants.deficient r V ∪ (ExtraContactsPhysical.bad r V ∪ CoplanarContactPhysical.bad r V)

def exceptionalSet (A : EmbeddedAtlas (Site δ) V I) : Set (Site (k+1)) :=
  OrdinaryLocus.exceptional A.chart univ ∪ ⋃ r : ℕ, badAt δ r V

private theorem singleton_nonspanning (A : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
    (dim : δ<k+1) {q : Site (k+1)} (mem : q∈V) :
    contactSpan (tangent V) ({q}:Set (Site (k+1)))≠⊤ := by
  have eq : contactSpan (tangent V) ({q}:Set (Site (k+1))) = tangent V q := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v (⟨x,hx,y,hy,rfl⟩ | ht)
      · rw [show x=q from hx,show y=q from hy,sub_self]
        exact zero_mem _
      · simpa using ht
    · intro v hv
      exact Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨mem_singleton _,hv⟩⟩))
  intro top
  rw [eq] at top
  have hd := (TangentIncidence.isClosed_tangent_incidence compact.isClosed (tangent V)
    (canonical_atlas A)).2 q mem
  rw [top,finrank_top,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at hd
  omega

private theorem in_span_of_normal_zero (W : Submodule ℝ (Site (k+1)))
    (rk : Module.finrank ℝ W=k) {ν v : Site (k+1)} (normal : ν∈Wᗮ)
    (unit : ‖ν‖=1) (zero : ⟪ν,v⟫_ℝ=0) : v∈W := by
  have hd := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin,rk] at hd
  have one : Module.finrank ℝ Wᗮ=1 := by omega
  have nz : ν≠0 := fun h => by simp [h] at unit
  have line := eq_span_singleton_of_mem_of_finrank_eq_one one normal nz
  rw [←W.orthogonal_orthogonal,line,Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact zero

theorem classified_of_not_exceptional (A : EmbeddedAtlas (Site δ) V I)
    (compact : IsCompact V) (dim : δ<k+1) {q : Site (k+1)}
    (inside : q∈interior (convexHull ℝ V)) (good : q∉exceptionalSet A) :
    q∈classified A := by
  classical
  have ordinary (c : Site (k+1)) (R : ℝ) (h : (q,c,R)∈family V univ)
      (p : V) (hp : (p:Site (k+1))∈sphere c R) : Ordinary A.chart (c,R) p := by
    by_contra bad
    exact good (Or.inl ⟨c,R,h,p,hp,bad⟩)
  have avoid (r : ℕ) : q∉badAt δ r V := fun hb => good (Or.inr (mem_iUnion.mpr ⟨r,hb⟩))
  by_cases fail : ∃ (c : Site (k+1)) (R : ℝ) (F : Finset (Site (k+1))),
      Disjoint V (ball c R) ∧ (F:Set _)⊆V ∩ sphere c R ∧ MinimalRep q F ∧ contactSpan (tangent V) (F:Set _)≠⊤
  · obtain ⟨c,R,F,empty,sites,minrep,nontop⟩ := fail
    have ne : F.card ≠ 0 := by
      intro h
      have hh := minrep.1
      simp [Finset.card_eq_zero.mp h] at hh
    let r := F.card-1
    have card : F.card=r+1 := by dsimp [r]; omega
    have FV : (F:Set (Site (k+1)))⊆V := fun x hx => (sites hx).1
    have lo : ¬ (r+1)*(δ+1)<k+1 := by
      intro lt
      exact avoid r (by simpa [badAt,lt] using SubcriticalSecants.mem_secants_of_minimal minrep card FV)
    have hi : ¬ k+1<(r+1)*(δ+1) := by
      intro lt
      apply avoid r
      simp [badAt,lo,lt]
      exact ⟨c,R,F,empty,sites,minrep,card,nontop⟩
    have crit : k+1=(r+1)*(δ+1) := by omega
    have excl : q∉SubcriticalSecants.deficient r V ∪ (ExtraContactsPhysical.bad r V ∪ CoplanarContactPhysical.bad r V) := by
      simpa [badAt,lo,hi] using avoid r
    let W := contactSpan (tangent V) (F:Set (Site (k+1)))
    have rk : Module.finrank ℝ W=k := by
      have upper := Submodule.finrank_lt nontop
      change Module.finrank ℝ W < Module.finrank ℝ (Site (k+1)) at upper
      rw [finrank_euclideanSpace_fin] at upper
      have lower : ¬ Module.finrank ℝ W < k := by
        intro h
        exact excl (Or.inl ⟨F,minrep,card,FV,by simpa using h⟩)
      omega
    right
    apply InterfaceFromIncidence.physical A compact inside minrep card crit rk empty sites
    · intro z t he hs p hp
      have ht : 0≤t := by
        have hh : dist (p:Site (k+1)) z=t := hp
        exact hh ▸ dist_nonneg
      have hsub : (F:Set (Site (k+1)))⊆V ∩ sphere z t := fun w hw => ⟨FV hw,hs hw⟩
      exact ordinary z t ⟨mem_univ _,ht,he,convexHull_mono hsub minrep.1⟩ p hp
    · intro z t he hs x hx y hy
      by_contra diff
      have hsub : (F:Set (Site (k+1)))⊆V ∩ sphere z t := fun w hw => ⟨FV hw,hs hw⟩
      exact excl (Or.inr (Or.inl ⟨z,t,F,he,hsub,minrep,card,x,hx,y,hy,diff⟩))
    · intro z t he hs y hy yout p hp ν normal unit zero
      have hsub : (F:Set (Site (k+1)))⊆V ∩ sphere z t := fun w hw => ⟨FV hw,hs hw⟩
      exact excl (Or.inr (Or.inr ⟨z,t,F,he,hsub,minrep,card,nontop,p,hp,y,⟨hy,yout⟩,
        in_span_of_normal_zero W rk normal unit zero⟩))
  · left
    refine ⟨inside,?_,?_⟩
    · intro mem
      apply fail
      have minrep : MinimalRep q {q} := by
        constructor
        · simp
        · intro S hS
          simp [Finset.eq_empty_of_ssubset_singleton hS]
      exact ⟨q,0,{q},by simp,by simpa using mem,minrep,by simpa using singleton_nonspanning A compact dim mem⟩
    · intro c R h
      refine ⟨ordinary c R h,?_⟩
      intro F hs hm
      by_contra nontop
      exact fail ⟨c,R,F,h.2.2.1,hs,hm,nontop⟩

structure PhysicalCarriers (A : EmbeddedAtlas (Site δ) V I) : Prop where
  flat : HasCarrier (OrdinaryLocus.exceptional A.chart univ)
  supercritical : ∀ r : ℕ, k+1<(r+1)*(δ+1) → HasCarrier (SubcriticalSecantsPhysical.bad r V)
  twoExtra : ∀ r : ℕ, k+1=(r+1)*(δ+1) → HasCarrier (ExtraContactsPhysical.bad r V)
  coplanarExtra : ∀ r : ℕ, k+1=(r+1)*(δ+1) → HasCarrier (CoplanarContactPhysical.bad r V)

theorem exceptional_null (A : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
    (hδ : 0<δ) (carriers : PhysicalCarriers A) : μH[(k:ℝ)] (exceptionalSet A)=0 := by
  apply measure_union_null carriers.flat.null
  apply measure_iUnion_null_iff.mpr
  intro r
  unfold badAt
  split_ifs with low high
  · exact (IncidenceCarriers.low A compact low).null
  · exact (carriers.supercritical r high).null
  · have critical : k+1=(r+1)*(δ+1) := by omega
    exact measure_union_null (IncidenceCarriers.deficient A compact hδ critical).null
      (measure_union_null (carriers.twoExtra r critical).null (carriers.coplanarExtra r critical).null)

theorem unclassified_null (A : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
    (hδ : 0<δ) (dim : δ<k+1) (carriers : PhysicalCarriers A) :
    μH[(k:ℝ)] (interior (convexHull ℝ V) \ classified A) = 0 := by
  apply measure_mono_null _ (exceptional_null A compact hδ carriers)
  intro q h
  by_contra hq
  exact h.2 (classified_of_not_exceptional A compact dim h.1 hq)

theorem common_open_walk [Nonempty V] (A : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
    (hδ : 0<δ) (dim : δ<k+1) (carriers : PhysicalCarriers A) :
    ∃ G : Set (Site (k+1)), IsOpen G ∧ G⊆interior (convexHull ℝ V) ∧
      μH[(k:ℝ)] (interior (convexHull ℝ V) \ G)=0 ∧
      (∀ Q ⊆ G, IsCompact Q → ∀ m M : ℝ, 0<m → 0<M →
        ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection V (k+1))
          (μ : Measure (Site (k+1))) [IsProbabilityMeasure μ], SamplingLaw.OnSupport V δ μ m M →
          ∀ n ≥ N, ∀ a b : Site (k+1), segment ℝ a b ⊆ Q →
            RegularTheorem.expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ)))) ∧
      ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume),
        p.1 ∈ interior (convexHull ℝ V) → p.2 ∈ interior (convexHull ℝ V) →
        segment ℝ p.1 p.2 ⊆ G ∧ PairEstimate V δ p.1 p.2 := by
  have h := unclassified_null A compact hδ dim carriers
  refine ⟨CommonInterfaceDomain.domain A,CommonInterfaceDomain.domain_isOpen A compact,
    CommonInterfaceDomain.domain_subset_interior A,
    measure_mono_null (sdiff_subset_sdiff_right (CommonInterfaceDomain.classified_subset_domain A compact hδ)) h,
    ?_,CommonInterfaceDomain.ae_segment_bound A compact hδ h⟩
  intro Q sub hc m M hm hM
  exact CommonInterfaceDomain.compact_bound A compact hδ hc sub hm hM

end Crossings.GenericClassification
