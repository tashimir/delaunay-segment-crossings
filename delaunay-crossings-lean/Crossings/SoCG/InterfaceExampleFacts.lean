-- Supporting-ball geometry of the surface with a change of contacts.
import Crossings.SoCG.InterfaceExampleRank
noncomputable section
namespace Crossings.SoCG.InterfaceExample
open Set Metric Real RegularContacts RegularManifold MovingProfileGeometry
open Secant (Site)

def baseFin (m : ℕ) : Finset (Ambient m) := by classical exact {pole m 1,pole m (-1)}
theorem base_coe (m : ℕ) : (baseFin m : Set _) = poles m := by simp [baseFin,poles]
theorem card_poles (m : ℕ) : (baseFin m).card=2 := by
  have h : pole m 1 ≠ pole m (-1) := by
    intro e
    have bad := congrArg (fun z : Ambient m => z.ofLp.1.ofLp.1) e
    change (1:ℝ) = -1 at bad
    norm_num at bad
  simp [baseFin,h]

theorem minimal_poles (m : ℕ) : MinimalRep (0:Ambient m) (baseFin m) := by
  have ne (s : ℝ) (h : s≠0) : (0:Ambient m) ≠ pole m s := by
    intro e
    exact h (show (0:ℝ)=s from congrArg (fun z : Ambient m => z.ofLp.1.ofLp.1) e).symm
  constructor
  · rw [base_coe,mean_poles m]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (show pole m 1∈poles m from Or.inl rfl))
      (subset_convexHull ℝ _ (show pole m (-1)∈poles m from Or.inr rfl))
      (by norm_num) (by norm_num) (by norm_num)
  · intro T hT hit
    have find (s t : ℝ) (nt : t≠0) (inc : (T : Set _) ⊆ {pole m s,pole m t}) : pole m s ∈ T := by
      by_contra no
      have single : (T : Set _) ⊆ {pole m t} := by
        intro z hz
        rcases inc hz with he|he
        · exact (no (he ▸ hz)).elim
        · exact he
      exact ne t nt (by simpa using convexHull_mono single hit)
    have inc : (T : Set _) ⊆ poles m := by
      rw [← base_coe]
      exact Finset.coe_subset.mpr hT.1
    have p := find 1 (-1) (by norm_num) inc
    have q := find (-1) 1 (by norm_num) (by rw [Set.pair_comm]; exact inc)
    apply hT.2
    intro z hz
    simp [baseFin] at hz
    rcases hz with rfl|rfl <;> assumption

theorem rank_poles (m : ℕ) :
    Module.finrank ℝ (contactSpan (tangent (imageG m)) (baseFin m : Set _))=
      Module.finrank ℝ (Ambient m)-1 := by
  rw [base_coe,span_eq_horizontal]
  let f := (verticalMap m).toLinearMap
  have sur : Function.Surjective f := fun t => ⟨axis m t,rfl⟩
  have rk := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self] at rk
  change Module.finrank ℝ f.ker = _
  omega

theorem end_contacts (m : ℕ) {s : ℝ} (hs : s=1 ∨ s= -1) :
    imageG m ∩ sphere (axis m (2*s)) (radius (2*s)) =
      insert (point 0 (s • unit m)) (poles m) := by
  ext z
  constructor
  · rintro ⟨⟨x,u,leaf,rfl⟩,hit⟩
    have h : u=0 ∨ u 0=s := by
      rcases hs with rfl|rfl
      · exact (plus_contact_iff leaf).mp (by simpa using hit)
      · exact (minus_contact_iff leaf).mp (by simpa using hit)
    rcases h with rfl|h
    · right
      have eh : x^2=1 := by simpa using leaf
      have xsign : x=1 ∨ x= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using eh : x^2=(1:ℝ)^2)
      rcases xsign with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · left
      rcases hs with rfl|rfl
      · obtain ⟨rfl,rfl⟩ := unit_rigidity leaf h
        simp
      · have nl : x^2+‖-u‖^2=1 := by simpa using leaf
        have nc : (-u) 0=1 := by simp [h]
        obtain ⟨rfl,un⟩ := unit_rigidity nl nc
        have uu : u= -unit m := by rw [← un,neg_neg]
        simp [uu]
  · rintro (rfl|h)
    · have un : ‖s • unit m‖=1 := by rcases hs with rfl|rfl <;> simp [unit_norm]
      have leaf : (0:ℝ)^2+‖s • unit m‖^2=1 := by simp [un]
      refine ⟨⟨0,_,leaf,rfl⟩,?_⟩
      rcases hs with rfl|rfl
      · simpa only [mul_one] using (plus_contact_iff leaf).2 (.inr (by simp [unit_coord]))
      · simpa only [mul_neg_one] using (minus_contact_iff leaf).2 (.inr (by simp [unit_coord]))
    · rcases h with rfl|h
      · exact pole_contact m (by norm_num) _
      · rw [mem_singleton_iff.mp h]; exact pole_contact m (by norm_num) _

theorem extra_not_pole (m : ℕ) (s : ℝ) : point 0 (s • unit m) ∉ (baseFin m) := by
  intro h
  simp [baseFin] at h
  rcases h with h|h <;>
    have hz := congrArg (fun z : Ambient m => z.ofLp.1.ofLp.1) h
  · change (0:ℝ)=1 at hz; norm_num at hz
  · change (0:ℝ)= -1 at hz; norm_num at hz

theorem centres_segment (m : ℕ) :
    {c | ∃ R, ((0:Ambient m),c,R)∈SupportFamily.family (imageG m) univ} =
      segment ℝ (axis m (-2)) (axis m 2) := by
  let L : ℝ →ₗ[ℝ] Ambient m := ((WithLp.prodContinuousLinearEquiv 2 ℝ (Base m) ℝ).symm.toContinuousLinearMap.comp
     (ContinuousLinearMap.inr ℝ (Base m) ℝ)).toLinearMap
  change _=segment ℝ (L.toAffineMap (-2)) (L.toAffineMap 2)
  rw [← image_segment ℝ L.toAffineMap,segment_eq_Icc (by norm_num : (-2:ℝ)≤2)]
  ext c
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨t,ht,hc,_⟩ := centres hR
    exact ⟨t,ht,hc.symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨radius t,(supporting_axis_iff m t).mpr ht⟩

end Crossings.SoCG.InterfaceExample
