-- A generic empty sphere has at most d+1 contacts.
import Crossings.SoCG.ContactDimensionsGeneric

noncomputable section
namespace Crossings.SoCG.ContactMultiplicity

open Set Function Filter Module Secant ExtraContacts SmoothEmbeddingSpace GlobalIncidenceFields
  GlobalIncidenceFieldsContinuity ResidualChartBlocks GenericManifoldTheorem
open scoped Topology Manifold ContDiff

variable {I X : Type*} [TopologicalSpace X] {δ k r : ℕ}
    (C : I → OpenPartialHomeomorph (Site (δ+1)) X)

private def allTwo (a : Fin (r+1) → I) (b : Fin 2 → I) :
    Analysis (ContactDomains.two (k:=k) C a b) (fun (m : Map C (Site (k+1))) =>
      twoTests (fun i u => m.f (C (a i) u)) (fun i u => m.f (C (b i) u))) := by
  refine { values := ?_, derivatives := ?_,
           variation := fun t => twoVariation t.1 a b t.2,
           fields := ?_, realizes := ?_, along := ?_ }
  · intro m z h
    exact (two_joint Subtype.val continuous_subtype_val a b m z
      (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j))).value
  · intro m z h
    exact (two_joint Subtype.val continuous_subtype_val a b m z
      (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j))).derivative
  · intro m z h _ Y
    exact two_variation_cont a b Y m z (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j))
  · intro m z h eq
    refine two_surjective m a b z (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j)) ?_ eq
    intro u v same
    apply h.2
    apply m.property.1.injective
    cases u <;> cases v <;> exact same
  · intro m N Y t p eq z h _
    obtain ⟨S,D⟩ := IncidenceFamilyJetsTwo.along a b m.val Y t z
      (fun j => h.1 (.inl j)) (fun j => h.1 (.inr j))
    rw [←eq] at D
    exact ⟨S,D⟩

private abbrev Reduced (δ k : ℕ) :=
  (Fin (k+1) → Site δ) × ((Fin 2 → Site δ) × (Site (k+1) × ℝ))

private theorem no_full_rank {φ : Fin (k+1) → Site δ → Site (k+1)} {ψ : Fin 2 → Site δ → Site (k+1)}
    (u : Fin (k+1) → Site δ) (v : Fin 2 → Site δ) (c : Site (k+1)) (R : ℝ)
    (reg : ContDiffAt ℝ 1 (twoTests φ ψ) ((u,0),v,c,R) ∧
      Surjective (fderiv ℝ (twoTests φ ψ) ((u,0),v,c,R))) : False := by
  let insert : Reduced δ k → Two δ k (k+1) := fun w => ((w.1,0),w.2)
  let drop : Two δ k (k+1) → Reduced δ k := fun z => (z.1.1,z.2)
  let g := twoTests φ ψ ∘ insert
  let z : Two δ k (k+1) := ((u,0),v,c,R)
  have eq : twoTests φ ψ = g ∘ drop := rfl
  have insertD : DifferentiableAt ℝ insert (drop z) := by dsimp [insert]; fun_prop
  have dropD : DifferentiableAt ℝ drop z := by dsimp [drop]; fun_prop
  have dtest : DifferentiableAt ℝ (twoTests φ ψ) (insert (drop z)) := reg.1.differentiableAt (by norm_num)
  have dg : DifferentiableAt ℝ g (drop z) := dtest.comp (drop z) insertD
  have deriv_eq : fderiv ℝ (twoTests φ ψ) z =
      (fderiv ℝ g (drop z)).comp (fderiv ℝ drop z) := by
    calc _ = fderiv ℝ (g ∘ drop) z := congrArg (fun f => fderiv ℝ f z) eq
         _ = _ := fderiv_comp _ dg dropD
  have onto : Surjective (fderiv ℝ g (drop z)) := by
    intro t
    obtain ⟨x,h⟩ := reg.2 t
    change fderiv ℝ (twoTests φ ψ) z x=t at h
    exact ⟨fderiv ℝ drop z x, by rw [deriv_eq] at h; exact h⟩
  have rank := LinearMap.finrank_le_finrank_of_surjective
    (f:=(fderiv ℝ g (drop z)).toLinearMap) onto
  simp only [Reduced, TwoTests, Jet, finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_one, finrank_euclideanSpace] at rank
  simp [Nat.add_mul,Nat.mul_add] at rank
  omega

def ContactBound {d : ℕ} (V : Set (Site d)) : Prop :=
  ∀ (c : Site d) (R : ℝ), Disjoint V (Metric.ball c R) →
    ∀ F : Finset (Site d), (F : Set (Site d)) ⊆ V ∩ Metric.sphere c R → F.card ≤ d+1

private theorem chart_bound [Countable I] [T2Space X] [CompactSpace X]
    (cover : ∀ x, ∃ i, x∈(C i).target) :
    ∀ᶠ p in residual (Embeddings C (Site (k+1))), ContactBound (range p.val.f) := by
  have all := eventually_countable_forall.mpr fun a : Fin (k+1) → I =>
    eventually_countable_forall.mpr fun b : Fin 2 → I =>
    residual_on_open cover (ContactDomains.two_open (k:=k) C a b) (allTwo C a b)
  filter_upwards [all] with p allp
  let A := ContactDomains.imageAtlas C cover p
  intro c R empty F sub
  by_contra! ge
  obtain ⟨T,hT,nT⟩ := Finset.exists_subset_card_eq (s:=F) (n:=k+3) (by omega)
  let lab : Fin (k+1) ⊕ Fin 2 ≃ T := Fintype.equivOfCardEq (by simp [nT])
  let P (i) : range p.val.f := ⟨(lab i).val,(sub (hT (lab i).property)).1⟩
  have inj : Injective (fun i => (P i : Site (k+1))) :=
    fun _ _ h => lab.injective (Subtype.ext h)
  have contacts i : (P i : Site (k+1)) ∈ Metric.sphere c R := (sub (hT (lab i).property)).2
  choose idx hidx using fun i => A.cover (P i)
  let x i := (A.chart (idx i)).symm (P i)
  have src i : x i ∈ (A.chart (idx i)).source := (A.chart (idx i)).map_target (hidx i)
  have restore i : ExtraContactsPhysical.patch A (idx i) (x i)=(P i:Site (k+1)) :=
    congrArg Subtype.val ((A.chart (idx i)).right_inv (hidx i))
  let a (i : Fin (k+1)) := idx (.inl i)
  let b (i : Fin 2) := idx (.inr i)
  let u (i : Fin (k+1)) := x (.inl i)
  let v (i : Fin 2) := x (.inr i)
  let z : Two (δ+1) k (k+1) := ((u,0),v,c,R)
  have jets i := FlatContactPhysical.zero_at_contact A (idx i) (src i) empty
    ((restore i).symm ▸ contacts i)
  have inc : z∈ExtraContactsPhysical.incidence A a b := by
    refine ⟨fun i => src (.inl i), fun i => src (.inr i), ?_, ?_, ?_, ?_⟩
    · intro i j h
      exact Sum.inl.inj (inj ((restore (.inl i)).symm.trans (h.trans (restore (.inl j)))))
    · intro i j h
      exact Sum.inr.inj (inj ((restore (.inr i)).symm.trans (h.trans (restore (.inr j)))))
    · intro i j h
      exact Sum.inr_ne_inl (inj ((restore (.inr i)).symm.trans (h.trans (restore (.inl j)))))
    · exact Prod.ext (funext fun i => jets (.inl i)) (funext fun i => jets (.inr i))
  obtain ⟨domain,zero⟩ := (ContactDomains.two_incidence C cover p a b z).mp inc
  exact no_full_rank u v c R (allp a b z domain zero)

theorem generic_contact_bound {δ k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Site (δ+1)) M] [IsManifold 𝓘(ℝ,Site (δ+1)) ∞ M] :
    ∀ᶠ p in residual (SmoothEmbedding (δ+1) (k+1) M), ContactBound (range p.f) := by
  let U := chart (δ:=δ+1) (S:=centers (δ+1) M)
  let e : SmoothEmbedding (δ+1) (k+1) M ≃ₜ Embeddings U (Site (k+1)) := coordinateHomeomorph
  have generic := chart_bound (k:=k) U (covers (δ:=δ+1))
  obtain ⟨sets,op,dense,count,sub⟩ := mem_residual_iff.mp generic
  let _ : Countable sets := count
  have every : ∀ᶠ p in residual (SmoothEmbedding (δ+1) (k+1) M), ∀ t : sets, e p∈t.val :=
    eventually_countable_forall.mpr fun t => residual_of_dense_open
      ((op _ t.property).preimage e.continuous) ((dense _ t.property).preimage e.isOpenMap)
  filter_upwards [every] with p hp
  exact sub (a:=e p) (fun t ht => hp ⟨t,ht⟩)

end Crossings.SoCG.ContactMultiplicity
