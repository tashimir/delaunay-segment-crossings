-- Transporting the geometric estimates at a change of contacts.
import Crossings.RigidRegular
import Crossings.InterfaceProposition
import Crossings.GenericInterfaceWalk

noncomputable section
namespace Crossings.SoCG.InterfaceTransport
open Set Metric Secant RegularManifold RegularContacts OrdinaryLocus RigidRegular
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem minimal_map (T : E ≃ₗᵢ[ℝ] F) {q : E} {A : Finset E} (h : MinimalRep q A) :
    MinimalRep (T q) (A.map T.toEquiv.toEmbedding) := by
  classical
  let i := T.toEquiv
  have hull (B : Finset E) : T '' convexHull ℝ (B : Set E) =
      convexHull ℝ (B.map i.toEmbedding : Set F) := by
    rw [Finset.coe_map]; exact hull_image T.toAffineIsometryEquiv _
  constructor
  · exact hull A ▸ mem_image_of_mem T h.1
  · intro B hB hb
    let C := B.map i.symm.toEmbedding
    have sub : C ⊆ A := Finset.map_symm_subset.mpr hB.subset
    have small : C ⊂ A := by
      apply ssubset_of_subset_of_ne sub
      intro eq
      have lt := Finset.card_lt_card hB
      have card := congrArg Finset.card eq
      simp only [C,Finset.card_map] at card lt
      omega
    apply h.2 C small
    apply T.injective.mem_set_image.mp
    rw [hull C]
    have id : C.map i.toEmbedding = B := by ext p; simp [C, Finset.mem_map_equiv]
    rwa [id]

theorem rank_map (T : E ≃ₗᵢ[ℝ] F) (V S : Set E) :
    Module.finrank ℝ (contactSpan (tangent (T '' V)) (T '' S)) =
      Module.finrank ℝ (contactSpan (tangent V) S) := by
  let L := T.toLinearEquiv
  let X := contactSpan (tangent V) S
  let Y := contactSpan (tangent (T '' V)) (T '' S)
  have h : X.map L.toLinearMap ≤ Y := contactSpan_map_le T.toAffineIsometryEquiv V S
  have k : Y.map L.symm.toLinearMap ≤ X := by
    have b := contactSpan_map_le T.symm.toAffineIsometryEquiv (T '' V) (T '' S)
    change Y.map L.symm.toLinearMap ≤ contactSpan (tangent (T.symm '' (T '' V))) (T.symm '' (T '' S)) at b
    have eq (A : Set E) : T.symm '' (T '' A) = A := T.toEquiv.symm_image_image A
    simpa only [eq] using b
  have e : X.map L.toLinearMap = Y := le_antisymm h (by
    intro y hy
    exact ⟨L.symm y,k ⟨y,hy,rfl⟩,L.apply_symm_apply y⟩)
  change Module.finrank ℝ Y = Module.finrank ℝ X
  rw [←e,LinearEquiv.finrank_map_eq]

section Data
variable {δ d : ℕ} {ι : Type*} {V : Set E}

structure End (A : EmbeddedAtlas (Site δ) V ι) (base : Finset E) where
  c : E
  r : ℝ
  nonneg : 0 ≤ r
  empty : Disjoint V (ball c r)
  p : V
  extra : (p:E) ∉ base
  contacts : V ∩ sphere c r = insert (p:E) (base:Set E)
  ordinary : ∀ x : V, (x:E) ∈ sphere c r → Ordinary A.chart (c,r) x

def End.move {A : EmbeddedAtlas (Site δ) V ι} {base : Finset E} (Z : End A base)
    (T : E ≃ₗᵢ[ℝ] Site d) :
    End (movedAtlas T.toAffineIsometryEquiv A) (base.map T.toEquiv.toEmbedding) := by
  classical
  let p := (T.toAffineIsometryEquiv.toHomeomorph.image V) Z.p
  refine ⟨T Z.c,Z.r,Z.nonneg,?_,p,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hy
    change dist (T x) (T Z.c) < Z.r at hy
    exact Set.disjoint_left.mp Z.empty hx (Metric.mem_ball.mpr ((T.dist_map x Z.c) ▸ hy))
  · change T (Z.p:E) ∉ _
    simpa [Finset.mem_map_equiv] using Z.extra
  · have h := contacts_image T.toAffineIsometryEquiv V Z.c Z.r
    change T '' (V ∩ sphere Z.c Z.r) = (T '' V) ∩ sphere (T Z.c) Z.r at h
    change (T '' V) ∩ sphere (T Z.c) Z.r = insert (T (Z.p:E)) (base.map T.toEquiv.toEmbedding : Set _)
    rw [←h,Z.contacts,Set.image_insert_eq,Finset.coe_map]; rfl
  · intro z hz
    let e := T.toAffineIsometryEquiv.toHomeomorph.image V
    obtain ⟨x,rfl⟩ := e.surjective z
    apply map_ordinary T.toAffineIsometryEquiv A
    exact Z.ordinary x (Metric.mem_sphere.mpr (by change dist (T (x:E)) (T Z.c)=Z.r at hz; simpa only [T.dist_map] using hz))

theorem common_window {r : ℕ} (T : E ≃ₗᵢ[ℝ] Site d) (A : EmbeddedAtlas (Site δ) V ι)
    (compact : IsCompact V) (hδ : 0<δ) (dim : d=(r+1)*(δ+1)) (q : E) (base : Finset E)
    (rep : MinimalRep q base) (card : base.card=r+1)
    (rank : Module.finrank ℝ (contactSpan (tangent V) (base : Set E)) = d-1)
    (L R : End A base) (ce : L.c≠R.c) (ex : L.p≠R.p) :
    InterfaceTheorem.CommonLocalWindow (T '' V) (T q) δ := by
  let l := L.move T
  let r' := R.move T
  have rk : Module.finrank ℝ (contactSpan (tangent (T '' V))
      (base.map T.toEquiv.toEmbedding : Set (Site d))) = d-1 := by
    rw [Finset.coe_map]; exact (rank_map T V (base:Set E)).trans rank
  apply InterfaceProposition.proposition_A_1_uniform (movedAtlas T.toAffineIsometryEquiv A)
    (compact.image T.continuous) hδ dim (T q) _ (minimal_map T rep) (by simpa using card) rk
    l.c r'.c l.r r'.r l.nonneg r'.nonneg (T.injective.ne ce) l.empty r'.empty l.p r'.p
    l.extra r'.extra _ l.contacts r'.contacts l.ordinary r'.ordinary
  exact (T.toAffineIsometryEquiv.toHomeomorph.image V).injective.ne ex

end Data

open MeasureTheory SamplingLaw RegularTheorem
theorem walk_from_window {δ d : ℕ} {V : Set (Site d)} (compact : IsCompact V)
    {q : Site d} (localEstimate : InterfaceTheorem.CommonLocalWindow V q δ) :
    ∃ r > (0:ℝ), closedBall q r ⊆ interior (convexHull ℝ V) ∧
      ∀ m M : ℝ, 0 < m → 0 < M → ∃ C > (0:ℝ), ∃ N : ℕ,
        ∀ (rule : Selection V d) (μ : Measure (Site d)) [IsProbabilityMeasure μ],
          OnSupport V δ μ m M → ∀ n ≥ N, ∀ a b : Site d, segment ℝ a b ⊆ closedBall q r →
            expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ))) := by
  rcases localEstimate with ⟨U,hU,hq,inside,window⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hq)
  refine ⟨r,hr,sub.trans inside,?_⟩
  intro m M hm hM
  apply MixedWindowWalk.compact_estimate compact.isClosed.measurableSet (isCompact_closedBall _ _)
  intro y hy
  exact GenericInterfaceWalk.good_of_localWindow ⟨U,hU,sub hy,inside,window m M hm hM⟩

end Crossings.SoCG.InterfaceTransport
