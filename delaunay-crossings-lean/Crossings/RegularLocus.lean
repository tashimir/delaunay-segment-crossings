-- A deficient minimal contact representation cannot enter an interior regular query as a limit of supported queries.
import Crossings.FrameRealization
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

namespace Crossings.RegularLocus

open Set Metric Crossings.SupportFamily Crossings.RegularContacts Crossings.FrameBundle
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def exceptional (V Q : Set E) (T : E → Submodule ℝ E) : Set E :=
  {q | ∃ c r, (q,c,r) ∈ family V Q ∧ ∃ A : Finset E, ↑A ⊆ V ∩ sphere c r ∧
    MinimalRep q A ∧ contactSpan T A ≠ ⊤}

private def certificate {V Q : Set E} {δ : ℕ} (T : E → Submodule ℝ E) :
    Set (Config V Q (Module.finrank ℝ E+1) δ × E) :=
  {p | p.1 ∈ admissible T ∧ p.2 ∈ sphere 0 1 ∧
    (∀ i j, ⟪(p.1.2.1 i:E) - p.1.2.1 j, p.2⟫_ℝ = 0) ∧
    (∀ i j, ⟪(p.1.2.2.2 i j:E), p.2⟫_ℝ = 0)}

private theorem certificate_compact {V Q : Set E} (hV : IsCompact V) (hQ : IsCompact Q)
    (hi : Q ⊆ interior (convexHull ℝ V)) (T : E → Submodule ℝ E)
    (hT : IsClosed {p : E × E | p.1 ∈ V ∧ p.2 ∈ T p.1}) (δ : ℕ) :
    IsCompact (certificate (V:=V) (Q:=Q) (δ:=δ) T) := by
  let B := Config V Q (Module.finrank ℝ E+1) δ
  let L := {p : B × E | (∀ i j, ⟪(p.1.2.1 i:E) - p.1.2.1 j, p.2⟫_ℝ = 0) ∧
    (∀ i j, ⟪(p.1.2.2.2 i j:E), p.2⟫_ℝ = 0)}
  have hL : IsClosed L := by
    dsimp [L,B]; simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const)
  have eqn : certificate (V:=V) (Q:=Q) (δ:=δ) T =
      (admissible T ×ˢ sphere 0 1) ∩ L := Set.ext fun _ => and_assoc.symm
  rw [eqn]
  exact ((isCompact_admissible hV hQ hi T hT _ δ).prod (isCompact_sphere _ _)).inter_right hL

private theorem query_image {V Q : Set E} (T : E → Submodule ℝ E) (δ : ℕ)
    (hd : ∀ x ∈ V, Module.finrank ℝ (T x) = δ) :
    exceptional V Q T = (fun p => p.1.1.val.1) '' certificate (V:=V) (Q:=Q) (δ:=δ) T := by
  classical
  ext q
  constructor
  · rintro ⟨c,r,hf,A,hA,hmin,hdef⟩
    let s : family V Q := ⟨(q,c,r),hf⟩
    obtain ⟨z,hz,hs,hP,_⟩ := Crossings.FrameRealization.exists_admissible_within T δ hd s hA hmin.1
    let W := contactSpan T A
    have hW : Wᗮ ≠ ⊥ := fun he => hdef ((Submodule.orthogonal_eq_bot_iff).mp he)
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ Wᗮ := Wᗮ.smul_mem _ hv
    have hu1 : u ∈ sphere (0:E) 1 := mem_sphere_zero_iff_norm.mpr (by
      simp [u,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)])
    have hx (i) : (z.2.1 i:E) ∈ A := hP (mem_range_self i)
    refine ⟨(z,u),⟨hz,hu1,?_,?_⟩,by change z.1.val.1 = q; rw [hs]⟩
    · exact fun i j => W.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Or.inl ⟨_,hx i,_,hx j,rfl⟩)) hu
    · exact fun i j => W.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hx i,hz.2.2.2.1 i j⟩⟩))) hu
  · rintro ⟨⟨z,v⟩,⟨hz,hv,hch,ht⟩,rfl⟩
    let P := range (fun i => (z.2.1 i:E))
    have hq : z.1.val.1 ∈ convexHull ℝ P := by
      rw [← hz.2.2.1]
      exact (convex_convexHull ℝ P).sum_mem (fun i _ => (z.2.2.1 i).property.1) hz.2.1
        (fun i _ => subset_convexHull ℝ P (mem_range_self i))
    obtain ⟨A,hA,hmin,_⟩ := minimal_subset hq
    refine ⟨z.1.val.2.1,z.1.val.2.2,z.1.property,A,?_,hmin,?_⟩
    · exact hA.trans (by rintro _ ⟨i,rfl⟩; exact ⟨(z.2.1 i).property,hz.1 i⟩)
    let H := (ℝ ∙ v)ᗮ
    have mv (x : E) : x ∈ H ↔ ⟪x,v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left
    have hspan : contactSpan T A ≤ H := by
      apply Submodule.span_le.mpr
      rintro _ (⟨x,hx,y,hy,rfl⟩ | htang)
      · obtain ⟨i,rfl⟩ := hA hx
        obtain ⟨j,rfl⟩ := hA hy
        exact (mv _).mpr (hch i j)
      · obtain ⟨x,hx⟩ := mem_iUnion.mp htang
        obtain ⟨hxA,hy⟩ := mem_iUnion.mp hx
        obtain ⟨i,rfl⟩ := hA hxA
        let b := fun j => (z.2.2.2 i j:E)
        have hsub : Submodule.span ℝ (range b) ≤ T (z.2.1 i) :=
          Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hz.2.2.2.1 i j)
        have heq := Submodule.eq_of_le_of_finrank_eq hsub (show
            Module.finrank ℝ (Submodule.span ℝ (range b)) = Module.finrank ℝ (T (z.2.1 i)) by
          rw [finrank_span_eq_card (hz.2.2.2.2 i).linearIndependent, Fintype.card_fin, hd _ (z.2.1 i).property])
        have incl : Submodule.span ℝ (range b) ≤ H := Submodule.span_le.mpr (by
          rintro _ ⟨j,rfl⟩; exact (mv _).mpr (ht i j))
        exact incl (heq ▸ hy)
    intro htop
    rw [htop] at hspan
    have hv0 := inner_self_eq_zero.mp ((mv v).mp (hspan (Submodule.mem_top)))
    have hvn := mem_sphere_zero_iff_norm.mp hv
    simp [hv0] at hvn

theorem isCompact_exceptional {V Q : Set E} (hV : IsCompact V) (hQ : IsCompact Q)
    (hi : Q ⊆ interior (convexHull ℝ V)) (T : E → Submodule ℝ E)
    (hT : IsClosed {p : E × E | p.1 ∈ V ∧ p.2 ∈ T p.1}) (δ : ℕ)
    (hd : ∀ x ∈ V, Module.finrank ℝ (T x) = δ) : IsCompact (exceptional V Q T) := by
  rw [query_image T δ hd]
  exact (certificate_compact hV hQ hi T hT δ).image (by fun_prop)

omit [FiniteDimensional ℝ E] in
theorem exceptional_restrict (V Q : Set E) (T : E → Submodule ℝ E) :
    exceptional V Q T = Q ∩ exceptional V univ T := by
  ext q
  constructor
  · rintro ⟨c,r,hf,h⟩
    exact ⟨hf.1,c,r,⟨mem_univ _,hf.2⟩,h⟩
  · rintro ⟨hq,c,r,hf,h⟩
    exact ⟨c,r,⟨hq,hf.2⟩,h⟩

theorem isOpen_spanning_domain {V : Set E} (hV : IsCompact V) (T : E → Submodule ℝ E)
    (hT : IsClosed {p : E × E | p.1 ∈ V ∧ p.2 ∈ T p.1}) (δ : ℕ)
    (hd : ∀ x ∈ V, Module.finrank ℝ (T x) = δ) :
    IsOpen (interior (convexHull ℝ V) \ exceptional V univ T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨hq,hs⟩
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let Q := closedBall q (r/2)
  have hQ : Q ⊆ interior (convexHull ℝ V) :=
    (closedBall_subset_ball (half_lt_self hr)).trans hin
  have hclosed := (isCompact_exceptional hV (isCompact_closedBall q (r/2)) hQ T hT δ hd).isClosed
  rw [exceptional_restrict] at hclosed
  have hgood := hclosed.isOpen_compl.mem_nhds (x:=q) (fun h => hs h.2)
  filter_upwards [hgood, ball_mem_nhds q (half_pos hr)] with y hy hnear
  have hmem : y ∈ Q := ball_subset_closedBall hnear
  exact ⟨hQ hmem, fun h => hy ⟨hmem,h⟩⟩

end Crossings.RegularLocus
