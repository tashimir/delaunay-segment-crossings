-- A lift with repeated projected sites uses the lowest height in each fiber.
import Crossings.SoCG.CoherentApplicationGeometry

noncomputable section
namespace Crossings.SoCG.CoherentApplication

open Set Function SupportSlopes
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n d : ℕ}

theorem covers_interior_all (x : Fin n → E) (h : Fin n → ℝ) (hd : Module.finrank ℝ E=d)
    {q : E} (hq : q ∈ interior (convexHull ℝ (range x))) :
    ∃ I : Finset (Fin n), I.card=d+1 ∧ AffineIndependent ℝ (fun i : I => x i) ∧
      CoherentTie.Lower x h I ∧ q∈convexHull ℝ (x '' (I:Set (Fin n))) := by
  classical
  have exists_min (p : range x) : ∃ t : Fin n, x t=p.val ∧ ∀ j, x j=p.val → h t≤h j := by
    let S := Finset.univ.filter (fun i => x i=p.val)
    obtain ⟨i,hi⟩ := p.property
    have ne : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨t,mem,leH⟩ := Finset.exists_min_image S h ne
    exact ⟨t,(Finset.mem_filter.mp mem).2,fun j hj =>
      leH j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩
  choose rep same least using exists_min
  let r (i : Fin n) := rep ⟨x i,mem_range_self i⟩
  let H (p : E) := if hp : p ∈ range x then h (rep ⟨p,hp⟩) else 0
  have restore i : x (r i)=x i := same ⟨x i,mem_range_self i⟩
  have he i : H (x i)=h (r i) := by simp [H,r]
  have hl i : H (x i)≤h i := (he i).le.trans (least ⟨x i,mem_range_self i⟩ i rfl)
  obtain ⟨I,card,⟨p,below,tight⟩,solid,hit⟩ := PROD.cover_generic x H hq
  let J := I.image r
  have span := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp solid
  have ind := independent_of_solid hd (hd ▸ card) span
  have xr : InjOn r (I : Set (Fin n)) := by
    intro i hi j hj hij
    have eq : x i=x j := (restore i).symm.trans ((congrArg x hij).trans (restore j))
    exact congrArg Subtype.val (ind.injective (show x (⟨i,hi⟩ : I)=x (⟨j,hj⟩ : I) from eq))
  have cJ : J.card=d+1 := (Finset.card_image_of_injOn xr).trans (hd ▸ card)
  have sites : x '' (J : Set (Fin n))=x '' (I : Set (Fin n)) := by
    ext e
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨i,hi,(restore i).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨r i, Finset.mem_image_of_mem r hi,restore i⟩
  let f : E →ᵃ[ℝ] ℝ :=
    (innerSL ℝ p.grad).toLinearMap.toAffineMap + AffineMap.const ℝ E p.intercept
  have ev (z : E) : f z=p.eval z := rfl
  refine ⟨J,cJ,independent_of_solid hd cJ (sites ▸ span),⟨f,?_,?_⟩,sites ▸ hit⟩
  · intro i
    exact (ev _).le.trans ((below _ (mem_range_self i)).trans (hl i))
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [restore i,ev,(tight i hi).2,he]

theorem covers_hull_all (x : Fin n → E) (h : Fin n → ℝ) (hd : Module.finrank ℝ E=d)
    (full : (interior (convexHull ℝ (range x))).Nonempty) (cells : Finset (Finset (Fin n)))
    (select : ∀ I : Finset (Fin n), I.card=d+1 →
      AffineIndependent ℝ (fun i : I => x i) → CoherentTie.Lower x h I → I∈cells) :
    ∀ q∈convexHull ℝ (range x), ∃ I∈cells, q∈convexHull ℝ (x '' (I:Set (Fin n))) := by
  let U := ⋃ I ∈ cells, convexHull ℝ (x '' (I : Set (Fin n)))
  have closed : IsClosed U := isClosed_biUnion_finset fun I _ =>
    ((I.finite_toSet.image x).isCompact_convexHull ℝ).isClosed
  have inc : interior (convexHull ℝ (range x)) ⊆ U := by
    intro q hq
    obtain ⟨I,card,ind,low,hit⟩ := covers_interior_all x h hd hq
    exact mem_iUnion₂.mpr ⟨I,select I card ind low,hit⟩
  have cover := closure_minimal inc closed
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior full] at cover
  intro q hq
  obtain ⟨I,hI,hit⟩ := mem_iUnion₂.mp (cover (subset_closure hq))
  exact ⟨I,hI,hit⟩

end Crossings.SoCG.CoherentApplication
