-- Translation volume for a compact set in an affine hyperplane.
import Crossings.Extrusion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section

namespace Crossings.FacetExtrusion

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

private theorem level_null (L : W →L[ℝ] ℝ) (hL : L ≠ 0) (c : ℝ) :
    volume {x : W | L x = c} = 0 := by
  by_cases h : ∃ p : W, L p = c
  · obtain ⟨p,hp⟩ := h
    have hk : L.toLinearMap.ker ≠ ⊤ := by
      intro he
      apply hL
      ext x
      exact DFunLike.congr_fun (LinearMap.ker_eq_top.mp he) x
    have hn := addHaar_submodule volume L.toLinearMap.ker hk
    apply measure_mono_null (t := (fun x => x + (-p)) ⁻¹' (L.toLinearMap.ker : Set W))
    · intro x hx
      change L (x + -p) = 0
      change L x = c at hx
      simp [hx,hp]
    · simpa only [measure_preimage_add_right] using hn
  · have : {x : W | L x = c} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by simpa using h)
    rw [this, measure_empty]

theorem product_formula (F : Set (W × ℝ)) (hF : IsCompact F) (L : W × ℝ →L[ℝ] ℝ)
    (hL : L ≠ 0) (c ℓ : ℝ) (hplane : ∀ p ∈ F, L p = c) :
    (volume.prod volume) (verticalOffsets F ℓ) = ENNReal.ofReal ℓ * volume (Prod.fst '' F) := by
  have hneg : MeasurePreserving (fun x : W => -x) volume volume :=
    (LinearIsometryEquiv.neg ℝ : W ≃ₗᵢ[ℝ] W).measurePreserving
  let U := L.comp (ContinuousLinearMap.inl ℝ W ℝ)
  let b := L (0,1)
  have split (w : W) (t : ℝ) : L (w,t) = U w + t*b := by
    have eqn : (w,t) = (w,0) + t • ((0:W),(1:ℝ)) := by simp
    conv_lhs => rw [eqn,map_add,map_smul]
    rfl
  by_cases hb : b = 0
  · have hu : U ≠ 0 := by
      intro hh
      apply hL
      apply ContinuousLinearMap.ext
      rintro ⟨w,t⟩
      simp [split,hh,hb]
    have hn : volume (Prod.fst '' F) = 0 := by
      apply measure_mono_null _ (level_null U hu c)
      rintro _ ⟨⟨w,t⟩,hw,rfl⟩
      have he := hplane _ hw
      simpa [split,hb] using he
    rw [measure_offsets_of_null_projection volume hneg F hn,hn,mul_zero]
  · let h := fun w : W => (c-U w)/b
    have ht (w : W) (t : ℝ) (hp : (w,t) ∈ F) : t = h w := by
      apply (eq_div_iff hb).mpr
      linarith [split w t,hplane _ hp]
    have graph : F = heightGraph (Prod.fst '' F) h := by
      ext ⟨w,t⟩
      constructor
      · intro hp
        exact ⟨⟨(w,t),hp,rfl⟩, ht w t hp⟩
      · rintro ⟨⟨⟨u,z⟩,hp,rfl⟩,he⟩
        change t = h u at he
        simpa only [he,← ht u z hp] using hp
    conv_lhs => rw [graph]
    exact measure_offsets_graph volume hneg
      (hF.image continuous_fst).isClosed.measurableSet (by dsimp [h]; fun_prop) ℓ

abbrev transverse (e : W) := (ℝ ∙ e)ᗮ

private def coordinates (e : W) (he : ‖e‖ = 1) : W ≃L[ℝ] transverse e × ℝ :=
  let K := ℝ ∙ e
  let I := LinearIsometryEquiv.toSpanUnitSingleton (𝕜:=ℝ) e he
  K.orthogonalDecomposition.toContinuousLinearEquiv |>.trans (WithLp.prodContinuousLinearEquiv 2 ℝ K Kᗮ)
    |>.trans (ContinuousLinearEquiv.prodComm ℝ K Kᗮ)
    |>.trans ((ContinuousLinearEquiv.refl ℝ Kᗮ).prodCongr I.symm.toContinuousLinearEquiv)

private theorem coordinates_preserving (e : W) (he : ‖e‖ = 1) :
    MeasurePreserving (coordinates e he) volume (volume.prod volume) := by
  let K := ℝ ∙ e
  let I := LinearIsometryEquiv.toSpanUnitSingleton (𝕜:=ℝ) e he
  have h₁ := K.orthogonalDecomposition.measurePreserving
  have h₂ := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod K Kᗮ
  have h₃ : MeasurePreserving Prod.swap (volume.prod (volume : Measure Kᗮ))
      ((volume : Measure Kᗮ).prod (volume : Measure K)) := measurePreserving_swap
  have h₄ := (MeasurePreserving.id (volume : Measure Kᗮ)).prod I.symm.measurePreserving
  exact h₄.comp (h₃.comp (h₂.comp h₁))

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem coordinates_fst (e : W) (he : ‖e‖ = 1) (p : W) :
    (coordinates e he p).1 = (transverse e).orthogonalProjectionOnto p := by
  change ((ℝ ∙ e).orthogonalDecomposition p).snd = _
  simp

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem coordinates_axis (e : W) (he : ‖e‖ = 1) :
    coordinates e he e = (0,1) := by
  let K := ℝ ∙ e
  let I := LinearIsometryEquiv.toSpanUnitSingleton (𝕜:=ℝ) e he
  have hmem : e ∈ K := Submodule.subset_span (by simp)
  have hz : Kᗮ.orthogonalProjectionOnto e = 0 :=
    Kᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr (K.le_orthogonal_orthogonal hmem)
  apply Prod.ext
  · rw [coordinates_fst]
    exact hz
  · change I.symm ((K.orthogonalDecomposition e).fst) = 1
    apply I.injective
    rw [I.apply_symm_apply,Submodule.fst_orthogonalDecomposition_apply]
    simpa [I] using K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e,hmem⟩

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem segment_param (a e : W) (ℓ : ℝ) (hl : 0 ≤ ℓ) :
    segment ℝ a (a+ℓ • e) = (fun t : ℝ => a+t • e) '' Icc 0 ℓ := by
  rw [segment_eq_image']
  simp only [add_sub_cancel_left,smul_smul]
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u*ℓ,⟨mul_nonneg hu.1 hl, by simpa using mul_le_mul_of_nonneg_right hu.2 hl⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    rcases hl.eq_or_lt with hzero | hpos
    · have z : t = 0 := by linarith [ht.1,ht.2]
      exact ⟨0,by simp,by simp [z]⟩
    · exact ⟨t/ℓ,⟨div_nonneg ht.1 hl,(div_le_one hpos).mpr ht.2⟩,by simp [hpos.ne']⟩

open scoped Pointwise in

theorem volume_segment_sub_facet (F : Set W) (hF : IsCompact F) (L : W →L[ℝ] ℝ) (hL : L ≠ 0)
    (c : ℝ) (hplane : ∀ p ∈ F, L p = c) (a e : W) (he : ‖e‖ = 1) (ℓ : ℝ) (hl : 0 ≤ ℓ) :
    volume (segment ℝ a (a+ℓ • e) - F) =
    ENNReal.ofReal ℓ * volume ((transverse e).orthogonalProjectionOnto '' F) := by
  let A := coordinates e he
  let G := A '' F
  let Z := verticalOffsets G ℓ
  have hdir : A e = (0,1) := coordinates_axis e he
  have hstep (t : ℝ) (p : W) : A (t • e-p) = (-(A p).1,t-(A p).2) := by
    simp only [map_sub,map_smul,hdir]
    ext <;> simp
  have eqset : segment ℝ a (a+ℓ • e) - F = (fun x : W => x + -a) ⁻¹' (A ⁻¹' Z) := by
    rw [segment_param a e ℓ hl]
    ext x
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,p,hp,rfl⟩
      refine ⟨A p,⟨p,hp,rfl⟩,t,ht,?_⟩
      change A (a + t • e - p + -a) = _
      rw [show a + t • e - p + -a = t • e-p by abel,hstep]
    · rintro ⟨_,⟨p,hp,rfl⟩,t,ht,h⟩
      have eqn : x + -a = t • e-p := A.injective (h.trans (hstep t p).symm)
      refine ⟨_,⟨t,ht,rfl⟩,p,hp,?_⟩
      calc
        a + t • e - p = t • e-p+a := by abel
        _ = x := by rw [← eqn]; abel
  have ha : volume (A ⁻¹' Z) = (volume.prod volume) Z := by
    have h := A.toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_apply volume Z
    change (volume.map A) Z = volume (A ⁻¹' Z) at h
    exact h.symm.trans (congrArg (fun μ : Measure (transverse e × ℝ) => μ Z) (coordinates_preserving e he).map_eq)
  let L' := L.comp A.symm.toContinuousLinearMap
  have hL' : L' ≠ 0 := by
    intro hz
    apply hL
    apply ContinuousLinearMap.ext
    intro p
    have := DFunLike.congr_fun hz (A p)
    simpa [L'] using this
  have bound := product_formula G (hF.image A.continuous) L' hL' c ℓ
    (by rintro _ ⟨p,hp,rfl⟩; simpa [L'] using hplane p hp)
  have proj : Prod.fst '' G = (transverse e).orthogonalProjectionOnto '' F := by
    unfold G
    rw [image_image]
    congr 1
    funext p
    exact coordinates_fst e he p
  rw [eqset,measure_preimage_add_right,ha]
  exact bound.trans (congrArg (fun B : Set (transverse e) => ENNReal.ofReal ℓ * volume B) proj)

end Crossings.FacetExtrusion
