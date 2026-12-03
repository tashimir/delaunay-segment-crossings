-- Finite global perturbation directions on a compact set of configurations.
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open Set Module
open scoped BigOperators

namespace Crossings.CompactJetPerturbations

variable {X W F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem finite_fields {K : Set X} (hK : IsCompact K) (D : X → W → F)
    (hD : ∀ x ∈ K, ∀ w, ContinuousAt (fun y => D y w) x)
    (honto : ∀ x ∈ K, Function.Surjective (D x)) :
    ∃ (N : ℕ) (w : Fin N → W) (U : Set X), IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, Function.Surjective (fun c : Fin N → ℝ => ∑ i, c i • D x (w i)) := by
  classical
  let I := Fin (finrank ℝ F)
  let B : Basis I ℝ F := Module.finBasis ℝ F
  let G (f : I → W) : Set X := interior {x | B.det (fun i => D x (f i)) ≠ 0}
  have hG (f : I → W) : IsOpen (G f) := isOpen_interior
  have hcover : K ⊆ ⋃ f, G f := by
    intro x hx
    choose f hf using fun i : I => honto x hx (B i)
    refine mem_iUnion.mpr ⟨f, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hd : ContinuousAt (fun y => B.det (fun i => D y (f i))) x :=
      continuous_id.matrix_det.continuousAt.comp (B.continuous_toMatrix.continuousAt.comp
        (continuousAt_pi.mpr (fun i => hD x hx (f i))))
    apply hd.eventually_ne
    simpa only [hf, B.det_self] using one_ne_zero (α := ℝ)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover G hG hcover
  let e := Fintype.equivFin (↥s × I)
  let w (j : Fin (Fintype.card (↥s × I))) : W := (e.symm j).1.val (e.symm j).2
  refine ⟨_, w, ⋃ f ∈ s, G f, isOpen_iUnion (fun f => isOpen_iUnion (fun _ => hG f)), hs, ?_⟩
  intro x hx
  obtain ⟨f, hfs, hx⟩ := mem_iUnion₂.mp hx
  have hdet : B.det (fun i => D x (f i)) ≠ 0 := interior_subset hx
  have hspan := (B.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hdet)).2
  apply (Submodule.top_le_span_range_iff_forall_exists_fun ℝ).mp
  rw [← hspan]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e (⟨f, hfs⟩, i), by simp [w]⟩

theorem uniform_parameters {P : Type*} [TopologicalSpace P] {K : Set X}
    (hK : IsCompact K) (p₀ : P) (D : P × X → W → F)
    (hD : ∀ x ∈ K, ∀ w, ContinuousAt (fun z => D z w) (p₀,x))
    (honto : ∀ x ∈ K, Function.Surjective (D (p₀, x))) :
    ∃ (N : ℕ) (w : Fin N → W) (V : Set P) (U : Set X),
      IsOpen V ∧ p₀ ∈ V ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ p ∈ V, ∀ x ∈ U, Function.Surjective
        (fun c : Fin N → ℝ => ∑ i, c i • D (p,x) (w i)) := by
  have H : ∀ z ∈ ({p₀} : Set P) ×ˢ K, Function.Surjective (D z) := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    obtain rfl : p = p₀ := hp
    exact honto x hx
  have C : ∀ z ∈ ({p₀} : Set P) ×ˢ K, ∀ w, ContinuousAt (fun q => D q w) z := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    obtain rfl : p = p₀ := hp
    exact hD x hx
  obtain ⟨N,w,O,hO,hKO,hw⟩ := finite_fields (isCompact_singleton.prod hK) D C H
  obtain ⟨V,U,hV,hU,hp,hK',hVU⟩ := generalized_tube_lemma isCompact_singleton hK hO hKO
  exact ⟨N,w,V,U,hV,hp (mem_singleton _),hU,hK',fun p hp' x hx => hw _ (hVU ⟨hp',hx⟩)⟩

theorem coefficient_family [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] {K : Set X} (hK : IsCompact K)
    (D : W × X → W →ₗ[ℝ] F)
    (hD : ∀ x ∈ K, ∀ w, ContinuousAt (fun z => D z w) (0,x))
    (honto : ∀ x ∈ K, Function.Surjective (D (0,x))) :
    ∃ (N : ℕ) (w : Fin N → W) (A : Set (Fin N → ℝ)) (U : Set X),
      IsOpen A ∧ 0 ∈ A ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ a ∈ A, ∀ x ∈ U, Function.Surjective (fun c : Fin N → ℝ =>
        D (∑ i, a i • w i, x) (∑ i, c i • w i)) := by
  obtain ⟨N,w,V,U,hV,hzero,hU,hKU,h⟩ :=
    uniform_parameters hK (0 : W) (fun z w => D z w) hD honto
  let J (a : Fin N → ℝ) : W := ∑ i, a i • w i
  have hJ : Continuous J := by
    unfold J
    fun_prop
  refine ⟨N,w,J ⁻¹' V,U,hV.preimage hJ,?_,hU,hKU,?_⟩
  · simpa [J] using hzero
  · intro a ha x hx v
    obtain ⟨c,hc⟩ := h (J a) ha x hx v
    refine ⟨c, ?_⟩
    simpa [map_sum, map_smul, J] using hc

theorem parameter_derivative [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set X} (hK : IsCompact K) (g : X → W → F)
    (hD : ∀ x ∈ K, ∀ w, ContinuousAt (fun z : W × X => fderiv ℝ (g z.2) z.1 w) (0,x))
    (honto : ∀ x ∈ K, Function.Surjective (fderiv ℝ (g x) 0)) :
    ∃ (N : ℕ) (w : Fin N → W) (A : Set (Fin N → ℝ)) (U : Set X),
      IsOpen A ∧ 0 ∈ A ∧ IsOpen U ∧ K ⊆ U ∧ ∀ a ∈ A, ∀ x ∈ U,
        ∃ L : (Fin N → ℝ) →L[ℝ] F,
          HasFDerivAt (fun c : Fin N → ℝ => g x (∑ i, c i • w i)) L a ∧
            Function.Surjective L := by
  classical
  obtain ⟨N,w,A,U,hA,hzero,hU,hKU,h⟩ := coefficient_family hK
    (fun z : W × X => (fderiv ℝ (g z.2) z.1).toLinearMap) hD honto
  refine ⟨N,w,A,U,hA,hzero,hU,hKU,?_⟩
  intro a ha x hx
  let J : (Fin N → ℝ) →L[ℝ] W := ∑ i : Fin N,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).smulRight (w i)
  have hJ (c : Fin N → ℝ) : J c = ∑ i, c i • w i := by simp [J]
  have hs : Function.Surjective ((fderiv ℝ (g x) (J a)).comp J) := by
    simpa [Function.Surjective, hJ] using h a ha x hx
  rcases subsingleton_or_nontrivial F with hF | hF
  · have hconst : (fun c : Fin N → ℝ => g x (∑ i, c i • w i)) = fun _ => (0 : F) :=
      funext fun _ => Subsingleton.elim _ _
    rw [hconst]
    exact ⟨0, hasFDerivAt_const 0 a, fun v => ⟨0, Subsingleton.elim _ _⟩⟩
  · have hd : DifferentiableAt ℝ (g x) (J a) := by
      by_contra hn
      obtain ⟨v,hv⟩ := exists_ne (0 : F)
      obtain ⟨c,hc⟩ := hs v
      exact hv (by simpa [fderiv_zero_of_not_differentiableAt hn] using hc.symm)
    refine ⟨_, ?_, hs⟩
    simpa only [Function.comp_def, hJ] using (hd.hasFDerivAt.comp a J.hasFDerivAt)

end Crossings.CompactJetPerturbations
