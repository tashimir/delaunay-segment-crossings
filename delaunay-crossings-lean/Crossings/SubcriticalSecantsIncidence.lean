-- Regular fibres, projection estimates, and transverse parameter slices.
import Crossings.SubcriticalSecantsJets
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TakensFormal.Sard

noncomputable section

namespace Crossings.SubcriticalSecantsIncidence

open Set Filter TopologicalSpace MeasureTheory MeasureTheory.Measure Function Module
open scoped ContDiff Topology ENNReal NNReal

variable {E F Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem fiber_chart {f : E → F} {x : E} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hf : ContDiffAt ℝ n f x) (surj : Surjective (fderiv ℝ f x)) :
    let L := fderiv ℝ f x
    ∃ (ψ : L.ker → E) (ξ : E → L.ker), ContDiffAt ℝ n ψ 0 ∧ Continuous ξ ∧
      ψ 0 = x ∧ ξ x = 0 ∧ (∀ᶠ u in 𝓝 0, f (ψ u) = f x) ∧
      (∀ᶠ z in 𝓝 x, f z = f x → ψ (ξ z) = z) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let L := fderiv ℝ f x
  have hs : HasStrictFDerivAt f L x := hf.hasStrictFDerivAt hn
  have onto : L.range = ⊤ := LinearMap.range_eq_top.mpr surj
  let hcomp := L.ker_closedComplemented_of_finiteDimensional_range
  let A := hs.implicitFunctionDataOfComplemented f L onto hcomp
  let ξ (z : E) := hcomp.choose (z-x)
  let ψ : L.ker → E := A.implicitFunction (f x)
  have hξ : ContDiff ℝ n ξ := hcomp.choose.contDiff.comp (contDiff_id.sub contDiff_const)
  have hzero : ξ x = 0 := by simp [ξ]
  have hAx : A.prodFun A.pt = (f x,0) := Prod.ext rfl hzero
  have hreg := A.contDiffAt_implicitFunction (show ContDiffAt ℝ n A.leftFun A.pt from hf)
    (show ContDiffAt ℝ n A.rightFun A.pt from hξ.contDiffAt) hn
  rw [hAx] at hreg
  have hψ : ContDiffAt ℝ n ψ 0 := hreg.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have he := A.implicitFunction_apply_image
  change ∀ᶠ z in 𝓝 x, A.implicitFunction (f z) (ξ z) = z at he
  have he0 := he.self_of_nhds
  rw [hzero] at he0
  have hfe := A.leftFun_implicitFunction
  rw [hAx] at hfe
  have hh : Tendsto (fun u : L.ker => (f x,u)) (𝓝 0) (𝓝 (f x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨ψ,ξ,hψ,hξ.continuous,he0,hzero,hh.eventually hfe,
    he.mono (fun z hz h => by change A.implicitFunction (f x) (ξ z) = z; rwa [← h])⟩

omit [FiniteDimensional ℝ F] in
private theorem kernel_dim {f : E → F} {x : E} (hs : Surjective (fderiv ℝ f x)) :
    finrank ℝ (fderiv ℝ f x).ker = finrank ℝ E-finrank ℝ F := by
  have h := (fderiv ℝ f x).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
  omega

omit [FiniteDimensional ℝ Y] in

theorem projected_fiber_dimH {f : E → F} {g : E → Y} {S : Set E} {c : F}
    (level : ∀ x ∈ S, f x = c) (reg : ∀ x ∈ S, ContDiffAt ℝ 1 f x ∧ Surjective (fderiv ℝ f x))
    (hg : ∀ x ∈ S, ContDiffAt ℝ 1 g x) :
    dimH (g '' S) ≤ ((finrank ℝ E - finrank ℝ F : ℕ) : ℝ≥0∞) := by
  classical
  let B : ℝ≥0∞ := ((finrank ℝ E-finrank ℝ F : ℕ):ℝ≥0∞)
  have patches (x : E) (hx : x ∈ S) : ∃ U ∈ 𝓝[S] x, dimH (g '' U) ≤ B := by
    obtain ⟨ψ,ξ,hψ,hξ,hψx,hξx,_,inv⟩ := fiber_chart one_ne_zero (reg x hx).1 (reg x hx).2
    have hgp : ContDiffAt ℝ 1 (g ∘ ψ) 0 := (hψx ▸ hg x hx).comp 0 hψ
    obtain ⟨K,W,hW,lip⟩ := hgp.exists_lipschitzOnWith
    have ht : Tendsto ξ (𝓝 x) (𝓝 0) := hξx ▸ hξ.continuousAt
    let U := {z | z ∈ S ∧ ξ z ∈ W ∧ (f z=f x → ψ (ξ z)=z)}
    have hU : U ∈ 𝓝[S] x := by
      have memS : ∀ᶠ z in 𝓝[S] x, z ∈ S := self_mem_nhdsWithin
      exact memS.and (((ht.eventually hW).and inv).filter_mono nhdsWithin_le_nhds)
    refine ⟨U,hU,(dimH_mono (t := (g ∘ ψ) '' W) ?_).trans ?_⟩
    · rintro _ ⟨z,⟨hz,hw,hi⟩,rfl⟩
      exact ⟨ξ z,hw,congrArg g (hi ((level z hz).trans (level x hx).symm))⟩
    · apply lip.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq ?_)
      rw [Real.dimH_univ_eq_finrank,kernel_dim (reg x hx).2]
  choose! U hU hd using patches
  obtain ⟨A,hAS,hAc,hcov⟩ := countable_cover_nhdsWithin hU
  apply (dimH_mono (image_mono (f:=g) hcov)).trans
  rw [image_iUnion₂,dimH_bUnion hAc]
  exact iSup₂_le fun x hx => hd x (hAS hx)

variable {P X K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ F] in
private theorem slice_surjective (T : (P × X) →L[ℝ] F) (D : K →L[ℝ] (P × X))
    (hT : Surjective T) (hk : ∀ u, T (D u) = 0) (hp : Surjective (fun u => (D u).1)) :
    Surjective (fun v : X => T (0,v)) := by
  intro y
  obtain ⟨⟨p,x⟩,hy⟩ := hT y
  obtain ⟨u,hu⟩ := hp p
  have he : ((0,x-(D u).2):P × X) = (p,x)-D u := Prod.ext (by simp [← hu]) rfl
  refine ⟨x-(D u).2,?_⟩
  change T (0,x-(D u).2)=y
  rw [he,map_sub,hk,hy,sub_zero]

private theorem local_image_null {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (g : E → Z)
    {S : Set E} (locality : ∀ x ∈ S, ∃ U ∈ 𝓝[S] x, μ (g '' U)=0) : μ (g '' S)=0 := by
  classical
  choose! U hU hzero using locality
  obtain ⟨A,hAS,hAc,hcov⟩ := countable_cover_nhdsWithin hU
  apply measure_mono_null (image_mono (f:=g) hcov)
  rw [image_iUnion₂]
  exact (measure_biUnion_null_iff hAc).mpr fun x hx => hzero x (hAS hx)

variable [MeasurableSpace P] [BorelSpace P]

theorem parameter_critical_values_null {f : P × X → F} {S : Set (P × X)} {c : F}
    (level : ∀ z ∈ S, f z=c)
    (regular : ∀ z ∈ S, ContDiffAt ℝ ∞ f z ∧ Surjective (fderiv ℝ f z))
    (μ : Measure P) [μ.IsAddHaarMeasure] :
    μ (Prod.fst '' {z ∈ S | ¬ Surjective (fun v : X => fderiv ℝ f z (0,v))}) = 0 := by
  classical
  let B := {z ∈ S | ¬ Surjective (fun v : X => fderiv ℝ f z (0,v))}
  apply local_image_null μ Prod.fst (S:=B)
  intro z hz
  obtain ⟨hs,hr⟩ := regular z hz.1
  let L := fderiv ℝ f z
  obtain ⟨ψ,ξ,hψ,hξ,hψ₀,hξz,hfψ,inv⟩ := fiber_chart (show (∞:WithTop ℕ∞) ≠ 0 by simp) hs hr
  let g (u : L.ker) : P := (ψ u).1
  let k := finrank ℝ L.ker - finrank ℝ P + 1
  have hsk : ContDiffAt ℝ (k+1 : ℕ) ψ 0 := hψ.of_le (by simp)
  let W : Set L.ker := {u | ContDiffAt ℝ (k+1:ℕ) ψ u ∧ ∀ᶠ v in 𝓝 u, f (ψ v)=f z}
  have hW : W ∈ 𝓝 0 := (hsk.eventually (by simp)).and (eventually_eventually_nhds.mpr hfψ)
  have hg (u : L.ker) (hu : u ∈ W) : ContDiffAt ℝ k g u :=
    contDiffAt_fst.comp u (hu.1.of_le (by exact_mod_cast Nat.le_succ k))
  have crit : μ (g '' (W ∩ criticalSet g))=0 :=
    addHaar_image_inter_criticalSet_eq_zero (r:=k) (le_refl _) hg μ
  have ht : Tendsto ξ (𝓝 z) (𝓝 0) := hξz ▸ hξ.continuousAt
  let U := {y | y ∈ B ∧ ξ y ∈ W ∧ (f y=f z → ψ (ξ y)=y)}
  have hU : U ∈ 𝓝[B] z := by
    have hb : ∀ᶠ y in 𝓝[B] z, y ∈ B := self_mem_nhdsWithin
    exact hb.and (((ht.eventually hW).and inv).filter_mono nhdsWithin_le_nhds)
  refine ⟨U,hU,measure_mono_null ?_ crit⟩
  rintro _ ⟨y,⟨hy,hw,hi⟩,rfl⟩
  let u := ξ y
  have hu : ψ u=y := hi ((level y hy.1).trans (level z hz.1).symm)
  refine ⟨u,⟨hw,?_⟩,congrArg Prod.fst hu⟩
  intro surj
  have hdiff : DifferentiableAt ℝ ψ u := hw.1.differentiableAt (by simp)
  have hdf := ((regular y hy.1).1.differentiableAt (by simp)).hasFDerivAt
  have hcomp := (hu ▸ hdf : HasFDerivAt f (fderiv ℝ f y) (ψ u)).comp u hdiff.hasFDerivAt
  have hconst : (f ∘ ψ) =ᶠ[𝓝 u] (fun _ => f z) := hw.2
  have hker : (fderiv ℝ f y).comp (fderiv ℝ ψ u) = 0 :=
    hcomp.fderiv.symm.trans (hconst.fderiv_eq.trans (by simp))
  have hlin := (hasFDerivAt_fst (𝕜:=ℝ) (p:=ψ u)).comp u hdiff.hasFDerivAt
  have fst_eq : fderiv ℝ g u = (ContinuousLinearMap.fst ℝ P X).comp (fderiv ℝ ψ u) := hlin.fderiv
  rw [fst_eq] at surj
  exact hy.2 (slice_surjective _ _ (regular y hy.1).2
    (fun v => DFunLike.congr_fun hker v) surj)

theorem ae_regular_slices {f : P × X → F} {S : Set (P × X)} {c : F}
    (level : ∀ z ∈ S, f z=c)
    (regular : ∀ z ∈ S, ContDiffAt ℝ ∞ f z ∧ Surjective (fderiv ℝ f z))
    (μ : Measure P) [μ.IsAddHaarMeasure] :
    ∀ᵐ p : P ∂μ, ∀ x : X, (p,x) ∈ S → Surjective (fderiv ℝ (fun u => f (p,u)) x) := by
  have h : ∀ᵐ p : P ∂μ, p ∉ Prod.fst '' {z ∈ S | ¬ Surjective (fun v : X => fderiv ℝ f z (0,v))} := by
    apply ae_iff.mpr
    simp only [not_not,ofPred_mem_eq]
    exact parameter_critical_values_null level regular μ
  filter_upwards [h] with p hp
  intro x hx
  have hD := ((regular (p,x) hx).1.differentiableAt (by simp)).hasFDerivAt
  have hmap : HasFDerivAt (fun u : X => (p,u)) (ContinuousLinearMap.inr ℝ P X) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  change Surjective (fderiv ℝ (f ∘ Prod.mk p) x)
  rw [(hD.comp x hmap).fderiv]
  by_contra hh
  exact hp ⟨(p,x),⟨hx,hh⟩,rfl⟩

end Crossings.SubcriticalSecantsIncidence
