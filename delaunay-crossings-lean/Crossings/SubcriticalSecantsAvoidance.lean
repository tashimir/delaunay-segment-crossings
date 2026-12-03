-- Compact carriers of the supercritical query sets and avoidance by a complete segment.
import Crossings.SubcriticalSecantsConstraints

noncomputable section

namespace Crossings.SubcriticalSecantsAvoidance

open Set Filter TopologicalSpace Function Module MeasureTheory MeasureTheory.Measure
open Crossings.Secant Crossings.SubcriticalSecantsConstraints
open scoped ENNReal NNReal Topology ContDiff

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem projected_fiber_carrier {f : E → F} {g : E → Y} {S : Set E} {c : F}
    (level : ∀ x ∈ S, f x=c)
    (reg : ∀ x ∈ S, ContDiffAt ℝ 1 f x ∧ Surjective (fderiv ℝ f x))
    (hg : ∀ x ∈ S, ContDiffAt ℝ 1 g x) :
    ∃ T : Set Y, g '' S ⊆ T ∧ IsSigmaCompact T ∧
      dimH T ≤ ((finrank ℝ E-finrank ℝ F:ℕ):ℝ≥0∞) := by
  classical
  let B : ℝ≥0∞ := ((finrank ℝ E-finrank ℝ F:ℕ):ℝ≥0∞)
  have patches (x : E) (hx : x∈S) :
      ∃ U ∈ 𝓝[S] x, ∃ V : Set Y, g '' U ⊆ V ∧ IsCompact V ∧ dimH V ≤ B := by
    obtain ⟨ψ,ξ,hψ,hξ,hψx,hξx,_,inv⟩ := SubcriticalSecantsIncidence.fiber_chart
      one_ne_zero (reg x hx).1 (reg x hx).2
    have hgp : ContDiffAt ℝ 1 (g ∘ ψ) 0 := (hψx ▸ hg x hx).comp 0 hψ
    obtain ⟨K,W,hW,lip⟩ := hgp.exists_lipschitzOnWith
    obtain ⟨L,hL,hLW,hcomp⟩ := local_compact_nhds hW
    have ht : Tendsto ξ (𝓝 x) (𝓝 0) := hξx ▸ hξ.continuousAt
    let U := {z | z ∈ S ∧ ξ z ∈ L ∧ (f z=f x → ψ (ξ z)=z)}
    have hU : U ∈ 𝓝[S] x := by
      have memS : ∀ᶠ z in 𝓝[S] x, z ∈ S := self_mem_nhdsWithin
      exact memS.and (((ht.eventually hL).and inv).filter_mono nhdsWithin_le_nhds)
    have rank : finrank ℝ (fderiv ℝ f x).ker = finrank ℝ E-finrank ℝ F := by
      have hh := (fderiv ℝ f x).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (reg x hx).2,finrank_top] at hh
      omega
    refine ⟨U,hU,(g ∘ ψ) '' L,?_,hcomp.image_of_continuousOn (lip.mono hLW).continuousOn,?_⟩
    · rintro _ ⟨z,⟨hz,hw,hi⟩,rfl⟩
      exact ⟨ξ z,hw,congrArg g (hi ((level z hz).trans (level x hx).symm))⟩
    · apply (lip.mono hLW).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq ?_)
      rw [Real.dimH_univ_eq_finrank,rank]
  choose! U hU V hsub hcomp hd using patches
  obtain ⟨A,hAS,hAc,hcov⟩ := countable_cover_nhdsWithin hU
  refine ⟨⋃ x ∈ A,V x,?_,isSigmaCompact_biUnion hAc
    (fun x hx => (hcomp x (hAS hx)).isSigmaCompact),?_⟩
  · calc
      g '' S ⊆ g '' (⋃ x ∈ A,U x) := image_mono hcov
      _ ⊆ ⋃ x ∈ A,V x := by
        rw [image_iUnion₂]
        exact iUnion₂_mono fun x hx => hsub x (hAS hx)
  · rw [dimH_bUnion hAc]
    exact iSup₂_le fun x hx => hd x (hAS hx)

variable {δ r k : ℕ}

private theorem query_carrier {φ : Fin (r+1) → Site δ → Site (k+1)} {G : SpherePlaneChart (k+1)}
    {S : Set (Config δ r (k+1))} (level : ∀ z ∈ S, equations φ G z=0)
    (regular : ∀ z ∈ S, ContDiffAt ℝ 1 (equations φ G) z ∧ Surjective (fderiv ℝ (equations φ G) z))
    (charts : ∀ z ∈ S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i))
    (ambient : 0<k) (supercritical : k+1<(r+1)*(δ+1)) :
    ∃ T : Set (Site (k+1)), query φ '' S ⊆ T ∧ IsSigmaCompact T ∧ μH[(k:ℝ)] T=0 := by
  have hg : ∀ z∈S, ContDiffAt ℝ 1 (query φ) z := fun z hz =>
    (contDiffAt_secantMap (charts z hz)).comp z contDiffAt_fst
  obtain ⟨T,hs,hc,hd⟩ := projected_fiber_carrier level regular hg
  have dims :
      finrank ℝ (Config δ r (k+1)) - finrank ℝ (Constraints δ r) =
        2*(k+1)-(r+1)*(δ+1)-1 := by
    simp only [Config,Constraints,finrank_prod,Module.finrank_pi_fintype,
      Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,Nat.mul_one,finrank_euclideanSpace]
    simp [Nat.mul_add,Nat.add_mul]
    omega
  rw [dims] at hd
  have ht : 2*(k+1)-(r+1)*(δ+1)-1<k := by omega
  have hh := hd.trans_lt (show ((2*(k+1)-(r+1)*(δ+1)-1:ℕ):ℝ≥0∞) < k by exact_mod_cast ht)
  exact ⟨T,hs,hc,hausdorffMeasure_of_dimH_lt (d:=((k:ℕ):ℝ≥0)) (by exact_mod_cast hh)⟩

theorem query_badEndpoints_null {φ : Fin (r+1) → Site δ → Site (k+1)} {G : SpherePlaneChart (k+1)}
    {S : Set (Config δ r (k+1))} (level : ∀ z ∈ S, equations φ G z=0)
    (regular : ∀ z ∈ S, ContDiffAt ℝ 1 (equations φ G) z ∧ Surjective (fderiv ℝ (equations φ G) z))
    (charts : ∀ z ∈ S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i))
    (ambient : 0<k) (supercritical : k+1<(r+1)*(δ+1)) :
    (volume.prod volume) (badEndpoints (query φ '' S))=0 := by
  obtain ⟨T,sub,hc,hn⟩ := query_carrier level regular charts ambient supercritical
  apply measure_mono_null _ (SubcriticalSecants.badEndpoints_null_of_sigmaCompact hc hn)
  rintro p ⟨t,ht⟩
  exact ⟨t,sub ht⟩

end Crossings.SubcriticalSecantsAvoidance
