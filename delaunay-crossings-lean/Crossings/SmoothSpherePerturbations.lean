-- Independent perturbations of all the sphere equations of a finite tuple of distinct marked contacts, by one globally smooth variation of the embedding.
import Crossings.SmoothPerturbationGerms
import Crossings.SubcriticalSecantsJets
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section

namespace Crossings.SmoothSpherePerturbations

open Set Filter Function Crossings.SmoothPerturbationGerms
open scoped Topology Manifold ContDiff InnerProductSpace

variable {D H M E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace H] (I : ModelWithCorners ℝ D H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem prescribe {ι : Type*} [Fintype ι] (p : ι → M) (distinct : Injective p)
    (φ : M → E) (smooth : ContMDiff I 𝓘(ℝ,E) ∞ φ) (c : E) (R : ℝ)
    (radial : ∀ i, φ (p i) ≠ c) (U : ι → Set M) (opened : ∀ i, IsOpen (U i))
    (inU : ∀ i, p i∈U i) (g : ι → M → ℝ) (hg : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (g i) (U i)) :
    ∃ Y : M → E, ContMDiff I 𝓘(ℝ,E) ∞ Y ∧
      ∀ i, (fun z => deriv (fun t : ℝ => ‖φ z+t • Y z-c‖^2-R^2) 0) =ᶠ[𝓝 (p i)] g i := by
  let v z := φ z-c
  have sv : ContMDiff I 𝓘(ℝ,E) ∞ v := smooth.sub contMDiff_const
  let T i := U i ∩ {z | φ z≠c}
  have ht i : IsOpen (T i) := (opened i).inter (isOpen_ne_fun smooth.continuous continuous_const)
  have pt i : p i∈T i := ⟨inU i,radial i⟩
  let Z i z := (g i z/(2*‖v z‖^2)) • v z
  have sqsm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (fun w : E => ‖w‖^2) :=
    (contDiff_id.norm_sq ℝ).contMDiff
  have hsden : ContMDiff I 𝓘(ℝ) ∞ (fun z => 2*‖v z‖^2) :=
    contMDiff_const.mul (sqsm.comp sv)
  have sz i : ContMDiffOn I 𝓘(ℝ,E) ∞ (Z i) (T i) := by
    intro z hz
    have hden : 2*‖v z‖^2 ≠ 0 := by
      have hn : ‖v z‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2)
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
    exact (((hg i).mono inter_subset_left z hz).div₀ (hsden.contMDiffAt.contMDiffWithinAt) hden).smul
      sv.contMDiffAt.contMDiffWithinAt
  obtain ⟨W,_,_,sw,agree⟩ := finite_localize I p distinct T ht pt Z sz
  refine ⟨fun z => ∑ j, W j z,sw,fun i => ?_⟩
  filter_upwards [agree i,(ht i).mem_nhds (pt i)] with z hz hzT
  rw [(Crossings.SubcriticalSecantsJets.constraint_derivatives (φ z) c 0 _ R 0).1.deriv]
  change 2*⟪v z,∑ j, W j z⟫_ℝ = _
  rw [show ∑ j, W j z = Z i z from hz]
  have hn : ‖v z‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzT.2)
  dsimp only [Z]
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp

theorem prescribe_pair {ι : Type*} [Fintype ι] (p : ι → M) (distinct : Injective p)
    (φ : M → E) (smooth : ContMDiff I 𝓘(ℝ,E) ∞ φ) (c ν : E) (R h : ℝ) (unit : ‖ν‖=1)
    (rank : ∀ i, LinearIndependent ℝ ![φ (p i)-c,ν])
    (U : ι → Set M) (opened : ∀ i, IsOpen (U i)) (inU : ∀ i, p i∈U i)
    (g k : ι → M → ℝ) (hg : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (g i) (U i))
    (hk : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (k i) (U i)) :
    ∃ Y : M → E, ContMDiff I 𝓘(ℝ,E) ∞ Y ∧ ∀ i, ∀ᶠ z in 𝓝 (p i),
      deriv (fun t : ℝ => ‖φ z+t • Y z-c‖^2-R^2) 0=g i z ∧
      deriv (fun t : ℝ => ⟪ν,φ z+t • Y z⟫_ℝ-h) 0=k i z := by
  let v z := φ z-c
  let P z := Crossings.SubcriticalSecantsJets.projected ν (v z)
  let α z := ⟪ν,v z⟫_ℝ
  let norm2 z := ‖P z‖^2
  have sv : ContMDiff I 𝓘(ℝ,E) ∞ v := smooth.sub contMDiff_const
  have sα : ContMDiff I 𝓘(ℝ) ∞ α := (innerSL ℝ ν).contDiff.contMDiff.comp sv
  have sP : ContMDiff I 𝓘(ℝ,E) ∞ P := sv.sub (sα.smul contMDiff_const)
  have sn : ContMDiff I 𝓘(ℝ) ∞ norm2 := (contDiff_id.norm_sq ℝ).contMDiff.comp sP
  let T i := U i ∩ {z | norm2 z≠0}
  have ht i : IsOpen (T i) := (opened i).inter (isOpen_ne_fun sn.continuous continuous_const)
  have pt i : p i∈T i := by
    refine ⟨inU i,pow_ne_zero _ (norm_ne_zero_iff.mpr ?_)⟩
    have hi := rank i
    rw [linearIndependent_fin2] at hi
    change ν≠0 ∧ ∀ t : ℝ, t • ν≠φ (p i)-c at hi
    exact fun h => hi.2 _ ((sub_eq_zero.mp h).symm)
  let coeff i z := (g i z/2-k i z*α z)/norm2 z
  let Z i z := coeff i z • P z + k i z • ν
  have sz i : ContMDiffOn I 𝓘(ℝ,E) ∞ (Z i) (T i) := by
    intro z hz
    have sg := (hg i z hz.1).contMDiffAt ((opened i).mem_nhds hz.1)
    have sk := (hk i z hz.1).contMDiffAt ((opened i).mem_nhds hz.1)
    have sc : ContMDiffAt I 𝓘(ℝ) ∞ (coeff i) z :=
      ((sg.div_const 2).sub (sk.mul sα.contMDiffAt)).div₀ sn.contMDiffAt hz.2
    exact ((sc.smul sP.contMDiffAt).add (sk.smul contMDiffAt_const)).contMDiffWithinAt
  obtain ⟨W,_,_,sw,agree⟩ := finite_localize I p distinct T ht pt Z sz
  refine ⟨fun z => ∑ j, W j z,sw,fun i => ?_⟩
  filter_upwards [agree i,(ht i).mem_nhds (pt i)] with z hz hzT
  have der := Crossings.SubcriticalSecantsJets.constraint_derivatives (φ z) c ν (∑ j,W j z) R h
  rw [der.1.deriv,der.2.deriv,show ∑ j, W j z=Z i z from hz]
  have perp : ⟪ν,P z⟫_ℝ=0 := Crossings.SubcriticalSecantsJets.projected_orthogonal unit _
  have ident : ⟪v z,P z⟫_ℝ = norm2 z := by
    calc
      _ = ⟪v z,P z⟫_ℝ-⟪ν,v z⟫_ℝ*⟪ν,P z⟫_ℝ := by rw [perp]; ring
      _ = ⟪P z,P z⟫_ℝ := by rw [← real_inner_smul_left,← inner_sub_left]; rfl
      _ = _ := real_inner_self_eq_norm_sq _
  have hv : ⟪ν,ν⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,unit]; norm_num
  have hn : norm2 z≠0 := hzT.2
  change 2*⟪v z,coeff i z • P z+k i z • ν⟫_ℝ=g i z ∧ ⟪ν,coeff i z • P z+k i z • ν⟫_ℝ=k i z
  constructor
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ident,real_inner_comm ν (v z)]
    dsimp only [coeff,α]
    field_simp
    ring
  · simp only [inner_add_right,real_inner_smul_right,perp,hv,mul_zero,zero_add,mul_one]

end Crossings.SmoothSpherePerturbations
