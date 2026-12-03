-- Existence of the closed interval of empty balls before extra contacts are identified.
import Crossings.PencilInterval

noncomputable section
namespace Crossings.SupportingInterval

open Set Metric EndpointPower PencilInterval
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem positive_side {V : Set E} {q p ν : E} (inside : q∈interior (convexHull ℝ V))
    (unit : ‖ν‖=1) (plane : ⟪ν,q-p⟫_ℝ=0) : ∃ v∈V, 0<⟪ν,v-p⟫_ℝ := by
  by_contra! none
  let L : E →L[ℝ] ℝ := innerSL ℝ ν
  have le : V ⊆ {v | L v ≤ L p} := by
    intro v hv
    specialize none v hv
    rw [inner_sub_right] at none
    change ⟪ν,v⟫_ℝ ≤ ⟪ν,p⟫_ℝ
    linarith
  have half := convexHull_min le (convex_halfSpace_le L.toLinearMap.isLinear (L p))
  obtain ⟨t,ht,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  have step : q+(t/2) • ν ∈ Metric.ball q t := by
    simp [mem_ball,dist_eq_norm,norm_smul,unit,Real.norm_of_nonneg (by positivity : 0≤t/2)]
    linarith
  have x := half (ball step)
  change ⟪ν,q+(t/2) • ν⟫_ℝ ≤ ⟪ν,p⟫_ℝ at x
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit] at x
  rw [inner_sub_right] at plane
  linarith

theorem exists_interval {V : Set E} {c p ν q : E}
    (inside : q ∈ interior (convexHull ℝ V)) (unit : ‖ν‖=1) (plane : ⟪ν,q-p⟫_ℝ=0)
    (initial : Disjoint V (ball c (dist p c))) :
    ∃ l r : ℝ, l≤0 ∧ 0≤r ∧
      {a : ℝ | Disjoint V (ball (c+(a/2) • ν) (dist p (c+(a/2) • ν)))}=Icc l r := by
  let S : Set ℝ := {a | ∀ v∈V, 0≤power c p ν a v}
  have phys : {a : ℝ | Disjoint V (ball (c+(a/2) • ν) (dist p (c+(a/2) • ν)))}=S :=
    Set.ext fun a => empty_iff_power c p ν a
  have zero : 0∈S := (empty_iff_power c p ν 0).mp (by simpa using initial)
  obtain ⟨v,hv,pos⟩ := positive_side inside unit plane
  obtain ⟨w,hw,neg⟩ := positive_side inside (ν:= -ν) (by simpa using unit) (by simpa using plane)
  rw [inner_neg_left] at neg
  have neg' : ⟪ν,w-p⟫_ℝ<0 := by linarith
  let l := power c p ν 0 w/⟪ν,w-p⟫_ℝ
  let r := power c p ν 0 v/⟪ν,v-p⟫_ℝ
  have bound : S ⊆ Icc l r := by
    intro a ha
    have left := ha w hw
    have right := ha v hv
    rw [power_increment c p ν w 0 a,sub_zero] at left
    rw [power_increment c p ν v 0 a,sub_zero] at right
    exact ⟨(div_le_iff_of_neg neg').mpr (by linarith),(le_div_iff₀ pos).mpr (by linarith)⟩
  have closed : IsClosed S := by
    change IsClosed {a : ℝ | ∀ v∈V, 0≤power c p ν a v}
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by unfold power; fun_prop)
  have cS : IsCompact S := isCompact_Icc.of_isClosed_subset closed bound
  have ne : S.Nonempty := ⟨0,zero⟩
  have L := cS.sInf_mem ne
  have R := cS.sSup_mem ne
  refine ⟨sInf S,sSup S,csInf_le cS.bddBelow zero,le_csSup cS.bddAbove zero,phys.trans ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨csInf_le cS.bddBelow hx,le_csSup cS.bddAbove hx⟩
  intro a ha x hx
  by_cases sign : 0≤⟪ν,x-p⟫_ℝ
  · rw [power_increment c p ν x (sSup S) a]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.2) sign).trans (R x hx))
  · rw [power_increment c p ν x (sInf S) a]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.1) (le_of_not_ge sign)).trans (L x hx))

end Crossings.SupportingInterval
