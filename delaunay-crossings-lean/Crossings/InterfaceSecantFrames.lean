-- Uniform physical frames from a full-rank ordinary secant.
import Crossings.InterfaceSecants
import Crossings.InterfaceNormalFrame
import Crossings.InterfaceFrame
import Crossings.PencilUniqueness

noncomputable section

namespace Crossings.InterfaceSecantFrames

open Set Filter Metric Crossings.Secant Crossings.BasePencil Crossings.BaseEndpoints
open Crossings.InterfaceSecants Crossings.SphereSupport Crossings.FiniteContacts
open Crossings.InterfaceNormalFrame Crossings.PencilUniqueness Crossings.InterfaceFrame
open scoped Topology InnerProductSpace BigOperators

variable {δ r d : ℕ} {V : Set (Site d)}

def tangentCol (e : Charts δ r V) (x : Tuple δ r) (i : Fin (r+1)) (k : Fin δ) :=
  siteRows (fun i y => (e i y : Site d)) x (.inr (i,k))

def unit {d : ℕ} (v : Site d) : Site d := ‖v‖⁻¹ • v

private theorem norm_smul_unit (v : Site d) : ‖v‖ • unit v = v := by
  by_cases h : v = 0
  · simp [h,unit]
  · simp [unit,smul_smul,norm_ne_zero_iff.mpr h]

private theorem unit_norm (v : Site d) (h : v ≠ 0) : ‖unit v‖ = 1 := by
  simp [unit,norm_smul,norm_ne_zero_iff.mpr h]

def signedDir (e : Charts δ r V) (x : Tuple δ r) (i : Fin (r+1)) (k : Fin δ × Bool) :=
  if k.2 then -unit (tangentCol e x i k.1)
    else unit (tangentCol e x i k.1)

def relative (e : Charts δ r V) (z : Parameters δ r) (i : Fin (r+1)) :=
  sites e z.1 i - query e z

theorem signed_in_tangent (e : Charts δ r V) (x : Tuple δ r) (i) (k) :
    signedDir e x i k ∈ (fderiv ℝ (fun u => (e i u : Site d)) (x i)).range := by
  have h : tangentCol e x i k.1 ∈ (fderiv ℝ (fun u => (e i u : Site d)) (x i)).range := ⟨_,rfl⟩
  have hu := (fderiv ℝ (fun u => (e i u : Site d)) (x i)).range.smul_mem ‖tangentCol e x i k.1‖⁻¹ h
  unfold signedDir
  split
  · exact Submodule.neg_mem _ hu
  · exact hu

private theorem relative_mem (e : Charts δ r V) (z : Parameters δ r) (i) :
    relative e z i ∈ chordTangents (fun i u => (e i u : Site d)) z := by
  let W := chordTangents (fun i u => (e i u : Site d)) z
  have hc (k) : sites e z.1 i - sites e z.1 k ∈ W := by
    unfold W
    rw [chordTangents_eq_at_base _ _ k]
    exact Submodule.subset_span (Or.inl ⟨i,rfl⟩)
  have h := W.sum_mem (t := Finset.univ) fun k _ => W.smul_mem (weights z k) (hc k)
  simpa only [relative,query_sum,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
    weight_sum,one_smul] using h

theorem span_signed (e : Charts δ r V) (z : Parameters δ r) (hpos : ∀ i, 0 < weights z i) :
    Submodule.span ℝ (range (fun i : {i // 0 < weights z i} => relative e z i) ∪
      ⋃ i : {i // 0 < weights z i}, range (signedDir e z.1 i)) =
      chordTangents (fun i u => (e i u : Site d)) z := by
  let L := Submodule.span ℝ (range (fun i : {i // 0 < weights z i} => relative e z i) ∪
      ⋃ i : {i // 0 < weights z i}, range (signedDir e z.1 i))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w (⟨i,rfl⟩ | hw)
    · exact relative_mem e z i
    · obtain ⟨i,k,rfl⟩ := mem_iUnion.mp hw
      exact Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨i,signed_in_tangent e z.1 i k⟩))
  · rw [← span_siteRows _ z]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with k | ⟨i,k⟩
    · have hm (i) : relative e z i ∈ L := Submodule.subset_span (Or.inl ⟨⟨i,hpos i⟩,rfl⟩)
      change sites e z.1 k.castSucc - sites e z.1 (Fin.last r) ∈ L
      simpa only [relative,sub_sub_sub_cancel_right] using L.sub_mem (hm k.castSucc) (hm (Fin.last r))
    · have hm : signedDir e z.1 i (k,false) ∈ L :=
        Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨⟨i,hpos i⟩,⟨(k,false),rfl⟩⟩))
      change tangentCol e z.1 i k ∈ L
      simpa only [signedDir,Bool.false_eq_true,ite_false,norm_smul_unit] using L.smul_mem ‖tangentCol e z.1 i k‖ hm

theorem full_rank_near (e : Charts δ r V) (z : Parameters δ r) (hd : d = (r+1)*(δ+1))
    (rank : Module.finrank ℝ (chordTangents (fun i y => (e i y : Site d)) z) = d-1)
    (hφ : ∀ i, ContDiffAt ℝ 2 (fun y => (e i y : Site d)) (z.1 i)) :
    ∀ᶠ w in 𝓝 z, LinearIndependent ℝ (siteRows (fun i y => (e i y : Site d)) w.1) := by
  let φ (i : Fin (r+1)) (u : Site δ) : Site d := e i u
  have hdim : d = Fintype.card (Rows δ r) + 1 := by
    simp [Rows,hd,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have hi : LinearIndependent ℝ (siteRows φ z.1) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change _ = Module.finrank ℝ (Submodule.span ℝ (range (siteRows φ z.1)))
    rw [span_siteRows φ z,rank]; omega
  have hrows := (rows_smooth φ z.1 hφ).1
  have hc : ContinuousAt (fun w : Parameters δ r => siteRows φ w.1) z :=
    ((contDiffAt_pi.mpr hrows).continuousAt).comp continuous_fst.continuousAt
  exact hc.tendsto.eventually hi.eventually

theorem normal_near (e : Charts δ r V) (z₀ : Parameters δ r) (c ν : Tuple δ r → Site d)
    (hφ : ∀ i, ContDiffAt ℝ 2 (fun y => (e i y : Site d)) (z₀.1 i))
    {a b : ℝ} {pL pR : Site d} (hab : a < b)
    (L : Continued e z₀.1 c ν a pL) (R : Continued e z₀.1 c ν b pR) :
    ∀ᶠ z in 𝓝 z₀, ν z.1 ∈ (chordTangents (fun i y => (e i y : Site d)) z)ᗮ := by
  let φ (i : Fin (r+1)) (y : Site δ) : Site d := e i y
  have hdiff (i) : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (φ i) (z.1 i) := by
    have hc : ContinuousAt (fun z : Parameters δ r => z.1 i) z₀ :=
      (continuous_apply i).continuousAt.comp continuous_fst.continuousAt
    exact hc.tendsto.eventually ((hφ i).eventually (by norm_num) |>.mono
      fun _ h => h.differentiableAt (by norm_num))
  have hlr := L.param_smooth.continuousAt.eventually_lt R.param_smooth.continuousAt
    (by simpa only [L.param_at,R.param_at] using hab)
  have hf : Tendsto (Prod.fst : Parameters δ r → Tuple δ r) (𝓝 z₀) (𝓝 z₀.1) :=
    continuous_fst.continuousAt
  filter_upwards [hf.eventually L.valid,hf.eventually R.valid,hf.eventually hlr,
    eventually_all.mpr hdiff] with z hl hr hlt hs
  have hrows (t : ℝ) (p : Site d)
      (H : let B := sphere (c z.1) (anchor e z.1) (ν z.1) t
         Disjoint V (ball B.1 B.2) ∧ ballContacts V B = insert p (range (sites e z.1))) :=
    rows_of_support e z.1 (sphere (c z.1) (anchor e z.1) (ν z.1) t).1
      (sphere (c z.1) (anchor e z.1) (ν z.1) t).2
      ((support_iff_empty_ball _ _ (norm_nonneg _)).mpr H.1)
      (fun i => H.2 ▸ mem_insert_of_mem _ (mem_range_self i)) hs
  have hlhs := hrows _ _ hl
  have hrhs := hrows _ _ hr
  have hrow (k) : ⟪siteRows φ z.1 k,ν z.1⟫_ℝ = 0 := by
    have H := (hlhs k).trans (hrhs k).symm
    change ⟪_,c z.1 + (L.param z.1/2) • ν z.1⟫_ℝ = ⟪_,c z.1 + (R.param z.1/2) • ν z.1⟫_ℝ at H
    simp only [inner_add_right,real_inner_smul_right] at H
    have eqn : (R.param z.1 - L.param z.1) * ⟪siteRows φ z.1 k,ν z.1⟫_ℝ = 0 := by
      dsimp only [φ] at H ⊢; linarith
    exact (mul_eq_zero.mp eqn).resolve_left (sub_ne_zero.mpr hlt.ne')
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hle : chordTangents φ z ≤ LinearMap.ker (innerSL ℝ (ν z.1)).toLinearMap := by
    rw [← span_siteRows φ z]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change ⟪ν z.1,_⟫_ℝ = 0
    rw [real_inner_comm]; exact hrow k
  rw [real_inner_comm]
  exact hle hy

private theorem continuous_weights (i : Fin (r+1)) :
    Continuous (fun z : Parameters δ r => weights z i) := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [weights,Fin.lastCases_last]
    fun_prop
  · simp only [weights,Fin.lastCases_castSucc]
    exact (continuous_apply k).comp continuous_snd

private theorem axis_kernel {W : Submodule ℝ (Site d)} {N : Site d} {β : ℝ}
    (hβ : 0 < β) (hN : N ≠ 0) (hmem : N ∈ Wᗮ) (hd : 0 < d)
    (hW : Module.finrank ℝ W = d-1) : W = (axis N β).ker := by
  have hdim := W.finrank_add_finrank_orthogonal
  have hdE : Module.finrank ℝ (Site d) = d := by simp [Site]
  have hone : Module.finrank ℝ Wᗮ = 1 := by omega
  have hn := eq_span_singleton_of_mem_of_finrank_eq_one hone hmem hN
  rw [← W.orthogonal_orthogonal,hn]
  ext v
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,LinearMap.mem_ker,axis_apply]
  simp [hβ.ne']

theorem uniform_secant_frame (e : Charts δ r V) (z₀ : Parameters δ r) (c ν : Tuple δ r → Site d)
    (β : ℝ) (hβ : 0 < β) (hδ : 0 < δ) (hd : d = (r+1)*(δ+1))
    (rank : Module.finrank ℝ (chordTangents (fun i u => (e i u : Site d)) z₀) = d-1)
    (hφ : ∀ i, ContDiffAt ℝ 2 (fun y => (e i y : Site d)) (z₀.1 i))
    (hn : ContDiffAt ℝ 1 ν z₀.1) (hN : ν z₀.1 ≠ 0)
    (first : ∀ i, 0 < z₀.2 i) (last : 0 < 1-∑ i, z₀.2 i)
    {a b : ℝ} {pL pR : Site d} (hab : a < b)
    (L : Continued e z₀.1 c ν a pL) (R : Continued e z₀.1 c ν b pR) :
    ∃ W ∈ 𝓝 z₀, ∃ R₀ > (0:ℝ), ∀ z ∈ W,
      (∀ i j, ‖signedDir e z.1 i j‖ = 1) ∧
      ∃ (hp : ∀ i, axis (ν z.1) β (relative e z i) = 0)
        (he : ∀ i j, axis (ν z.1) β (signedDir e z.1 i j) = 0),
      ∀ t ∈ Ioc (0:ℝ) 1, closedBall 0 (R₀*t) ⊆ convexHull ℝ
        (range (ideal (axis (ν z.1) β) (relative e z) (signedDir e z.1) hp he t)) := by
  have : Nonempty (Fin δ) := ⟨⟨0,hδ⟩⟩
  let φ (i : Fin (r+1)) (y : Site δ) : Site d := e i y
  have hcN : ContinuousAt (fun z : Parameters δ r => ν z.1) z₀ :=
    hn.continuousAt.comp continuous_fst.continuousAt
  have hfst : Tendsto (Prod.fst : Parameters δ r → Tuple δ r) (𝓝 z₀) (𝓝 z₀.1) :=
    continuous_fst.continuousAt
  have hs (i) : ∀ᶠ z : Parameters δ r in 𝓝 z₀, ContDiffAt ℝ 2 (φ i) (z.1 i) :=
    ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.eventually
      ((hφ i).eventually (by norm_num))
  have hweight (i) : 0 < weights z₀ i := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [weights] using last
    · simpa [weights] using first k
  have hw (i) : ∀ᶠ z in 𝓝 z₀, 0 < weights z i :=
    (continuous_weights i).continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioi (hweight i))
  have H : ∀ᶠ z in 𝓝 z₀,
      (∀ i, ContDiffAt ℝ 2 (φ i) (z.1 i)) ∧ (∀ i, 0 < weights z i) ∧
      LinearIndependent ℝ (siteRows φ z.1) ∧ ν z.1 ∈ (chordTangents φ z)ᗮ ∧
      ContDiffAt ℝ 1 ν z.1 ∧ ν z.1 ≠ 0 := by
    filter_upwards [eventually_all.mpr hs,eventually_all.mpr hw,full_rank_near e z₀ hd rank hφ,
        normal_near e z₀ c ν hφ hab L R,hfst.eventually (hn.eventually (by norm_num)),
        hcN.eventually ((isClosed_singleton.isOpen_compl).mem_nhds hN)]
      with z h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  obtain ⟨ρ,hρ,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp H
  let K := closedBall z₀ ρ
  have HK (z) (hz : z ∈ K) := hK hz
  let Z (z : Parameters δ r) := axis (ν z.1) β
  have kernel (z) (hz : z ∈ K) : chordTangents φ z = (Z z).ker := by
    apply axis_kernel hβ (HK z hz).2.2.2.2.2 (HK z hz).2.2.2.1
    · rw [hd]; positivity
    · rw [← span_siteRows φ z,finrank_span_eq_card (HK z hz).2.2.1]
      simp [Rows,hd,Nat.mul_add]; omega
  have hspan z (hz : z ∈ K) := (span_signed e z (HK z hz).2.1).trans (kernel z hz)
  have hP z (hz : z ∈ K) i : Z z (relative e z i) = 0 := by
    apply (kernel z hz).le (relative_mem e z i)
  have hE z (hz : z ∈ K) i j : Z z (signedDir e z.1 i j) = 0 := by
    apply (kernel z hz).le
    exact Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨i,signed_in_tangent e z.1 i j⟩))
  have hcols z (hz : z ∈ K) (i : Fin (r+1)) (j : Fin δ) : tangentCol e z.1 i j ≠ 0 := by
    change siteRows φ z.1 (Sum.inr (i,j)) ≠ 0
    exact (HK z hz).2.2.1.ne_zero (Sum.inr (i,j))
  have unit' z (hz : z ∈ K) i (j : Fin δ × Bool) : ‖signedDir e z.1 i j‖ = 1 := by
    have h := unit_norm _ (hcols z hz i j.1)
    unfold signedDir; split <;> simpa using h
  have hsite i : ContinuousOn (fun z => relative e z i) K := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.sub
    · exact ((HK z hz).1 i).continuousAt.comp
        (f := fun z : Parameters δ r => z.1 i) ((continuous_apply i).comp continuous_fst).continuousAt
    · exact (contDiffAt_secantMap (φ := φ) (z := z) (fun k => ((HK z hz).1 k).of_le (by norm_num))).continuousAt
  have hdir i (j : Fin δ × Bool) : ContinuousOn (fun z : Parameters δ r => signedDir e z.1 i j) K := by
    intro z hz
    have h := (((rows_smooth φ z.1 (HK z hz).1).1 (.inr (i,j.1))).continuousAt).comp
      (f := (Prod.fst : Parameters δ r → Tuple δ r)) continuous_fst.continuousAt
    change ContinuousAt (fun z : Parameters δ r => tangentCol e z.1 i j.1) z at h
    have ht := (h.norm.inv₀ (norm_ne_zero_iff.mpr (hcols z hz i j.1))).smul h
    unfold signedDir
    split
    · exact ht.neg.continuousWithinAt
    · exact ht.continuousWithinAt
  obtain ⟨R₀,hR₀,all⟩ := exists_uniform_interface_frame (isCompact_closedBall z₀ ρ)
    Z (fun z => ν z.1) (relative e) weights (fun z => signedDir e z.1)
    (fun z hz => (((HK z hz).2.2.2.2.1.continuousAt).comp continuous_fst.continuousAt).continuousWithinAt)
    (fun z hz => by rw [show Z z (ν z.1) = ⟪ν z.1,ν z.1⟫_ℝ/β from axis_apply _ _ _]
                    exact div_ne_zero (fun he => (HK z hz).2.2.2.2.2 (inner_self_eq_zero.mp he)) hβ.ne')
    hsite (fun i => (continuous_weights i).continuousOn) hdir
    (fun z hz i => ((HK z hz).2.1 i).le) (fun z _ => weight_sum z)
    (fun z _ => by simp only [relative,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
                      weight_sum,one_smul,← query_sum,sub_self])
    (fun z _ i j => ⟨(j.1,!j.2),by cases j with | mk k b => cases b <;> simp [signedDir]⟩)
    hP hE hspan
  exact ⟨K,closedBall_mem_nhds _ hρ,R₀,hR₀,fun z hz =>
    ⟨unit' z hz,hP z hz,hE z hz,all z hz⟩⟩

end Crossings.InterfaceSecantFrames
