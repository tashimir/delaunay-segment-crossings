-- Positive weights force all competing supports to touch the same sites.
import Crossings.BaseEndpoints

noncomputable section

namespace Crossings.PencilUniqueness

open Set Filter Crossings.Secant Crossings.BasePencil Crossings.BaseEndpoints
open Crossings.OrdinaryPower Crossings.SphereSupport Crossings.SupportSlopes Crossings.FiniteContacts
open scoped Topology InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem positive_atoms {ι : Type*} [Fintype ι] {V : Set E} {H : E → ℝ}
    {u v : Plane E} (w : ι → ℝ) (p : ι → E) (hw : ∀ i, 0 < w i) (sum : ∑ i, w i = 1)
    (hu : ∀ i, p i ∈ contacts V H u) (hv : IsSupport V H v)
    (hval : u.eval (∑ i, w i • p i) = v.eval (∑ i, w i • p i)) :
    ∀ i, p i ∈ contacts V H v := by
  have hmean (f : Plane E) : f.eval (∑ i, w i • p i) = ∑ i, w i*f.eval (p i) := by
    simp only [Plane.eval,inner_sum,real_inner_smul_right,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,sum,one_mul]
  have hsum : ∑ i, w i*(u.eval (p i)-v.eval (p i)) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← hmean,hval,sub_self]
  have hn i : 0 ≤ w i*(u.eval (p i)-v.eval (p i)) :=
    mul_nonneg (hw i).le (sub_nonneg.mpr ((hv _ (hu i).1).trans_eq (hu i).2.symm))
  intro i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hsum i (Finset.mem_univ _)
  exact ⟨(hu i).1,(sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hw i).ne')).symm.trans (hu i).2⟩

variable {δ r d : ℕ} {V : Set (Site d)}

theorem rows_of_support (e : Charts δ r V) (x : Tuple δ r) (C : Site d) (s : ℝ)
    (hs : IsSupport V height (powerPlane C (s^2)))
    (hz : ∀ i, sites e x i ∈ ballContacts V (C,s))
    (hφ : ∀ i, DifferentiableAt ℝ (fun y => (e i y : Site d)) (x i)) :
    ∀ k, ⟪siteRows (fun i y => (e i y : Site d)) x k,C⟫_ℝ =
      siteRhs (fun i y => (e i y : Site d)) x k := by
  let φ (i : Fin (r+1)) (y : Site δ) : Site d := e i y
  have he (i) : ‖φ i (x i)-C‖^2 = s^2 := sub_eq_zero.mp (mem_ballContacts.mp (hz i)).2
  rintro (k | ⟨i,k⟩)
  · change ⟪φ k.castSucc (x k.castSucc)-φ (Fin.last r) (x (Fin.last r)),C⟫_ℝ = _
    have h := (he k.castSucc).trans (he (Fin.last r)).symm
    simp only [norm_sub_sq_real] at h
    change _ = (‖φ k.castSucc (x k.castSucc)‖^2-‖φ (Fin.last r) (x (Fin.last r))‖^2)/2
    rw [inner_sub_left]
    linarith
  · have hm : IsLocalMin (fun y => ‖φ i y-C‖^2) (x i) := by
      apply Filter.Eventually.of_forall
      intro y
      have hh := sub_nonneg.mpr (hs _ (e i y).property)
      change 0 ≤ gap height (powerPlane C (s^2)) (φ i y) at hh
      rw [gap_eq_power] at hh
      exact (he i).le.trans (sub_nonneg.mp hh)
    have hd := (((hφ i).hasFDerivAt.sub_const C).norm_sq).fderiv
    have h0 := hm.fderiv_eq_zero
    rw [hd] at h0
    let t := (EuclideanSpace.basisFun (Fin δ) ℝ) k
    have hv := DFunLike.congr_fun h0 t
    change (2:ℕ) • ⟪φ i (x i)-C,fderiv ℝ (φ i) (x i) t⟫_ℝ = 0 at hv
    rw [real_inner_comm,inner_sub_right,two_nsmul] at hv
    change ⟪fderiv ℝ (φ i) (x i) t,C⟫_ℝ = ⟪fderiv ℝ (φ i) (x i) t,φ i (x i)⟫_ℝ
    linarith

theorem centres_on_line (e : Charts δ r V) (z : Parameters δ r) (N C C' : Site d)
    (hN : N ≠ 0) (hn : N ∈ (chordTangents (fun i y => (e i y : Site d)) z)ᗮ)
    (hd : d = (r+1)*(δ+1))
    (hrank : Module.finrank ℝ (chordTangents (fun i y => (e i y : Site d)) z) = d-1)
    (hφ : ∀ i, DifferentiableAt ℝ (fun y => (e i y : Site d)) (z.1 i))
    (s s' : ℝ) (hc : IsSupport V height (powerPlane C (s^2)))
    (hc' : IsSupport V height (powerPlane C' (s'^2)))
    (hz : ∀ i, sites e z.1 i ∈ ballContacts V (C,s))
    (hz' : ∀ i, sites e z.1 i ∈ ballContacts V (C',s')) :
    ∃ a : ℝ, C' = C + (a/2) • N := by
  let φ (i : Fin (r+1)) (y : Site δ) : Site d := e i y
  let W := chordTangents φ z
  have hdim := W.finrank_add_finrank_orthogonal
  have hdpos : 1 ≤ d := by rw [hd]; exact Nat.mul_pos (by omega) (by omega)
  have hdimE : Module.finrank ℝ (Site d) = d := by simp [Site]
  change Module.finrank ℝ W = d-1 at hrank
  have hone : Module.finrank ℝ Wᗮ = 1 := by omega
  have hrow := rows_of_support e z.1 C s hc hz hφ
  have hrow' := rows_of_support e z.1 C' s' hc' hz' hφ
  have hm : C'-C ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hle : W ≤ LinearMap.ker (innerSL ℝ (C'-C)).toLinearMap := by
      rw [show W = Submodule.span ℝ (range (siteRows φ z.1)) from (span_siteRows φ z).symm]
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change ⟪C'-C,siteRows φ z.1 k⟫_ℝ = 0
      rw [real_inner_comm,inner_sub_right]
      exact sub_eq_zero.mpr ((hrow' k).trans (hrow k).symm)
    rw [real_inner_comm]
    exact hle hv
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hone hn hN] at hm
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨2*t,?_⟩
  rw [show 2*t/2=t by ring,ht]
  abel

theorem unique_from_extra {C C' N p p₀ : E} {s s' : ℝ} (hline : ∃ a : ℝ, C' = C+(a/2) • N)
    (hL : ‖p-C‖^2 = s^2) (hL₀ : ‖p₀-C‖^2 = s^2)
    (hR : ‖p-C'‖^2 = s'^2) (hR₀ : ‖p₀-C'‖^2 = s'^2)
    (htrans : ⟪N,p-p₀⟫_ℝ ≠ 0) : C' = C ∧ s'^2 = s^2 := by
  obtain ⟨a,rfl⟩ := hline
  have hval : EndpointPower.power C p₀ N a p = 0 := sub_eq_zero.mpr (hR.trans hR₀.symm)
  have base : EndpointPower.power C p₀ N 0 p = 0 := by
    simpa [EndpointPower.power] using (sub_eq_zero.mpr (hL.trans hL₀.symm))
  rw [EndpointPower.power_increment C p₀ N p 0 a,base,sub_zero,zero_sub,neg_eq_zero] at hval
  have ha := (mul_eq_zero.mp hval).resolve_right htrans
  subst a
  have hr : ‖p₀-C‖^2 = s'^2 := by simpa using hR₀
  exact ⟨by simp,hr.symm.trans hL₀⟩

theorem base_height_quadratic (C P N q y : E) {l h σ b K t : ℝ}
    (hσ : 0 < σ) (hwidth : σ ≤ h-l) (hb : 0 < b)
    (hq : ⟪N,q-P⟫_ℝ = 0)
    (hL : EndpointPower.power C P N l y ∈ Icc 0 (K*t^2))
    (hR : EndpointPower.power C P N h y ∈ Icc 0 (K*t^2)) :
    |⟪N,y-q⟫_ℝ/b| ≤ (K/(b*σ))*t^2 := by
  have H := EndpointPower.power_increment C P N y l h
  have hdiff : (h-l)*⟪N,y-P⟫_ℝ = EndpointPower.power C P N l y - EndpointPower.power C P N h y := by linarith
  have hgap : |(h-l)*⟪N,y-P⟫_ℝ| ≤ K*t^2 := by
    rw [hdiff,abs_le]
    exact ⟨by linarith [hL.1,hR.2],by linarith [hL.2,hR.1]⟩
  rw [abs_mul, abs_of_pos (hσ.trans_le hwidth)] at hgap
  have hcom := (mul_le_mul_of_nonneg_right hwidth (abs_nonneg ⟪N,y-P⟫_ℝ)).trans hgap
  have hsame : ⟪N,y-q⟫_ℝ = ⟪N,y-P⟫_ℝ := by simp only [inner_sub_right] at hq ⊢; linarith
  rw [hsame,abs_div,abs_of_pos hb]
  apply (div_le_iff₀ hb).mpr
  calc
    _ ≤ K*t^2/σ := (le_div_iff₀ hσ).mpr (by linarith)
    _ = K/(b*σ)*t^2*b := by field_simp

end Crossings.PencilUniqueness
