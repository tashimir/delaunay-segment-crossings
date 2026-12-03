-- Used in fourth-order contact on a connected analytic curve.
import Crossings.PerturbedTiltFamily

noncomputable section
namespace Crossings.PerturbedTilt
open Set Filter Metric CircleGeometry HelicalContact HelicalAngularCharts SupportSlopes
open scoped Topology InnerProductSpace

private theorem independent {q : Data} (hn : det q≠0) :
    LinearIndependent ℝ ![q.1 0-q.1 2,q.1 1-q.1 2] := by
  rw [linearIndependent_fin2]
  constructor
  · intro hz
    have h₀ := congrArg (fun x : Space => x 0) hz
    have h₁ := congrArg (fun x : Space => x 1) hz
    apply hn
    change chord q 1 0=0 at h₀
    change chord q 1 1=0 at h₁
    simp [det,h₀,h₁]
  · intro c hc
    have h₀ := congrArg (fun x : Space => x 0) hc
    have h₁ := congrArg (fun x : Space => x 1) hc
    change c*chord q 1 0=chord q 0 0 at h₀
    change c*chord q 1 1=chord q 0 1 at h₁
    apply hn
    rw [det,←h₀,←h₁]
    ring

set_option maxHeartbeats 400000 in

theorem uniform_four_sites : ∃ δ>(0:ℝ), ∃ C>(0:ℝ), ∀ (front : ℝ→Space) (rear : Bool→ℝ→Space)
    (t e f g w : ℝ), Differentiable ℝ front → 0<w → e∈Icc (1:ℝ) 2 → f<g →
    (∀ k∈Icc (0:ℝ) 4, ∀ u∈Icc f g, ∃ ξ∈Icc (1:ℝ) 2,
      dist (ideal e k ξ) (data front rear t e f w k u)<δ) →
    let a := rear true t
    let b := rear false (t+e*w^3)
    let S := ({a,b,front f,front g}:Set Space)
    AffineIndependent ℝ (![a,b,front f,front g] : Fin 4 → Space) ∧
      (∀ k∈Icc (0:ℝ) 4, ‖(correction front rear t e f w k).grad‖≤C*(w^3)^2 ∧
        |(correction front rear t e f w k).intercept|≤C*(w^3)^2) ∧
      ∃ k∈Ioo (0:ℝ) 4, ∀ z∈S, correctedPower front rear t e f w k z=0 := by
  obtain ⟨δ,hδ,C,hC,est⟩ := uniform_tolerance
  refine ⟨δ,hδ,C,hC,?_⟩
  intro front rear t e f g w hd hw he hfg close a b S
  let D := data front rear t e f w
  let Q := fun k u => correctedPower front rear t e f w k (front u)
  have hf : f∈Icc f g := left_mem_Icc.mpr hfg.le
  have κ₀ : (0:ℝ)∈Icc 0 4 := by constructor <;> norm_num
  have κ₄ : (4:ℝ)∈Icc 0 4 := by constructor <;> norm_num
  have atF (k) (hk : k∈Icc 0 4) :
      det (D k f)≠0 ∧ ‖grad (D k f)‖≤C ∧ |intercept (D k f)|≤C := by
    obtain ⟨ξ,hξ,hq⟩ := close k hk f hf
    have bnd := est e he k hk ξ hξ _ hq
    exact ⟨bnd.1,bnd.2.1,bnd.2.2.1⟩
  have hit (k) (hk : k∈Icc 0 4) :
      ∀ z∈({a,b,front f}:Set Space), correctedPower front rear t e f w k z=0 := by
    have eq (i : Fin 3) := incidence (D k f) (atF k hk).1 i
    have proj (z : Space) : (correction front rear t e f w k).eval z=
        (w^3)^2*(⟪grad (D k f),z⟫_ℝ+intercept (D k f)) := by
      simp only [correction,Plane.eval,real_inner_smul_left,mul_add,D]
    intro z hz
    rw [correctedPower,proj]
    rcases hz with rfl|rfl|last
    · rw [show ⟪grad (D k f),a⟫_ℝ+intercept (D k f)=power (t+k*w^3) a/(w^3)^2 from eq 0]
      field_simp; ring
    · rw [show ⟪grad (D k f),b⟫_ℝ+intercept (D k f)=power (t+k*w^3) b/(w^3)^2 from eq 1]
      field_simp; ring
    · obtain rfl := mem_singleton_iff.mp last
      rw [show ⟪grad (D k f),front f⟫_ℝ+intercept (D k f)=power (t+k*w^3) (front f)/(w^3)^2 from eq 2]
      field_simp; ring
  have derivQ (k u : ℝ) : HasDerivAt (Q k) ((w^3)^2*slope (D k u)) u :=
    front_derivative front rear t e f w k u hw (hd u)
  have err (k) (hk : k∈Icc 0 4) (u) (hu : u∈Icc f g) : ∃ ξ∈Icc (1:ℝ) 2,
      |slope (D k u)-(ξ^3/3-(2*e*k-e^2)/Real.sqrt 2)|≤1/6 := by
    obtain ⟨ξ,hξ,hq⟩ := close k hk u hu
    exact ⟨ξ,hξ,slope_ideal e k ξ ▸ (est e he k hk ξ hξ _ hq).2.2.2⟩
  have lo (u) (hu : u∈Ioo f g) : 0<deriv (Q 0) u := by
    obtain ⟨ξ,hξ,hl⟩ := err 0 κ₀ u ⟨hu.1.le,hu.2.le⟩
    rw [(derivQ 0 u).deriv]
    apply mul_pos (by positivity)
    apply (CurveQuartet.helical_slope_signs hξ he (right:=ξ^3/3-(8*e-e^2)/Real.sqrt 2) ?_ (by simp)).1
    simpa [neg_div] using hl
  have hi (u) (hu : u∈Ioo f g) : deriv (Q 4) u<0 := by
    obtain ⟨ξ,hξ,hr⟩ := err 4 κ₄ u ⟨hu.1.le,hu.2.le⟩
    rw [(derivQ 4 u).deriv]
    apply mul_neg_of_pos_of_neg (by positivity)
    apply (CurveQuartet.helical_slope_signs hξ he (left:=ξ^3/3+e^2/Real.sqrt 2) (by simp) ?_).2
    rwa [show 2*e*4=8*e by ring] at hr
  obtain ⟨positive,negative,k,hk,zero⟩ := CurveQuartet.tilt_root (Q:=Q) (by norm_num : (0:ℝ)<4) hfg
    (fun j hj => hit j hj _ (by simp)) (time_continuous front rear t e f w (front g)).continuousOn
    (fun u _ => (derivQ 0 u).continuousAt.continuousWithinAt)
    (fun u _ => (derivQ 4 u).continuousAt.continuousWithinAt) lo hi
  have planes (j) (hj : j∈Icc 0 4) (z) (hz : z∈({a,b,front f}:Set Space)) :
      gap SphereSupport.height (totalPlane (t+j*w^3) (correction front rear t e f w j)) z=0 := by
    rw [total_gap]
    exact hit j hj _ hz
  have off : front g∉affineSpan ℝ ({a,b,front f}:Set Space) := by
    apply CurveQuartetSphere.fourth_off_plane (planes 0 κ₀) (planes 4 κ₄)
    simp only [total_gap]
    exact ne_of_gt (lt_trans negative positive)
  refine ⟨CurveSimultaneousIncidence.independent_four (independent (q:=D 0 f) (atF 0 κ₀).1) off,?_,k,hk,?_⟩
  · intro j hj
    obtain ⟨_,hg,hi'⟩ := atF j hj
    simp only [correction,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (w^3))]
    exact ⟨(mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans_eq (mul_comm ..),
      (mul_le_mul_of_nonneg_left hi' (sq_nonneg _)).trans_eq (mul_comm ..)⟩
  · intro z hz
    have hwk := hit k ⟨hk.1.le,hk.2.le⟩
    rcases hz with rfl|rfl|rfl|last
    · exact hwk _ (by simp)
    · exact hwk _ (by simp)
    · exact hwk _ (by simp)
    · exact (mem_singleton_iff.mp last) ▸ zero

end Crossings.PerturbedTilt
