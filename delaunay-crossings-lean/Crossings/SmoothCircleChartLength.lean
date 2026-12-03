-- An increasing local phase change preserves the mass of a helix window under normalized arclength.
import Crossings.SmoothCircleLength
import Mathlib.Geometry.Manifold.ChartedSpace

noncomputable section
namespace Crossings.SmoothCircleChartLength
open Set Function Filter MeasureTheory Real CircleGeometry CurveArcLengthWindows CurveArcSampling SmoothCircleLength
open scoped ENNReal ContDiff Topology

@[instance_reducible] def manifold (L : Loop) : ChartedSpace ℝ L.Γ := by
  let : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩
  have loc : IsLocalHomeomorph ((↑) : ℝ → AddCircle (2*π:ℝ)) := by
    intro x
    refine ⟨AddCircle.openPartialHomeomorphCoe (2*π:ℝ) (x-π),?_,rfl⟩
    change x-π<x ∧ x<x-π+2*π
    constructor <;> linarith [pi_pos]
  let : ChartedSpace ℝ Angle := loc.chartedSpace
    (fun a => by induction a using Angle.induction_on with | _ t => exact ⟨t,rfl⟩)
  have emb : Topology.IsEmbedding (L.circle : Angle → Space) := L.embedded.isEmbedding
  let H : Angle ≃ₜ L.Γ := emb.toHomeomorph
  exact H.chartedSpace

theorem on_arc (L : Loop) (f : ℝ → Space) (θ : ℝ → ℝ) {T : ℝ}
    (smooth : ∀ t∈Icc 0 T, ContDiffAt ℝ 2 θ t)
    (pos : ∀ t∈Icc 0 T, 0<deriv θ t)
    (inside : MapsTo θ (Icc 0 T) periodSet)
    (germ : ∀ t∈Icc 0 T, (L.curve ∘ θ) =ᶠ[𝓝 t] f) :
    OnArc L.sampling f 0 T L.length 1 1 := by
  intro u v hu uv hv
  have sub : Icc u v ⊆ Icc 0 T := Icc_subset_Icc hu hv
  have diff (t : ℝ) (ht : t∈Icc u v) : HasDerivAt θ (deriv θ t) t :=
    ((smooth t (sub ht)).differentiableAt (by norm_num)).hasDerivAt
  have mon : MonotoneOn θ (Icc u v) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
      (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (diff t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (pos t (sub (interior_subset ht))).le)
  have cuv : ContinuousOn θ (Icc u v) := fun t ht => (diff t ht).continuousAt.continuousWithinAt
  have imageEq := cuv.image_Icc_of_monotoneOn uv mon
  have θuv := mon (left_mem_Icc.mpr uv) (right_mem_Icc.mpr uv) uv
  have setEq : f '' Icc u v = L.curve '' Icc (θ u) (θ v) := by
    rw [← imageEq, image_image]
    exact image_congr fun t ht => ((germ t (sub ht)).eq_of_nhds).symm
  have si : Icc (θ u) (θ v) ⊆ periodSet := by
    rw [←imageEq]
    rintro x ⟨t,ht,rfl⟩
    exact inside (sub ht)
  have speedEq (t : ℝ) (ht : t∈Icc u v) :
      ‖deriv f t‖ = (L.speed ∘ θ) t * deriv θ t := by
    have d := ((L.smooth.differentiable (by simp)).differentiableAt (x:=θ t)).hasDerivAt
    have comp := d.scomp t (diff t ht)
    rw [← (germ t (sub ht)).deriv_eq]
    rw [comp.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (pos t (sub ht)),mul_comm]
    rfl
  have dcont : ContinuousOn (deriv θ) (Icc u v) := fun t ht =>
    ((smooth t (sub ht)).derivWithin (by norm_num : (1:ℕ∞ω)+1≤2)).continuousAt.continuousWithinAt
  have integral := intervalIntegral.integral_comp_mul_deriv (a:=u) (b:=v)
    (f:=θ) (f':=deriv θ) (g:=L.speed) (by simpa only [uIcc_of_le uv] using diff)
    (by simpa only [uIcc_of_le uv] using dcont) L.speed_continuous
  rw [intervalIntegral.integral_of_le uv,intervalIntegral.integral_of_le θuv] at integral
  have eqIntegral : (∫ t in Icc u v, ‖deriv f t‖) = ∫ x in Icc (θ u) (θ v), L.speed x := by
    calc
      _ = ∫ t in Icc u v, (L.speed ∘ θ) t * deriv θ t :=
        setIntegral_congr_fun measurableSet_Icc speedEq
      _ = _ := by simpa only [integral_Icc_eq_integral_Ioc] using integral
  rw [setEq,L.image_mass measurableSet_Icc si,arcMass,eqIntegral,one_mul]
  exact ⟨le_rfl,le_rfl⟩

theorem germ_window (L : Loop) (f : ℝ → Space) (θ : ℝ → ℝ)
    (sm : ContDiffAt ℝ ∞ θ 0) (pos : 0<deriv θ 0)
    (mark : θ 0∈Ioo (-π) (-π+2*π))
    (germ : (L.curve ∘ θ) =ᶠ[𝓝 0] f) :
    ∃ w>0, ∀ T, T<w → OnArc L.sampling f 0 T L.length 1 1 := by
  have sm₂ : ContDiffAt ℝ 2 θ 0 := sm.of_le (by simp)
  have dc : ContinuousAt (deriv θ) 0 := (sm₂.derivWithin (by norm_num : (1:ℕ∞ω)+1≤2)).continuousAt
  have near := (sm₂.eventually (by simp)).and ((dc.eventually (lt_mem_nhds pos)).and
    ((sm.continuousAt.eventually (isOpen_Ioo.mem_nhds mark)).and (eventually_eventually_nhds.mpr germ)))
  obtain ⟨w,hw,ok⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨w,hw,fun T hT => ?_⟩
  have good (t : ℝ) (ht : t∈Icc 0 T) := ok (show t∈Metric.ball (0:ℝ) w by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hT)
  exact on_arc L f θ (fun t ht => (good t ht).1) (fun t ht => (good t ht).2.1)
    (fun t ht => Ioo_subset_Ico_self (good t ht).2.2.1) (fun t ht => (good t ht).2.2.2)

end Crossings.SmoothCircleChartLength
