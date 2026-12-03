-- Uniform arclength bounds, on both sides of all three contact phases, for the same probability law on a single closed curve.
import Crossings.SmoothCircleChartLength
import Crossings.HelicalPolarCharts

noncomputable section
namespace Crossings.AnalyticShrinkingArcs
open Set Filter Real Metric MeasureTheory CircleGeometry SmoothCircleLength CurveArcSampling CurveMeasuredGrid
open scoped Topology ContDiff

theorem mass_bounds (L : Loop) (γ : Fin 3 → ℝ → Space) (θ : Fin 3 → ℝ → ℝ)
    (smooth : ∀ i, ContDiff ℝ ∞ (γ i)) (phase : ∀ i, ContDiffAt ℝ ∞ (θ i) 0)
    (pos : ∀ i, 0<deriv (θ i) 0) (mark : ∀ i, θ i 0∈Ioo (-π) (-π+2*π))
    (germs : ∀ i, (L.curve ∘ θ i) =ᶠ[𝓝 0] γ i) :
    ∃ r>0, ∃ l>0, ∃ H>0, ∀ i, ArcBounds L.sampling (Icc (-r) r) (γ i) l H := by
  have each (i : Fin 3) : ∀ᶠ u : ℝ in 𝓝 0, ContDiffAt ℝ 2 (θ i) u ∧
      0<deriv (θ i) u ∧ θ i u∈periodSet ∧ (L.curve ∘ θ i) =ᶠ[𝓝 u] γ i := by
    have sm₂ : ContDiffAt ℝ 2 (θ i) 0 := (phase i).of_le (by simp)
    have ct : ContinuousAt (deriv (θ i)) 0 := (sm₂.derivWithin (by norm_num : (1:ℕ∞ω)+1≤2)).continuousAt
    filter_upwards [sm₂.eventually (by simp),ct.eventually (lt_mem_nhds (pos i)),
      (phase i).continuousAt.eventually (isOpen_Ioo.mem_nhds (mark i)),
      eventually_eventually_nhds.mpr (germs i)] with u sm hp hm eqn
    exact ⟨sm,hp,Ioo_subset_Ico_self hm,eqn⟩
  obtain ⟨R,hR,near⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr each)
  let r := R/2
  have hr : 0<r := half_pos hR
  let shift := fun t : ℝ => t-r
  let F := fun i => γ i ∘ shift
  let Φ := fun i => θ i ∘ shift
  have sshift : ContDiff ℝ ∞ shift := contDiff_id.sub contDiff_const
  have dshift (t : ℝ) : HasDerivAt shift 1 t := (hasDerivAt_id t).sub_const r
  have ins {t : ℝ} (ht : t∈Icc 0 (2*r)) : shift t∈ball (0:ℝ) R := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    dsimp [shift,r] at *
    constructor <;> linarith [ht.1,ht.2]
  have h {t : ℝ} (ht : t∈Icc 0 (2*r)) (i : Fin 3) : HasDerivAt (Φ i) (deriv (θ i) (shift t)) t := by
    have d := ((near (ins ht) i).1.differentiableAt (by norm_num)).hasDerivAt
    simpa [Φ] using d.comp t (dshift t)
  have law (i : Fin 3) : OnArc L.sampling (F i) 0 (2*r) L.length 1 1 := by
    apply SmoothCircleChartLength.on_arc L (F i) (Φ i)
    · intro t ht
      exact (near (ins ht) i).1.comp t ((sshift.of_le (by simp)).contDiffAt)
    · intro t ht
      rw [(h ht i).deriv]
      exact (near (ins ht) i).2.1
    · exact fun _ ht => (near (ins ht) i).2.2.1
    · intro t ht
      exact (near (ins ht) i).2.2.2.comp_tendsto sshift.continuous.continuousAt.tendsto
  have reg (i : Fin 3) (t : ℝ) (ht : t∈Icc 0 (2*r)) : deriv (F i) t≠0 := by
    have d := ((L.smooth.differentiable (by simp) (Φ i t)).hasDerivAt).scomp t (h ht i)
    have idn : (L.curve ∘ Φ i) =ᶠ[𝓝 t] F i :=
      (near (ins ht) i).2.2.2.comp_tendsto sshift.continuous.continuousAt.tendsto
    rw [←idn.deriv_eq,d.deriv]
    exact smul_ne_zero (near (ins ht) i).2.1.ne' (L.regular _)
  obtain ⟨l,hl,H,hH,bounds⟩ := three_arcs L.sampling F (by positivity : 0≤2*r) L.length_pos
    zero_lt_one zero_lt_one (fun i => (contDiff_infty_iff_deriv.mp ((smooth i).comp sshift)).2.continuous.continuousOn)
    reg law
  refine ⟨r,hr,l,hl,H,hH,?_⟩
  intro i u v uv sub
  have endpoints := And.intro (sub (left_mem_Icc.mpr uv)).1 (sub (right_mem_Icc.mpr uv)).2
  have domain : Icc (u+r) (v+r)⊆Icc 0 (2*r) := Icc_subset_Icc (by linarith [endpoints.1]) (by linarith [endpoints.2])
  have image : F i '' Icc (u+r) (v+r) = γ i '' Icc u v := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t-r,⟨by linarith [ht.1],by linarith [ht.2]⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t+r,⟨by linarith [ht.1],by linarith [ht.2]⟩,by simp [F,shift]⟩
  have est := bounds i (u+r) (v+r) (by linarith) domain
  simpa only [image,add_sub_add_right_eq_sub] using est

theorem helical_mass_bounds (L : Loop) (γ : Fin 3 → ℝ → Space)
    (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (germs : ∀ i, (L.curve ∘ fun u => HelicalPolarCharts.offset i + HelicalAngularCharts.angle i u)
      =ᶠ[𝓝 0] γ i) :
    ∃ r>0, ∃ l>0, ∃ H>0, ∀ i, ArcBounds L.sampling (Icc (-r) r) (γ i) l H := by
  apply mass_bounds L γ (fun i u => HelicalPolarCharts.offset i+HelicalAngularCharts.angle i u) smooth
  · exact fun i => contDiffAt_const.add (HelicalPolarCharts.angle_smooth i)
  · intro i
    rw [((HelicalAngularCharts.angle_derivative i).const_add _).deriv]
    positivity
  · intro i
    rw [HelicalPolarCharts.angle_zero,add_zero,show -π+2*π=π by ring]
    exact HelicalPolarCharts.offset_mem i
  · exact germs

end Crossings.AnalyticShrinkingArcs
