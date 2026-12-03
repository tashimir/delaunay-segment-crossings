-- Realizing the matched contact germs on an embedded closed curve.
import Crossings.AnalyticQuartetGuards
import Crossings.SmoothCircleChartLength
import Crossings.SmoothHelixRealization

noncomputable section
namespace Crossings.AnalyticQuartetLoop
open Set Filter Metric Real CircleGeometry SmoothCircleLength HelicalAngularCharts
open HelicalContact AnalyticBandJets AnalyticQuartetGuards
open scoped Topology ContDiff

theorem common_charts (L : Loop) {γ : Fin 3 → ℝ → Space} {M : ℕ} (hM : 1≤M)
    (smooth : ∀ i, ContDiff ℝ ∞ (γ i)) (jets : Matches M γ)
    (inLoop : ∀ i, ∀ᶠ u in 𝓝 (0:ℝ), γ i u∈L.Γ) :
    ∃ r>0, ∀ i, MapsTo (γ i) (Ioo (-r) r) L.Γ ∧ InjOn (γ i) (Ioo (-r) r) := by
  let z (i : Fin 3) (u : ℝ) := γ i u 2
  have sz (i : Fin 3) : ContDiff ℝ ∞ (z i) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).contDiff.comp (smooth i)
  have dz (i : Fin 3) : deriv (z i) 0=1 := by
    have eqn := jets i 1 hM 2
    rw [iteratedDeriv_one,iteratedDeriv_one] at eqn
    change deriv (z i) 0 = deriv (fun u : ℝ => (base i).2+u) 0 at eqn
    exact eqn.trans ((hasDerivAt_id (0:ℝ)).const_add (base i).2).deriv
  have pos (i : Fin 3) : ∀ᶠ u in 𝓝 (0:ℝ), 0<deriv (z i) u := by
    have cont : Continuous (deriv (z i)) :=
      (contDiff_infty_iff_deriv.mp (sz i)).2.continuous
    exact cont.continuousAt.eventually (lt_mem_nhds (by rw [dz]; norm_num))
  obtain ⟨r,hr,fit⟩ := Metric.mem_nhds_iff.mp
    ((Filter.eventually_all.mpr inLoop).and (Filter.eventually_all.mpr pos))
  have inside {u : ℝ} (hu : u∈Ioo (-r) r) : u∈ball (0:ℝ) r := by
    simpa [mem_ball,Real.dist_eq,abs_lt] using hu
  refine ⟨r,hr,fun i => ⟨fun _ hu => (fit (inside hu)).1 i,?_⟩⟩
  have mono : StrictMonoOn (z i) (Ioo (-r) r) := strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (sz i).continuous.continuousOn (fun u hu => (fit (inside (interior_subset hu))).2 i)
  intro u hu v hv eqn
  exact mono.injOn hu hv (congrArg (fun x : Space => x 2) eqn)

def of_local_charts (L : Loop) (γ : Fin 3 → ℝ → Space) (θ : Fin 3 → ℝ → ℝ)
    {M : ℕ} (hM : 1≤M) (smooth : ∀ i, ContDiff ℝ ∞ (γ i)) (jets : Matches M γ)
    (germ : ∀ i, L.curve ∘ θ i =ᶠ[𝓝 (0:ℝ)] γ i)
    (outside : ∀ x∈L.Γ, (∀ i, x≠γ i 0) → 0<power 0 x) : Germs M where
  Γ := L.Γ
  γ := γ
  compact := L.compact
  manifold := SmoothCircleChartLength.manifold L
  smooth := smooth
  jets := jets
  charts := common_charts L hM smooth jets (fun i => by
    filter_upwards [germ i] with u hu
    exact ⟨(θ i u:Angle),hu⟩)
  exterior := outside

def of_shifted_loop (L : Loop) (s : Fin 3 → ℝ) {M : ℕ} (hM : 1≤M)
    (jets : Matches M (fun i u => L.curve (s i+u)))
    (outside : ∀ x∈L.Γ, (∀ i, x≠L.curve (s i)) → 0<power 0 x) : Germs M :=
  of_local_charts L (fun i u => L.curve (s i+u)) (fun i u => s i+u) hM
    (fun i => L.smooth.comp (contDiff_const.add contDiff_id)) jets
    (fun _ => Filter.EventuallyEq.rfl) (fun x hx hn => outside x hx (by simpa using hn))

theorem analytic_germs (c : ℝ → Space) (analytic : AnalyticOnNhd ℝ c univ)
    (regular : ∀ t, deriv c t≠0) (per : Function.Periodic c (2*π))
    (embedded : Topology.IsClosedEmbedding (per.lift : Angle → Space))
    (s : Fin 3 → ℝ) {M : ℕ} (hM : 1≤M)
    (jets : Matches M (fun i u => c (s i+u)))
    (outside : ∀ x∈range c, (∀ i, x≠c (s i)) → 0<power 0 x) :
    ∃ G : Germs M, G.Γ=range c ∧ G.γ=fun i u => c (s i+u) := by
  let L : Loop := ⟨c,analytic.contDiff,regular,per,embedded⟩
  have image : range c=L.Γ := L.range_curve
  exact ⟨of_shifted_loop L s hM jets (fun x hx => outside x (image.symm ▸ hx)),image.symm,rfl⟩

theorem smooth_witness : ∃ L : Loop, ∀ M : ℕ, 1≤M →
    ∃ G : Germs M, G.Γ=L.Γ ∧ G.γ=helix := by
  obtain ⟨c,per,sm,regular,embed,arcs,strict⟩ := SmoothHelixRealization.realization
  let L : Loop := ⟨c,sm,regular,per,embed⟩
  let θ (i : Fin 3) (u : ℝ) := HelicalPolarCharts.offset i+angle i u
  have exterior (x : Space) (hx : x∈L.Γ) (hn : ∀ i, x≠helix i 0) : 0<power 0 x := by
    have mem : x∈range c := L.range_curve.symm ▸ hx
    have outside := strict x mem hn
    unfold power
    nlinarith [sq_nonneg (‖x-center 0‖-2)]
  refine ⟨L,fun M hM => ?_⟩
  let G := of_local_charts L helix θ hM helix_smooth (fun _ _ _ _ => rfl) arcs exterior
  exact ⟨G,rfl,rfl⟩

end Crossings.AnalyticQuartetLoop
