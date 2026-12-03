-- Radius and height coordinates polynomial in the horizontal direction.
import Crossings.AnalyticPolarJets
import Crossings.SmoothHelixAssemblyCoordinates
import Crossings.SmoothAngularGraph

noncomputable section
namespace Crossings.AnalyticPolarPhysical
open Set Real Filter Function CircleGeometry AnalyticLinkStereography HelicalContact
open HelicalAngularCharts HelicalPolarCharts SmoothHelixAssembly
open scoped ContDiff Topology

def site (q : Plane) (a h : ℝ) : Space := world (vec (a*q.1) (a*q.2) h)
def curve (A H : Plane→ℝ) (t : ℝ) := site (dir t) (A (dir t)) (H (dir t))

theorem site_power {q : Plane} (hq : unit q) (a h : ℝ) : power 0 (site q a h) = a^2+h^2-4 := by
  have hs := sq_sqrt (show 0≤(2:ℝ) by norm_num)
  have hn : √(2:ℝ)≠0 := by positivity
  simp only [power,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  simp [site,world,vec,HelicalContact.center,screw]
  field_simp
  ring_nf at *
  simp [hs] at *
  change q.1^2+q.2^2=1 at hq
  linear_combination 2*a^2*hq

def cylRad (i : Fin 3) (u : ℝ) := lengthXY (projected (helix i u))
def cylZ (i : Fin 3) (u : ℝ) := height (helix i u)

theorem cylZ_analytic (i : Fin 3) : ContDiff ℝ ω (cylZ i) := by
  change ContDiff ℝ ω (fun u : ℝ => ((base i).1*sin u+(base i).2*cos u-((base i).2+u))/√2)
  fun_prop

theorem recover_helix (i : Fin 3) : ∀ᶠ u in 𝓝 (0:ℝ),
    site (direction i u) (cylRad i u) (cylZ i u)=helix i u := by
  filter_upwards [projected_pos i] with u pos
  let x := helix i u
  have a : lengthXY (projected x)≠0 := pos.ne'
  have b : √(1+(slopeAt x)^2)≠0 := (sqrt_pos.mpr (by positivity)).ne'
  have hh : lengthXY (projected x)*slopeAt x=height x := by unfold slopeAt; field_simp
  have eqn := reconstruct pos
  change site (normalized (projected x)) (lengthXY (projected x)) (height x)=x
  unfold point radialAt at eqn
  dsimp only at eqn
  rw [mul_div_cancel_right₀ _ b, hh] at eqn
  exact eqn

theorem inverse_angle (i : Fin 3) : ∃ v : ℝ → ℝ, v 0=0 ∧ ContDiffAt ℝ ω v 0 ∧
    ∀ᶠ u in 𝓝 (0:ℝ), v (angle i u)=u := by
  have hz := angle_zero i
  have hs := angle_smooth (n:=ω) i
  have pos : 0<√(2:ℝ)/2 := by positivity
  let e : ℝ ≃L[ℝ] ℝ := .unitsEquivAut ℝ (.mk0 _ pos.ne')
  have hd : HasFDerivAt (angle i) (e : ℝ→L[ℝ]ℝ) 0 := angle_derivative i
  let v := hs.localInverse hd (by simp)
  exact ⟨v,by simpa only [hz] using hs.localInverse_apply_image hd (by simp),
    hz ▸ hs.to_localInverse hd (by simp),
    (hs.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse⟩

theorem curve_analytic {A H : Plane→ℝ} (a : ContDiff ℝ ω A) (h : ContDiff ℝ ω H) :
    ContDiff ℝ ω (curve A H) := by
  have d : ContDiff ℝ ω dir := contDiff_cos.prodMk contDiff_sin
  have ar := a.comp d
  have z := h.comp d
  apply (contDiff_piLp 2).2
  intro j
  fin_cases j
  · exact (ar.mul contDiff_cos).sub contDiff_const
  · exact ((ar.mul contDiff_sin).add z).div_const _
  · exact ((ar.mul contDiff_sin).sub z).div_const _

theorem periodic (A H : Plane→ℝ) : Periodic (curve A H) (2*π) := by
  intro t
  simp only [curve,dir_periodic t]

theorem geometry {A H : Plane→ℝ} (a : ContDiff ℝ ω A) (h : ContDiff ℝ ω H)
    (pos : ∀ q, unit q → 0<A q) :
    (∀ t, deriv (curve A H) t≠0) ∧
    Topology.IsClosedEmbedding ((periodic A H).lift : Angle → Space) := by
  let r := A ∘ dir
  let z := H ∘ dir
  have sr : ContDiff ℝ ∞ r := (a.of_le (by simp)).comp dir_smooth
  have sz : ContDiff ℝ ∞ z := (h.of_le (by simp)).comp dir_smooth
  have pr : Periodic r (2*π) := (dir_periodic.comp A)
  have pz : Periodic z (2*π) := (dir_periodic.comp H)
  have pc := SmoothAngularGraph.periodic pr pz
  have pos' (t : ℝ) : 0<r t := pos _ (dir_unit t)
  have undo : unworld ∘ curve A H=SmoothAngularGraph.graph r z :=
    funext fun t => unworld_world _
  refine ⟨?_,?_⟩
  · intro t fail
    have d := ((curve_analytic a h).differentiable (by simp) t).hasDerivAt
    rw [fail] at d
    have e := (smooth_unworld.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t d
    rw [map_zero,undo] at e
    exact SmoothAngularGraph.regular sr sz pos' t e.deriv
  · let : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩
    let : CompactSpace Angle := inferInstanceAs (CompactSpace (AddCircle (2*π:ℝ)))
    have eqn : ((periodic A H).lift : Angle → Space) = fun t : Angle => world (pc.lift t) := by
      funext t
      induction t using Angle.induction_on with | _ t => rfl
    rw [eqn]
    have emb := SmoothAngularGraph.circle pr pz sr sz pos'
    exact (smooth_world.continuous.comp emb.continuous).isClosedEmbedding (world_injective.comp emb.injective)

end Crossings.AnalyticPolarPhysical
