-- Gluing local radial and height data into one smoothly embedded physical circle.
import Crossings.SmoothHelixAssemblyCoordinates

noncomputable section
namespace Crossings.SmoothHelixAssembly
open Topology Real Set Function Filter CircleGeometry AnalyticLinkStereography
open scoped Topology ContDiff Manifold

theorem glue_fields {p : Fin 3 → Plane} {U : Fin 3 → Set Plane} {R m : Fin 3 → Plane → ℝ}
    (op : ∀ i, IsOpen (U i)) (inside : ∀ i, p i∈U i)
    (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (rsm : ∀ i, ContDiffOn ℝ ∞ (R i) (U i)) (msm : ∀ i, ContDiffOn ℝ ∞ (m i) (U i))
    (eqn : ∀ i, R i (p i)=2) (free : ∀ i x, x∈U i → x≠p i → 2<R i x) :
    ∃ S h : Plane → ℝ, ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ h ∧
      (∀ i, S =ᶠ[𝓝 (p i)] R i ∧ h =ᶠ[𝓝 (p i)] m i) ∧
      (∀ x, 2≤S x) ∧ (∀ x, S x=2 ↔ x∈range p) := by
  classical
  obtain ⟨χ,S,hχ,_,hS,ag,_,lo,iff,_⟩ := SmoothPolarGluing.glue 𝓘(ℝ,Plane)
    p U R op inside apart (fun i => (rsm i).contMDiffOn) eqn free
  let Z (i : Fin 3) (x : Plane) := χ i x * m i x
  have hZ (i : Fin 3) : ContDiff ℝ ∞ (Z i) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈U i
    · exact ((hχ i).1.contDiff.contDiffAt).mul (((msm i x hx).contDiffAt ((op i).mem_nhds hx)))
    · have hz : x∉tsupport (χ i) := fun hm => hx ((hχ i).2.2.2 hm)
      apply contDiffAt_const.congr_of_eventuallyEq (f:=fun _ : Plane => (0:ℝ))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp [Z,hy]
  refine ⟨S,fun x => ∑ i,Z i x,hS.contDiff,ContDiff.sum (fun i _ => hZ i),?_,lo,iff⟩
  intro i
  refine ⟨ag i,?_⟩
  filter_upwards [(op i).mem_nhds (inside i),(hχ i).2.2.1] with x hx h1
  rw [Finset.sum_eq_single i]
  · simp [Z,show χ i x=1 from h1]
  · intro j _ hj
    have off : x∉tsupport (χ j) := fun h => (disjoint_left.mp (apart hj)) ((hχ j).2.2.2 h) hx
    simp [Z,(notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds]
  · simp

def curve (R m : Plane → ℝ) (t : ℝ) : Space := bodyPoint (dir t) (R (dir t)) (m (dir t))

theorem curve_periodic (R m : Plane → ℝ) : Periodic (curve R m) (2*π) := by
  intro t
  simp [curve,dir_periodic t]

theorem curve_geometry {R m : Plane → ℝ} (rs : ContDiff ℝ ∞ R) (ms : ContDiff ℝ ∞ m)
    (rp : ∀ q, 0<R q) :
    ContDiff ℝ ∞ (curve R m) ∧ (∀ t, deriv (curve R m) t≠0) ∧
    IsClosedEmbedding ((curve_periodic R m).lift : Real.Angle → Space) := by
  let r (t : ℝ) := R (dir t)/√(1+(m (dir t))^2)
  let z (t : ℝ) := r t * m (dir t)
  have mp : ContDiff ℝ ∞ (fun t => m (dir t)) := ms.comp dir_smooth
  have ds : ContDiff ℝ ∞ (fun t => 1+(m (dir t))^2) := contDiff_const.add (mp.pow 2)
  have dp (t : ℝ) : 0<1+(m (dir t))^2 := by positivity
  have sr : ContDiff ℝ ∞ r :=
    (rs.comp dir_smooth).div (ds.sqrt (fun t => (dp t).ne')) (fun t => (sqrt_pos.mpr (dp t)).ne')
  have sz : ContDiff ℝ ∞ z := sr.mul mp
  have pos (t : ℝ) : 0<r t := div_pos (rp _) (sqrt_pos.mpr (dp t))
  have pr : Periodic r (2*π) := by intro t; simp [r,dir_periodic t]
  have pz : Periodic z (2*π) := by intro t; simp [z,pr t,dir_periodic t]
  let c := SmoothAngularGraph.graph r z
  have hc : ContDiff ℝ ∞ c := SmoothAngularGraph.smooth sr sz
  have pc := SmoothAngularGraph.periodic pr pz
  have emb := SmoothAngularGraph.circle pr pz sr sz pos
  have ft : curve R m=world ∘ c := rfl
  have ft' : unworld ∘ curve R m=c := by funext t; exact unworld_world _
  refine ⟨smooth_world.comp hc,?_,?_⟩
  · intro t ht
    have d := ((smooth_world.comp hc).differentiable (by simp)).differentiableAt (x:=t) |>.hasDerivAt
    change HasDerivAt (curve R m) (deriv (curve R m) t) t at d
    rw [ht] at d
    have q := (smooth_unworld.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t d
    rw [map_zero,ft'] at q
    exact SmoothAngularGraph.regular sr sz pos t q.deriv
  · let : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩
    let : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*π : ℝ)))
    have eqn : ((curve_periodic R m).lift : Real.Angle → Space)=
        fun t : Real.Angle => world (pc.lift t) := by
      funext t
      induction t using Real.Angle.induction_on with | _ t => rfl
    rw [eqn]
    exact (smooth_world.continuous.comp emb.continuous).isClosedEmbedding
      (world_injective.comp emb.injective)

end Crossings.SmoothHelixAssembly
