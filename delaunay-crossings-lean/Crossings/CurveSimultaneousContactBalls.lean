-- Interior endpoint balls for an exact family of sphere contacts.
import Crossings.CurveSimultaneousPiercing

noncomputable section
namespace Crossings.CurveSimultaneousContactBalls

open Set Metric Filter Topology Crossings.CircleGeometry Crossings.CurveSimultaneousPiercing

def PhaseBalls (Γ : Set Space) (P N F : ℝ → Space) : Prop :=
  ∃ u v : Space, ∃ ρ > (0:ℝ), ∃ η > (0:ℝ), closure (ball u ρ) ⊆ interior (convexHull ℝ Γ) ∧
    closure (ball v ρ) ⊆ interior (convexHull ℝ Γ) ∧ Disjoint (closure (ball u ρ)) (closure (ball v ρ)) ∧
    ∀ l ∈ ball (0:ℝ) η, ∀ r ∈ ball (0:ℝ) η, ∀ f ∈ ball (0:ℝ) η, ∀ g ∈ ball (0:ℝ) η,
      let tet : Fin 4 → Space := ![P l,N r,F f,F g]
      AffineIndependent ℝ tet → ∀ x ∈ ball u ρ, ∀ y ∈ ball v ρ,
        (openSegment ℝ x y ∩ interior (convexHull ℝ (range tet))).Nonempty

theorem balls_of_circle {Γ : Set Space} (P N F : ℝ → Space)
    (cP : ContinuousAt P 0) (cN : ContinuousAt N 0) (cF : ContinuousAt F 0)
    (hp : P 0≠F 0) (hn : N 0≠F 0) (hpn : P 0≠N 0) {q : Space}
    (hpS : ‖(P 0-F 0)-q‖=‖q‖) (hnS : ‖(N 0-F 0)-q‖=‖q‖)
    (relative : intrinsicInterior ℝ (convexHull ℝ ({F 0,P 0,N 0} : Set Space))
      ⊆ interior (convexHull ℝ Γ)) : PhaseBalls Γ P N F := by
  let A := P 0
  let B := N 0
  let C := F 0
  let d := q-(A-C)
  have hnrm : ‖d‖ = ‖q‖ := (norm_sub_rev ..).trans hpS
  have hd₁ : ‖(B-A)-d‖=‖d‖ := by
    rw [hnrm, show B-A-d=(B-C)-q by dsimp [d]; abel]
    exact hnS
  have hd₂ : ‖(C-A)-d‖=‖d‖ := by
    rw [hnrm, show C-A-d= -q by dsimp [d]; abel,norm_neg]
  have li := chord_independence (sub_ne_zero.mpr hpn.symm) (sub_ne_zero.mpr hp.symm)
    (sub_left_injective.ne hn) hd₁ hd₂
  let S : Set Space := {A,B,C}
  have ne : (convexHull ℝ S).Nonempty := ⟨A,subset_convexHull ℝ _ (by simp [S])⟩
  obtain ⟨m,hm⟩ := ne.intrinsicInterior (convex_convexHull ℝ _)
  have hS : S={F 0,P 0,N 0} := by ext; simp [S,A,B,C]; tauto
  have interiorPt := relative (hS ▸ hm)
  obtain ⟨a,b,ha,hb,hs,he⟩ := triangle_positive_weights (p:=A) (x:=B) (y:=C) hm
  obtain ⟨u,v,ρ,hρ,hU,hV,dis,each⟩ := endpoint_balls A B C li ha hb hs (he ▸ interiorPt)
  have ep : ∀ᶠ t in 𝓝 (0:ℝ), P t ∈ ball A ρ := cP.tendsto (ball_mem_nhds _ hρ)
  have en : ∀ᶠ t in 𝓝 (0:ℝ), N t ∈ ball B ρ := cN.tendsto (ball_mem_nhds _ hρ)
  have ef : ∀ᶠ t in 𝓝 (0:ℝ), F t ∈ ball C ρ := cF.tendsto (ball_mem_nhds _ hρ)
  obtain ⟨η,hη,bound⟩ := Metric.mem_nhds_iff.mp (ep.and (en.and ef))
  have sub (p : Space) : closure (ball p (ρ/2)) ⊆ ball p ρ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have sm (p : Space) : ball p (ρ/2) ⊆ ball p ρ := subset_closure.trans (sub p)
  exact ⟨u,v,ρ/2,by positivity,η,hη,(sub u).trans hU,(sub v).trans hV,dis.mono (sub u) (sub v),
    fun l hl r hr f hf g hg ind a ha b hb =>
    each _ (bound hl).1 _ (bound hr).2.1 _ (bound hf).2.2 _ (bound hg).2.2 ind a (sm _ ha) b (sm _ hb)⟩

theorem exact_family {U : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U) {T : ℝ} (hT : 0<T)
    (hi : Icc 0 T ⊆ U) {c b r z : ℝ → Space} {ρ : ℝ → ℝ} {Γ : Set Space}
    (hcs : DifferentiableOn ℝ c (Icc 0 T)) (hρ : DifferentiableOn ℝ ρ (Icc 0 T))
    (hb : ExactArc U (Icc 0 T) c (sphereOffset c ρ) b 4)
    (hr : ExactArc U (Icc 0 T) c (sphereOffset c ρ) r 2)
    (hz : ExactArc U (Icc 0 T) c (sphereOffset c ρ) z 2)
    (hΓ : ∀ u ∈ U, b u ∈ Γ) (hrΓ : ∀ t ∈ Icc 0 T, r t ∈ Γ) (hzΓ : ∀ t ∈ Icc 0 T, z t ∈ Γ)
    (hd : ∀ t ∈ Icc 0 T, r t ≠ b t ∧ z t ≠ b t ∧ r t ≠ z t ∧ iteratedDeriv 1 b t ≠ 0) :
    PhaseBalls Γ r z b := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have nb := ho.mem_nhds (hi h₀)
  obtain ⟨_,_,_,_,_,each⟩ := lemma_D1 ho hc hT hi hcs hρ hb hr hz hΓ hrΓ hzΓ hd
  obtain ⟨_,⟨q,_,_,_,_,hplus,hminus⟩,inside⟩ := each 0 h₀
  exact balls_of_circle r z b ((hr.smooth.continuousOn 0 (hi h₀)).continuousAt nb)
    ((hz.smooth.continuousOn 0 (hi h₀)).continuousAt nb)
    ((hb.smooth.continuousOn 0 (hi h₀)).continuousAt nb)
    (hd 0 h₀).1 (hd 0 h₀).2.1 (hd 0 h₀).2.2.1 hplus.2 hminus.2 inside

end Crossings.CurveSimultaneousContactBalls
