-- Construct the exact-family inputs directly from three injective parametrized arcs on a compact one-manifold.
import Crossings.ExactFamilyArcOpenness
import Crossings.ExactFamilyTheorem

noncomputable section
namespace Crossings.ExactFamilyManifold
open Set CircleGeometry ExactFamilyCharts
open scoped ContDiff
def from_embedded_arcs (g : Charts) [ChartedSpace ℝ g.Γ]
    (front_injective : InjOn g.front g.J) (rear_injective : ∀ p, InjOn (g.rear p) g.J)
    (Tpos : 0<g.T₀)
    (ηpos : 0<g.η)
    (compact : IsCompact g.Γ)
    (U : Set ℝ)
    (op : IsOpen U)
    (convex : Convex ℝ U)
    (chart_ext : g.J⊆U)
    (front_smooth : ∀ u∈U, ContDiffAt ℝ ∞ g.front u)
    (rear_smooth : ∀ p u, u∈g.J → ContDiffAt ℝ ∞ (g.rear p) u)
    (center_smooth : ∀ t∈g.T, ContDiffAt ℝ ∞ g.c t)
    (radius_smooth : ∀ t∈g.T, ContDiffAt ℝ ∞ g.radius t)
    (velocity : ∀ t∈g.T, deriv g.front t≠0)
    (distinct : ∀ t∈g.T, g.rear true t≠g.front t ∧ g.rear false t≠g.front t ∧ g.rear true t≠g.rear false t)
    (front_sites : MapsTo g.front g.J g.Γ)
    (rear_sites : ∀ p, MapsTo (g.rear p) g.J g.Γ)
    (coeffF : ContinuousOn g.aB (g.J ×ˢ g.T))
    (coeffR : ∀ p, ContinuousOn (g.aR p) (g.J ×ˢ g.T))
    (positiveF : ∀ q∈g.J ×ˢ g.T, 0<g.aB q)
    (positiveR : ∀ p q, q∈g.J ×ˢ g.T → 0<g.aR p q)
    (factorF : ∀ t∈g.T, ∀ u∈g.J, g.P t (g.front u)=g.aB (u,t)*(u-t)^4)
    (factorR : ∀ p t, t∈g.T → ∀ u∈g.J, g.P t (g.rear p u)=g.aR p (u,t)*(u-t)^2)
    (strict : ∀ t∈g.T, ∀ x∈g.Γ, x≠g.front t → x≠g.rear true t → x≠g.rear false t → 0<g.P t x) : Hyp g where
  Tpos := Tpos
  ηpos := ηpos
  compact := compact
  U := U
  op := op
  convex := convex
  chart_ext := chart_ext
  front_smooth := front_smooth
  rear_smooth := rear_smooth
  center_smooth := center_smooth
  radius_smooth := radius_smooth
  velocity := velocity
  distinct := distinct
  front_sites := front_sites
  rear_sites := rear_sites
  chart_open := ExactFamilyArcOpenness.chart_open g
    (fun t ht => (front_smooth t (chart_ext ht)).continuousAt.continuousWithinAt)
    (fun p t ht => (rear_smooth p t ht).continuousAt.continuousWithinAt)
    front_injective rear_injective front_sites rear_sites
  coeffF := coeffF
  coeffR := coeffR
  positiveF := positiveF
  positiveR := positiveR
  factorF := factorF
  factorR := factorR
  strict := strict

end Crossings.ExactFamilyManifold
