-- Real-analytic parameter charts for every spherical factor in the ellipse-product construction.
import Crossings.ProductSphericalFactor
import Crossings.SliceSphereGeometry

noncomputable section

namespace Crossings.ProductFactorAtlas

open Crossings.ProductSphericalFactor Crossings.RegularManifold Set Metric Topology
open scoped ContDiff

abbrev Base (a : ℕ) := Crossings.EllipsoidAtlas.surface (fun _:Fin (a+2) => (1:ℝ))

def toFactor (a b : ℕ) : Base a ≃ₜ image a b :=
  (Homeomorph.setCongr Crossings.SliceSphereGeometry.surface_eq).trans
    ((embedding_on_sphere a b).toHomeomorph.trans (Homeomorph.setCongr (by
      ext z; exact ⟨fun ⟨u,hu⟩ => ⟨u,u.property,hu⟩,fun ⟨u,hu,hz⟩ => ⟨⟨u,hu⟩,hz⟩⟩)))

theorem factor_value {a b : ℕ} (z : Base a) : (toFactor a b z : B a b) = embed b z.val := rfl

def baseChart {a : ℕ} (j : Fin (a+2) × Bool) :=
  Crossings.EllipsoidAtlas.chart (fun _ => (1:ℝ)) (fun _ => zero_lt_one) j.1 j.2

def chart {a : ℕ} (b : ℕ) (j : Fin (a+2) × Bool) :
    OpenPartialHomeomorph (Crossings.EllipsoidAtlas.Space (a+1)) (image a b) :=
  (baseChart j).trans (toFactor a b).toOpenPartialHomeomorph

theorem base_analytic {a : ℕ} (j : Fin (a+2)×Bool)
    {u : Crossings.EllipsoidAtlas.Space (a+1)} (hu : u∈(baseChart j).source) :
    ContDiffAt ℝ ω (fun w => ((baseChart j w : Base a) : A a)) u := by
  let e := fun _ : Fin (a+2) => (1:ℝ)
  have h : 0 < Crossings.EllipsoidAtlas.remaining e j.1 u := hu
  have rem : ContDiff ℝ ω (Crossings.EllipsoidAtlas.remaining e j.1) := by
    unfold Crossings.EllipsoidAtlas.remaining
    fun_prop
  have g : ContDiffAt ℝ ω (Crossings.EllipsoidAtlas.graph e j.1 j.2) u := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    refine j.1.succAboveCases ?_ (fun l => ?_) i
    · simp_rw [Crossings.EllipsoidAtlas.graph_at]
      exact contDiffAt_const.mul (rem.contDiffAt.sqrt h.ne')
    · simp_rw [Crossings.EllipsoidAtlas.graph_other]
      exact (EuclideanSpace.proj (𝕜:=ℝ) l).contDiff.contDiffAt
  exact g.congr_of_eventuallyEq (Crossings.EllipsoidAtlas.chart_eventuallyEq_graph
    (fun _ : Fin (a+2) => zero_lt_one) j.1 j.2 hu)

theorem chart_analytic {a b : ℕ} (j : Fin (a+2)×Bool)
    {u : Crossings.EllipsoidAtlas.Space (a+1)} (hu : u∈(chart b j).source) :
    ContDiffAt ℝ ω (fun w => (chart b j w : B a b)) u := by
  let f := fun w => ((baseChart j w : Base a) : A a)
  have unit (w) : ‖f w‖=1 := mem_sphere_zero_iff_norm.mp
    (Crossings.SliceSphereGeometry.surface_eq ▸ (baseChart j w).property)
  have nonzero : f u ≠ 0 := fun h => by simpa [h] using unit u
  exact (analytic_embed nonzero).comp u (base_analytic j hu.1)

def atlas (a b : ℕ) :
    EmbeddedAtlas (Crossings.EllipsoidAtlas.Space (a+1)) (image a b) (Fin (a+2)×Bool) where
  chart := chart b
  cover p := by
    obtain ⟨j,hj⟩ := (Crossings.EllipsoidAtlas.atlas (fun _ : Fin (a+2) => (1:ℝ))
      (fun _ => zero_lt_one)).cover ((toFactor a b).symm p)
    exact ⟨j,Set.mem_univ _,hj⟩
  smooth j u hu := (chart_analytic j hu).of_le (by simp)
    |>.contDiffWithinAt
  immersion j u hu := by
    let f := fun w => ((baseChart j w : Base a) : A a)
    let g := fun w => (chart b j w : B a b)
    let R := fun z : B a b => normalize (project z)
    have unit (w) : ‖f w‖=1 := mem_sphere_zero_iff_norm.mp
      (Crossings.SliceSphereGeometry.surface_eq ▸ (baseChart j w).property)
    have recoverAll : R ∘ g = f := funext (fun w => recover (unit w))
    have nz : project (g u) ≠ 0 := by
      change project (embed b (f u)) ≠ 0
      rw [project_embed]
      have hne : f u≠0 := fun h => by simpa [h] using unit u
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (fun hw => hne (by
        ext i; exact congrArg (fun v : B a b => v (.inl i)) hw)))) hne
    have chain := fderiv_comp u ((analytic_recovery nz).differentiableAt (by simp))
      ((chart_analytic j hu).differentiableAt (by simp))
    change fderiv ℝ (R ∘ g) u = _ at chain
    rw [recoverAll] at chain
    have hi := (Crossings.EllipsoidAtlas.atlas (fun _ : Fin (a+2) => (1:ℝ))
      (fun _ => zero_lt_one)).immersion j u hu.1
    change Function.Injective (fderiv ℝ f u) at hi
    intro v w e
    apply hi
    rw [chain]
    exact congrArg (fderiv ℝ R (g u)) e

end Crossings.ProductFactorAtlas
