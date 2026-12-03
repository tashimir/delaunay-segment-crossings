-- Used in tetrahedra at fourth-order contacts on smooth curves and analytic links.
import Crossings.SignedPatchMass
import Crossings.TangentIncidence
import Crossings.CompactWalk

namespace Crossings.SignedAtlas

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.ChartMass Crossings.TangentIncidence
open scoped Topology

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem uniform_on_support {V : Set E} (hV : IsCompact V) [Nonempty V]
    (T : E → Submodule ℝ E) (atlas : RegularTangentAtlas D V T)
    {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m) :
    ∃ a > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ x : V, ∀ e ∈ T x, ‖e‖ = 1 →
      ∀ t ∈ Ioc (0:ℝ) t₀, ∃ W : Set V, IsOpen W ∧
        (∀ y ∈ W, ‖(y:E) - ((x:E)+t • e)‖ ≤ ε*t) ∧
        ∀ (μ : Measure V) (M : ℝ), BoundedDensity (Module.finrank ℝ D) μ m M →
          a*t^(Module.finrank ℝ D) ≤ μ.real W := by
  classical
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  obtain ⟨charts,cover⟩ := atlas.chart_cover
  obtain ⟨hpos,hfin⟩ := total_mass_pos_finite charts (fun x => ⟨x,cover x⟩)
  have hdim := (isClosed_tangent_incidence hV.isClosed T atlas).2
  let goalAt := fun (x : V) (a : ℝ) => ∀ e ∈ T x, ‖e‖ = 1 →
      ∀ t ∈ Ioc (0:ℝ) a, ∃ W : Set V, IsOpen W ∧
      (∀ y ∈ W, ‖(y:E) - ((x:E)+t • e)‖ ≤ ε*t) ∧
      ∀ (μ : Measure V) (M : ℝ), BoundedDensity (Module.finrank ℝ D) μ m M →
        a*t^(Module.finrank ℝ D) ≤ μ.real W
  have loc (x : V) : ∃ U ∈ 𝓝 x, ∃ a > (0:ℝ), ∀ y ∈ U, goalAt y a := by
    obtain ⟨f,hx,hC,hinj,htan⟩ := atlas x
    obtain ⟨c,hxc,hcf,hsub⟩ := regular_parametrization_chart f x hx
      (hC.contDiffAt (f.open_source.mem_nhds (f.map_target hx))) hinj
    let g := fun z => (c.parametrization z : E)
    have heq : g = (fun z => (f z : E)) := by funext z; exact congrArg Subtype.val (congrFun hcf z)
    have hC' : ContDiffOn ℝ 1 g c.parametrization.source := heq ▸ hC.mono hsub
    have hct (z : D) (hz : z ∈ c.parametrization.source) :
        T (g z) = (fderiv ℝ g z).range := by
      rw [heq]
      simpa [f.left_inv (hsub hz)] using htan (f z) (f.map_source (hsub hz))
    obtain ⟨r,hr,hin⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (c.parametrization.open_source.mem_nhds (c.parametrization.map_target hxc))
    let z₀ := c.parametrization.symm x
    let K := closedBall z₀ r
    have hinj' (z : D) (hz : z ∈ K) : Function.Injective (fderiv ℝ g z) := by
      let A := (fderiv ℝ g z).toLinearMap
      have h := A.finrank_range_add_finrank_ker
      change Module.finrank ℝ (LinearMap.range A) + Module.finrank ℝ (LinearMap.ker A) = _ at h
      have hdim' : Module.finrank ℝ (LinearMap.range A) = Module.finrank ℝ D := by
        rw [← hct z (hin hz)]
        exact hdim _ (c.parametrization z).property
      have hk : Module.finrank ℝ (LinearMap.ker A) = 0 := by omega
      exact (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk))
    obtain ⟨b,hb,t₀,ht₀,hp⟩ := SignedPatchMass.uniform_signed_patch c
      (isCompact_closedBall z₀ r) hin hC' hinj' (ENNReal.toReal_pos hpos.ne' hfin.ne) hε hm
    let U := c.parametrization '' ball z₀ r
    have hu : IsOpen U := c.parametrization.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hin)
    have hxU : x ∈ U := ⟨z₀,mem_ball_self hr,c.parametrization.right_inv hxc⟩
    refine ⟨U,hu.mem_nhds hxU,min b t₀,lt_min hb ht₀,?_⟩
    rintro _ ⟨z,hz,rfl⟩ e he hnorm t ht
    have hzK := ball_subset_closedBall hz
    have he' : e ∈ (fderiv ℝ g z).range := by rwa [← hct z (hin hzK)]
    obtain ⟨W,ho,hw,hmass⟩ := hp z hzK e he' hnorm t ⟨ht.1,ht.2.trans (min_le_right ..)⟩
    exact ⟨W,ho,hw,fun μ M hμ => (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (pow_nonneg ht.1.le _)).trans (hmass μ M hμ)⟩
  obtain ⟨a,ha,_,_,_,H⟩ := CompactWalk.uniform_parameters (Q:=(univ:Set V)) isCompact_univ
    (fun x a _ _ => goalAt x a) (by
      intro x a b _ _ _ _ _ hba _ _ h e he he1 t ht
      obtain ⟨W,hW,hfit,hmass⟩ := h e he he1 t ⟨ht.1,ht.2.trans hba⟩
      exact ⟨W,hW,hfit,fun μ M hμ => (mul_le_mul_of_nonneg_right hba
        (pow_nonneg ht.1.le _)).trans (hmass μ M hμ)⟩) (by
      intro x _
      obtain ⟨U,hU,a,ha,h⟩ := loc x
      exact ⟨U,hU,a,ha,1,one_pos,0,h⟩)
  exact ⟨a,ha,a,ha,fun x => H x (mem_univ x)⟩

end Crossings.SignedAtlas
