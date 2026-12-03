-- How a nonplanar and nonspherical real-analytic curve meets planes and spheres.
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Topology

noncomputable section
namespace Crossings.AnalyticCurveGeneralPosition

open Set Filter MeasureTheory Metric
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem discrete_zeros {f : ℝ → E} (hf : ∀ t, AnalyticAt ℝ f t)
    (witness : ∃ t, f t ≠ 0) : IsDiscrete {t | f t = 0} := by
  have an : AnalyticOnNhd ℝ f univ := fun t _ => hf t
  rcases an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with ident | isolated
  · obtain ⟨t,ht⟩ := witness
    exact (ht (ident (mem_univ t))).elim
  · have cd : {t | f t=0}ᶜ ∈ codiscreteWithin univ := isolated
    simpa using isDiscrete_of_codiscreteWithin cd

theorem countable_zeros {f : ℝ → E} (hf : ∀ t, AnalyticAt ℝ f t)
    (witness : ∃ t, f t ≠ 0) : {t | f t = 0}.Countable :=
  IsLindelof.of_coe.countable_of_isDiscrete (discrete_zeros hf witness)

theorem finite_zeros {f : ℝ → E} (hf : ∀ t, AnalyticAt ℝ f t)
    (witness : ∃ t, f t ≠ 0) {K : Set ℝ} (compact : IsCompact K) :
    (K ∩ {t | f t=0}).Finite := by
  have closed : IsClosed {t | f t=0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt) continuous_const
  exact (compact.inter_right closed).finite ((discrete_zeros hf witness).mono inter_subset_right)

theorem affine_section [FiniteDimensional ℝ E] {γ : ℝ → E}
    (an : ∀ t, AnalyticAt ℝ γ t) (S : AffineSubspace ℝ E)
    (witness : ∃ t, γ t ∉ S) : {t | γ t ∈ S}.Countable := by
  classical
  by_cases ne : (S:Set E).Nonempty
  · obtain ⟨p,hp⟩ := ne
    obtain ⟨t₀,ht₀⟩ := witness
    have out : γ t₀-p ∉ S.direction := fun mem => ht₀ ((S.vsub_right_mem_direction_iff_mem hp _).mp mem)
    obtain ⟨f,nz,vanish⟩ := S.direction.exists_dual_map_eq_bot_of_notMem out inferInstance
    let l := LinearMap.toContinuousLinearMap f
    apply (countable_zeros (f:= fun t => l (γ t-p))
      (fun t => (l.analyticAt _).comp (f:=fun u => γ u-p) (x:=t) ((an t).sub analyticAt_const)) ⟨t₀,nz⟩).mono
    intro t ht
    have v : γ t-p ∈ S.direction := (S.vsub_right_mem_direction_iff_mem hp _).mpr ht
    have hmap : f (γ t-p) ∈ S.direction.map f := ⟨_,v,rfl⟩
    simpa [l,vanish] using hmap
  · exact (Set.countable_empty : (∅ : Set ℝ).Countable).mono (fun _ h => (ne ⟨_,h⟩).elim)

section Sphere
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_sq_analytic {γ : ℝ → F} {t : ℝ} (an : AnalyticAt ℝ γ t) :
    AnalyticAt ℝ (fun u => ‖γ u‖^2) t := by
  have inr := (innerSL ℝ (E:=F)).analyticAt_bilinear (γ t,γ t)
  have both : AnalyticAt ℝ (fun u => ⟪γ u,γ u⟫_ℝ) t := inr.comp (f:=fun u => (γ u,γ u)) (x:=t) (an.prod an)
  simpa only [real_inner_self_eq_norm_sq] using both

theorem sphere_section {γ : ℝ → F} (an : ∀ t, AnalyticAt ℝ γ t) (c : F) (r : ℝ)
    (witness : ∃ t, γ t ∉ sphere c r) : {t | γ t ∈ sphere c r}.Countable := by
  obtain ⟨t₀,neq⟩ := witness
  by_cases neg : r<0
  · exact (Set.countable_empty : (∅ : Set ℝ).Countable).mono (fun t h =>
      (not_le_of_gt neg ((dist_nonneg (x:=γ t) (y:=c)).trans_eq (mem_sphere.mp h))).elim)
  have hr := le_of_not_gt neg
  let f := fun u => ‖γ u-c‖^2-r^2
  have eq (u : ℝ) : f u=0 ↔ γ u∈sphere c r := by
    rw [mem_sphere,dist_eq_norm]
    dsimp [f]
    constructor
    · intro h
      nlinarith [norm_nonneg (γ u-c),sq_nonneg (‖γ u-c‖-r)]
    · intro h; rw [h]; ring
  apply (countable_zeros (f:=f)
    (fun t => (norm_sq_analytic ((an t).sub (analyticAt_const (v:=c)))).sub analyticAt_const)
    ⟨t₀,fun h => neq ((eq t₀).mp h)⟩).mono
  exact fun t ht => (eq t).mpr ht

end Sphere
end Crossings.AnalyticCurveGeneralPosition
