-- Hyperplanes on the paraboloid correspond to affine hyperplanes or spheres below it.
import Crossings.AnalyticCurveGeneralPosition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

noncomputable section
namespace Crossings.AnalyticCurveLift
open Set Filter MeasureTheory Metric
open scoped InnerProductSpace Topology
abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def lift (x : Coord d) : Coord (d+1) := WithLp.toLp 2 (Fin.cons (‖x‖^2) (fun i => x i))
def tail (v : Coord (d+1)) : Coord d := WithLp.toLp 2 (fun i => v i.succ)
def center (v : Coord (d+1)) : Coord d := (-(1/(2*v 0))) • tail v

theorem eval (v : Coord (d+1)) (x : Coord d) :
    ⟪v,lift x⟫_ℝ=v 0*‖x‖^2+⟪tail v,x⟫_ℝ := by
  simp [lift,tail,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]

theorem power (v : Coord (d+1)) (nz : v 0≠0) (x : Coord d) :
    v 0*dist x (center v)^2 = ⟪v,lift x⟫_ℝ + v 0*‖center v‖^2 := by
  rw [eval,dist_eq_norm,norm_sub_sq_real]
  rw [show ⟪x,center v⟫_ℝ=(-(1/(2*v 0)))*⟪tail v,x⟫_ℝ by
    rw [center,real_inner_smul_right,real_inner_comm x (tail v)]]
  field_simp
  ring

theorem nondegenerate {γ : ℝ → Coord d}
    (plane : ∀ v : Coord d, v≠0 → ∀ c : ℝ, ∃ t, ⟪v,γ t⟫_ℝ≠c)
    (sphere : ∀ c : Coord d, ∀ r : ℝ, ∃ t, γ t∉Metric.sphere c r) :
    ∀ v : Coord (d+1), v≠0 → ∀ c : ℝ, ∃ t, ⟪v,lift (γ t)⟫_ℝ≠c := by
  intro v nv k
  by_contra! ident
  by_cases z : v 0=0
  · have nt : tail v≠0 := by
      intro e
      apply nv
      ext i
      refine Fin.cases z (fun j => ?_) i
      exact congrArg (fun y:Coord d => y j) e
    obtain ⟨t,avoid⟩ := plane _ nt k
    exact avoid (by simpa [eval,z] using ident t)
  · let q := center v
    let r := dist (γ 0) q
    obtain ⟨t,avoid⟩ := sphere q r
    apply avoid
    rw [Metric.mem_sphere]
    have e : v 0*(dist (γ t) q)^2=v 0*r^2 := by
      change v 0*(dist (γ t) (center v))^2=v 0*(dist (γ 0) (center v))^2
      rw [power v z,power v z,ident,ident]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (mul_left_cancel₀ z e)

theorem analytic_lift {γ : ℝ → Coord d} {t : ℝ} (an : AnalyticAt ℝ γ t) :
    AnalyticAt ℝ (fun u => lift (γ u)) t := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin (d+1) => ℝ)).symm
  have au : AnalyticAt ℝ (fun u => (WithLp.ofLp (lift (γ u)))) t := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact AnalyticCurveGeneralPosition.norm_sq_analytic an
    · exact ((EuclideanSpace.proj (𝕜:=ℝ) j).analyticAt _).comp an
  exact (T.toContinuousLinearMap.analyticAt _).comp (f:=fun u => WithLp.ofLp (lift (γ u))) au

theorem not_cospherical {x : Fin ((d+1)+1) → Coord d}
    (ind : AffineIndependent ℝ (fun i => lift (x i))) :
    ¬ ∃ c : Coord d, ∃ r : ℝ, ∀ i, x i∈Metric.sphere c r := by
  rintro ⟨c,r,all⟩
  let v : Coord (d+1) := WithLp.toLp 2 (Fin.cons 1 (fun j => -2*c j))
  have first : v 0=1 := rfl
  have half : tail v=(-2:ℝ) • c := by ext j; rfl
  have center_eq : center v=c := by rw [center,first,half,smul_smul]; norm_num
  have hv : v 0≠0 := by rw [first]; norm_num
  obtain span := ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Coord])
  let l : Coord (d+1) →ᵃ[ℝ] ℝ := (innerSL ℝ v).toLinearMap.toAffineMap
  let k := r^2-‖c‖^2
  have same : l=AffineMap.const ℝ (Coord (d+1)) k := by
    apply AffineMap.ext_on span
    rintro y ⟨i,rfl⟩
    change ⟪v,lift (x i)⟫_ℝ = r^2-‖c‖^2
    have h := power v hv (x i)
    rw [first,center_eq,Metric.mem_sphere.mp (all i)] at h
    linarith
  have atz := congrArg (fun a : Coord (d+1) →ᵃ[ℝ] ℝ => a 0) same
  have atv := congrArg (fun a : Coord (d+1) →ᵃ[ℝ] ℝ => a v) same
  change ⟪v,0⟫_ℝ=k at atz
  change ⟪v,v⟫_ℝ=k at atv
  rw [inner_zero_right] at atz
  have z : v=0 := inner_self_eq_zero.mp (atv.trans atz.symm)
  exact hv (congrArg (fun w:Coord (d+1) => w 0) z)

end Crossings.AnalyticCurveLift
