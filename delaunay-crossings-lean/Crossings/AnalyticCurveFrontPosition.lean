-- The four derivatives at the front helix rule out planar and spherical analytic curves.
import Crossings.AnalyticCurveGeneralPositionTheorem
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Crossings.CurveSimultaneousRates
import Crossings.HelicalContact

noncomputable section
namespace Crossings.AnalyticCurveFrontPosition
open Set Filter MeasureTheory MeasureTheory.Measure Metric AnalyticCurveLift
open scoped InnerProductSpace Topology
def jet : ℕ → Fin 3 → ℝ
  | 0 => ![1,0,0]
  | 1 => ![0,1,1]
  | 2 => ![-1,0,0]
  | 3 => ![0,-1,0]
  | _ => ![1,0,0]

def FrontJet (γ : ℝ → Coord 3) (t : ℝ) : Prop :=
  ∀ (m : ℕ), m≤4 → ∀ i : Fin 3, iteratedDeriv m (fun u => γ u i) t=jet m i

theorem reference_jet : FrontJet (fun u => HelicalContact.screw u 1 0 0) 0 := by
  have c : (fun u => (HelicalContact.screw u 1 0 0) 0) = Real.cos := by
    funext u; simp [HelicalContact.screw]
  have s : (fun u => (HelicalContact.screw u 1 0 0) 1) = Real.sin := by
    funext u; simp [HelicalContact.screw]
  have z : (fun u => (HelicalContact.screw u 1 0 0) 2) = id := by
    funext u; simp [HelicalContact.screw]
  intro m hm i
  fin_cases i
  · change iteratedDeriv m (fun u => (HelicalContact.screw u 1 0 0) 0) 0 = jet m 0
    rw [c]
    interval_cases m <;> norm_num [jet,Real.iteratedDeriv_add_one_cos,Real.iteratedDeriv_add_one_sin]
  · change iteratedDeriv m (fun u => (HelicalContact.screw u 1 0 0) 1) 0 = jet m 1
    rw [s]
    interval_cases m <;> norm_num [jet,Real.iteratedDeriv_add_one_cos,Real.iteratedDeriv_add_one_sin]
  · change iteratedDeriv m (fun u => (HelicalContact.screw u 1 0 0) 2) 0 = jet m 2
    rw [z]
    interval_cases m <;> norm_num [jet,iteratedDeriv_id]

theorem of_matched_jets {γ : ℝ → Coord 3} {t : ℝ}
    (matchJet : ∀ m≤4, ∀ i : Fin 3, iteratedDeriv m (fun u => γ u i) t =
      iteratedDeriv m (fun u => (HelicalContact.screw u 1 0 0) i) 0) : FrontJet γ t :=
  fun m hm i => (matchJet m hm i).trans (reference_jet m hm i)

theorem nonconstant_lift {γ : ℝ → Coord 3} (an : ∀ u, AnalyticAt ℝ γ u) {t : ℝ}
    (jets : FrontJet γ t) (A : ℝ) (v : Coord 3) (K : ℝ)
    (id : ∀ u, A*‖γ u‖^2+⟪v,γ u⟫_ℝ=K) : A=0 ∧ v=0 := by
  let f (i : Fin 3) (u : ℝ) := γ u i
  have smooth (i : Fin 3) (m : ℕ) : ContDiffAt ℝ m (f i) t :=
    (show AnalyticAt ℝ (f i) t from ((EuclideanSpace.proj (𝕜:=ℝ) i).analyticAt _).comp (an t)).contDiffAt
  have h0 := smooth 0
  have h1 := smooth 1
  have h2 := smooth 2
  have expr : (fun u => A*((f 0 u*f 0 u+f 1 u*f 1 u)+f 2 u*f 2 u)+
      ((v 0*f 0 u+v 1*f 1 u)+v 2*f 2 u)) = fun _ => K := by
    funext u
    have h := id u
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply] at h
    simpa [Fin.sum_univ_succ,f,mul_comm,add_assoc,pow_two] using h
  let sq (m : ℕ) (i : Fin 3) := ∑ j ∈ Finset.range (m+1),
    (Nat.choose m j : ℝ)*jet j i*jet (m-j) i
  have get (m : ℕ) (lo : m≠0) (hi : m≤4) :
      A*((sq m 0+sq m 1)+sq m 2)+((v 0*jet m 0+v 1*jet m 1)+v 2*jet m 2)=0 := by
    have h := congrArg (fun g : ℝ → ℝ => iteratedDeriv m g t) expr
    dsimp only at h
    simp (disch := fun_prop (disch := assumption)) only [iteratedDeriv_fun_add,iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_mul,iteratedDeriv_const,ite_eq_right lo] at h
    have sum (i : Fin 3) : (∑ j ∈ Finset.range (m+1), (Nat.choose m j : ℝ)*
        iteratedDeriv j (f i) t*iteratedDeriv (m-j) (f i) t)=sq m i := by
      apply Finset.sum_congr rfl
      intro j hj
      have jle : j≤m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [jets j (jle.trans hi) i,jets (m-j) ((Nat.sub_le ..).trans hi) i]
    have jval (i : Fin 3) : iteratedDeriv m (f i) t=jet m i := jets m hi i
    simpa only [sum,jval] using h
  have one := get 1 (by decide) (by decide)
  have two := get 2 (by decide) (by decide)
  have three := get 3 (by decide) (by decide)
  have four := get 4 (by decide) (by decide)
  norm_num [sq,jet,Finset.sum_range_succ,Nat.choose] at one two three four
  constructor
  · linarith
  · ext i
    fin_cases i <;> simp <;> linarith

theorem plane_sphere {γ : ℝ → Coord 3} (an : ∀ u, AnalyticAt ℝ γ u) {t : ℝ} (jets : FrontJet γ t) :
    (∀ v : Coord 3, v≠0 → ∀ c : ℝ, ∃ u, ⟪v,γ u⟫_ℝ≠c) ∧
    (∀ c : Coord 3, ∀ r : ℝ, ∃ u, γ u∉Metric.sphere c r) := by
  constructor
  · intro v nz c
    by_contra! all
    exact nz (nonconstant_lift an jets 0 v c (by simpa using all)).2
  · intro c r
    by_contra! all
    apply one_ne_zero (nonconstant_lift an jets 1 ((-2:ℝ) • c) (r^2-‖c‖^2) ?_).1
    intro u
    have e := congrArg (fun y:ℝ => y^2) (Metric.mem_sphere.mp (all u))
    change dist (γ u) c^2=r^2 at e
    rw [dist_eq_norm,norm_sub_sq_real,← real_inner_comm (γ u) c] at e
    rw [real_inner_smul_left]
    linarith

theorem all_prefixes {γ : ℝ → Coord 3} (an : ∀ u, AnalyticAt ℝ γ u) {t : ℝ}
    (jets : FrontJet γ t) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ x ∂Measure.infinitePi (fun _:ℕ => ν.map γ), ∀ n : ℕ,
      (∀ e : Fin 4 ↪ Fin n, AffineIndependent ℝ (fun i => x (e i))) ∧
      ∀ e : Fin 5 ↪ Fin n, ¬ ∃ c : Coord 3, ∃ r : ℝ, ∀ i, x (e i)∈Metric.sphere c r := by
  have mg : Measurable γ := (continuous_iff_continuousAt.mpr fun u => (an u).continuousAt).measurable
  let : IsProbabilityMeasure (ν.map γ) := (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  obtain ⟨hp,hs⟩ := plane_sphere an jets
  apply ae_all_iff.mpr
  intro n
  exact (CurveSimultaneousRates.prefix_law (ν.map γ) n).quasiMeasurePreserving.tendsto_ae
    (AnalyticCurveGeneralPositionTheorem.general_position an hp hs ν n)

end Crossings.AnalyticCurveFrontPosition
