-- A matched local front jet rules out containment of the closed curve in any plane or sphere, for every prefix of one iid sample from its arclength law.
import Crossings.AnalyticCurveFrontPosition
import Crossings.SmoothCircleLength
import Crossings.AnalyticBandJets

noncomputable section
namespace Crossings.AnalyticShrinkingGeneralPosition
open Set Filter Metric Real MeasureTheory CircleGeometry SmoothCircleLength
open AnalyticCurveFrontPosition
open scoped Topology ContDiff InnerProductSpace

private theorem germ_nonconstant {γ : ℝ → Space} {t : ℝ} (smoothArc : ContDiff ℝ ∞ γ)
    (jets : FrontJet γ t) (A : ℝ) (v : Space) (K : ℝ)
    (ident : ∀ᶠ u in 𝓝 t, A*‖γ u‖^2+⟪v,γ u⟫_ℝ=K) : A=0 ∧ v=0 := by
  let f (i : Fin 3) (u : ℝ) := γ u i
  have smooth (i : Fin 3) (m : ℕ) : ContDiffAt ℝ m (f i) t :=
    (((contDiff_piLp 2).1 smoothArc) i).contDiffAt.of_le (by simp)
  have h0 := smooth 0
  have h1 := smooth 1
  have h2 := smooth 2
  have expr : (fun u => A*((f 0 u*f 0 u+f 1 u*f 1 u)+f 2 u*f 2 u)+
      ((v 0*f 0 u+v 1*f 1 u)+v 2*f 2 u)) =ᶠ[𝓝 t] fun _ => K := by
    filter_upwards [ident] with u h
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply] at h
    simpa [Fin.sum_univ_succ,f,mul_comm,add_assoc,pow_two] using h
  let sq (m : ℕ) (i : Fin 3) := ∑ j ∈ Finset.range (m+1),
    (Nat.choose m j : ℝ)*jet j i*jet (m-j) i
  have get (m : ℕ) (lo : m≠0) (hi : m≤4) :
      A*((sq m 0+sq m 1)+sq m 2)+((v 0*jet m 0+v 1*jet m 1)+v 2*jet m 2)=0 := by
    have h := (expr.iteratedDeriv m).eq_of_nhds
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

theorem all_prefixes {M : ℕ} (L : Loop) (analytic : AnalyticOnNhd ℝ L.curve univ)
    (γ : Fin 3 → ℝ → Space) (θ : ℝ → ℝ)
    (smooth : ContDiff ℝ ∞ (γ 0)) (jets : AnalyticBandJets.Matches M γ) (hM : 4≤M)
    (front : L.curve ∘ θ =ᶠ[𝓝 0] γ 0) :
    ∀ᵐ x ∂Measure.infinitePi (fun _:ℕ => L.sampling), ∀ n : ℕ,
      (∀ e : Fin 4 ↪ Fin n, AffineIndependent ℝ (fun i => x (e i))) ∧
      ∀ e : Fin 5 ↪ Fin n, ¬ ∃ c : Space, ∃ r : ℝ, ∀ i, x (e i)∈sphere c r := by
  have jet0 : FrontJet (γ 0) 0 := of_matched_jets fun j hj i => jets 0 j (hj.trans hM) i
  have never (A : ℝ) (v : Space) (K : ℝ) (ident : ∀ t, A*‖L.curve t‖^2+⟪v,L.curve t⟫_ℝ=K) :
      A=0 ∧ v=0 := germ_nonconstant smooth jet0 A v K (by
    filter_upwards [front] with u h
    rw [←h]
    exact ident (θ u))
  have planes (v : Space) (nv : v≠0) (a : ℝ) : ∃ t, ⟪v,L.curve t⟫_ℝ≠a := by
    by_contra! all
    exact nv (never 0 v a (by simpa using all)).2
  have spheres (c : Space) (r : ℝ) : ∃ t, L.curve t∉sphere c r := by
    by_contra! all
    apply one_ne_zero (never 1 ((-2:ℝ) • c) (r^2-‖c‖^2) ?_).1
    intro t
    have e := congrArg (fun y : ℝ => y^2) (mem_sphere.mp (all t))
    change dist (L.curve t) c^2=r^2 at e
    rw [dist_eq_norm,norm_sub_sq_real,←real_inner_comm (L.curve t) c] at e
    rw [real_inner_smul_left]
    linarith
  let μ := (volume.withDensity (fun u : ℝ => ENNReal.ofReal (L.speed u))).restrict periodSet
  let ν := ENNReal.ofReal (1/L.length) • μ
  have eqn : ν.map L.curve=L.sampling :=
    Measure.map_smul _ L.smooth.continuous.measurable.aemeasurable
  have : IsProbabilityMeasure (ν.map L.curve) := eqn ▸ inferInstanceAs (IsProbabilityMeasure L.sampling)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    L.smooth.continuous.measurable.aemeasurable).mp this
  let : NullSingletonClass μ := by dsimp only [μ]; infer_instance
  let : NullSingletonClass ν := ⟨fun t => by simp [ν,Measure.smul_apply]⟩
  have an (t : ℝ) := analytic t (mem_univ t)
  apply ae_all_iff.mpr
  intro n
  have finite := AnalyticCurveGeneralPositionTheorem.general_position an planes spheres ν n
  rw [eqn] at finite
  exact (CurveSimultaneousRates.prefix_law L.sampling n).quasiMeasurePreserving.tendsto_ae finite

end Crossings.AnalyticShrinkingGeneralPosition
