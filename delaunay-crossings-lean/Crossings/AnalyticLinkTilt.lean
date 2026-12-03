-- The physical supporting spheres and the perturbation of their four incident sites.
import Crossings.AnalyticLinkArcCharts
import Crossings.CurveQuarticTaylor
import Crossings.CurveSimultaneousIncidence

noncomputable section
namespace Crossings.AnalyticLinkTilt

open Set Filter CircleGeometry AnalyticLinkStereography AnalyticLinkProjection AnalyticLinkContactFamily
open AnalyticLinkHeights AnalyticLinkCircles AnalyticLinkExterior AnalyticLinkArcCharts
open CurveSimultaneousTilt CurveSimultaneousTiltScale CurveSimultaneousTiltRoot CurveQuarticTaylor
open scoped Topology ContDiff InnerProductSpace

def phases : Set ℝ := Icc 0 1
def band : Set ℝ := Icc (1/4) (1/2)
def Φ (t : ℝ) := SphereSupport.powerPlane (ballCenter t) (ballRadius t ^ 2)
def P (t : ℝ) := SupportSlopes.gap SphereSupport.height (Φ t)
def powerF (q : ℝ × ℝ) := ballPower q.1 (beta q.2)
def A (q : ℝ × ℝ) := coefficients q 0

theorem plane_power (t : ℝ) (y : Space) : P t y=ballPower t y :=
  SphereSupport.gap_eq_power _ _ _

theorem sphere_contDiffAt {t : ℝ} (ht : t∈phases) :
    ContDiffAt ℝ ∞ ballCenter t ∧ ContDiffAt ℝ ∞ ballRadius t := by
  let K := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h : ContDiffAt ℝ ∞ linear t := by unfold linear; fun_prop
  have den : ContDiffAt ℝ ∞ (fun u => poleValue 3 (linear u)) t := by
    dsimp [poleValue,linear]; fun_prop
  have nz := (pole_positive ht).ne'
  constructor
  · let f (u : ℝ) : Fin 3 → ℝ := ![-(linear u).1/poleValue 3 (linear u),
      -(linear u).2.1/poleValue 3 (linear u),-(linear u).2.2.2/poleValue 3 (linear u)]
    change ContDiffAt ℝ ∞ (K ∘ f) t
    apply K.toContinuousLinearMap.contDiff.contDiffAt.comp t
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact h.fst.neg.div den nz
    · exact h.snd.fst.neg.div den nz
    · exact h.snd.snd.snd.neg.div den nz
  · have num : ContDiffAt ℝ ∞ (fun u => quad (linear u)-3^2) t := by
      dsimp [quad,linear]; fun_prop
    exact (num.sqrt (section_positive t).ne').div den nz

private theorem coeff_at {t : ℝ} (ht : t∈phases) (u : ℝ) (i : Fin 3) :
    ContinuousAt (fun q => coefficients q i) (t,u) := by
  have comp (f : ℝ→Space) (cf : Continuous f) (k : ℝ → ℝ) (ck : Continuous k) :
      ContinuousAt (fun q : ℝ×ℝ => weight q.1 (f q.2)*k (q.2-q.1)) (t,u) :=
    ((continuousAt_weight t ht _).comp_of_eq (continuousAt_fst.prodMk (cf.continuousAt.comp continuousAt_snd)) rfl).mul
      (ck.continuousAt.comp (continuousAt_snd.sub continuousAt_fst))
  fin_cases i
  · exact comp _ continuous_beta _ AnalyticLinkContactOrders.continuous_coefficients.1
  · exact comp _ continuous_rho _ AnalyticLinkContactOrders.continuous_coefficients.2.1
  · exact comp _ (continuous_rho.comp (continuous_id.add continuous_const)) _ AnalyticLinkContactOrders.continuous_coefficients.2.2

private theorem front_smooth {t : ℝ} (ht : t∈phases) (u : ℝ) : ContDiffAt ℝ ∞ powerF (t,u) := by
  obtain ⟨hc,hr⟩ := sphere_contDiffAt ht
  let f (q : ℝ×ℝ) := beta q.2-ballCenter q.1
  have bf : ContDiffAt ℝ ∞ beta u := (analyticAt_beta u).contDiffAt
  have smooth : ContDiffAt ℝ ∞ f (t,u) :=
    (bf.comp (t,u) contDiffAt_snd).sub (hc.comp (t,u) contDiffAt_fst)
  have eq : powerF=(fun q : ℝ×ℝ => ⟪f q,f q⟫_ℝ-(ballRadius q.1)^2) := by
    funext q
    rw [real_inner_self_eq_norm_sq]; rfl
  rw [eq]
  exact (smooth.inner ℝ smooth).sub ((hr.comp (t,u) contDiffAt_fst).pow 2)

private theorem front_contact : Contact powerF A phases univ := by
  refine ⟨isOpen_univ,convex_univ,subset_univ _,fun t ht u _ => front_smooth ht u,?_,?_⟩
  · intro t ht
    exact (coeff_at ht t 0).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl
  · intro t ht
    exact .of_forall (fun u => (powers_on_arcs (u:=u) ht).1)

def H : Family where
  plus := rho
  minus := fun u => rho (u+phase)
  front := beta
  velocity := deriv beta
  ap q := coefficients q.swap 1
  am q := coefficients q.swap 2
  af q := coefficients q.swap 0
  sf q := normalizedSlope q.swap
where normalizedSlope := CurveQuarticTaylor.normalized 1 powerF A

theorem physical_data : PowerOn H P phases := by
  constructor
  · intro z t ht
    have h := (continuousAt_power ht z).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
    have eq : (fun τ => P τ z)=(fun τ => ballPower τ z) := funext fun τ => plane_power τ z
    exact eq ▸ h.continuousWithinAt
  · intro u _ t ht
    rw [plane_power]
    exact (powers_on_arcs (u:=u) ht).2.1
  · intro u _ t ht
    rw [plane_power]
    exact (powers_on_arcs (u:=u) ht).2.2
  · intro u _ t ht
    rw [plane_power]
    exact (powers_on_arcs (u:=u) ht).1
  · intro u _ t ht
    have eq : (fun z => P t (H.front z))=(fun z => powerF (t,z)) :=
      funext fun z => plane_power t (beta z)
    rw [eq]
    have h : DifferentiableAt ℝ (fun z => powerF (t,z)) u :=
      ((front_smooth ht u).comp u (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    change HasDerivAt _ (CurveQuarticTaylor.normalized 1 powerF A (t,u)*(u-t)^3) u
    rw [←first_factor front_contact ht]
    exact h.hasDerivAt
  · intro u _
    exact (analyticAt_beta u).differentiableAt.hasDerivAt

theorem regular {t : ℝ} (ht : t∈interior phases) : Regular H t := by
  have c (i : Fin 3) : ContinuousAt (fun q : ℝ×ℝ => coefficients q.swap i) (t,t) := (coeff_at (interior_subset ht) t i).comp_of_eq continuous_swap.continuousAt rfl
  have fb := first_swapped front_contact ht
  have cf : ContDiff ℝ 1 beta := contDiff_iff_contDiffAt.mpr fun u => (analyticAt_beta u).contDiffAt
  exact ⟨continuous_rho.continuousAt,(continuous_rho.comp (continuous_id.add continuous_const)).continuousAt,
    continuous_beta.continuousAt,cf.continuous_deriv_one.continuousAt,c 1,c 2,c 0,fb.1,fb.2⟩

theorem arc_points_ne {t : ℝ} (ht : t∈phases) {i j : Fin 3} (ij : i≠j) :
    arcPoint i t≠arcPoint j t := by
  have hJ : t∈window := ⟨by dsimp [left]; linarith [ht.1],by dsimp [right]; linarith [ht.2]⟩
  intro eq
  exact disjoint_left.mp (disjoint_charts ij) ⟨t,hJ,eq⟩ ⟨t,hJ,rfl⟩

private theorem distances {t : ℝ} (ht : t∈phases) (i : Fin 3) :
    ‖arcPoint i t-ballCenter t‖=ballRadius t := by
  have z := powers_on_arcs (u:=t) ht
  simp only [sub_self,zero_pow (by decide : 4≠0),zero_pow (by decide : 2≠0),mul_zero] at z
  have eq : ballPower t (arcPoint i t)=0 := by fin_cases i <;> first | exact z.1 | exact z.2.1 | exact z.2.2
  exact (sq_eq_sq₀ (norm_nonneg _) (radius_positive ht).le).mp (sub_eq_zero.mp eq)

theorem independent {t : ℝ} (ht : t∈phases) :
    LinearIndependent ℝ ![H.plus t-H.front t,H.minus t-H.front t] := by
  let c := ballCenter t-arcPoint 0 t
  have radius : ‖c‖=ballRadius t := (norm_sub_rev ..).trans (distances ht 0)
  have dist (i : Fin 3) : ‖arcPoint i t-arcPoint 0 t-c‖=‖c‖ := by
    rw [radius]
    convert distances ht i using 2
    dsimp [c]
    abel
  apply chord_independence (c:=c) (sub_ne_zero.mpr (arc_points_ne ht (by decide : (1:Fin 3)≠0)))
    (sub_ne_zero.mpr (arc_points_ne ht (by decide : (2:Fin 3)≠0)))
    (fun h => arc_points_ne ht (by decide : (1:Fin 3)≠2) (sub_left_inj.mp h)) (dist 1) (dist 2)

theorem exact_arc (i : Fin 3) :
    ExactArc univ phases ballCenter (sphereOffset ballCenter ballRadius) (arcPoint i) (![4,2,2] i) := by
  have analytic (u : ℝ) : AnalyticAt ℝ (arcPoint i) u := by
    fin_cases i
    · exact analyticAt_beta _
    · exact analyticAt_rho _
    · change AnalyticAt ℝ (fun x => rho (x+phase)) u
      let S (v : ℝ) := v+phase
      change AnalyticAt ℝ (rho ∘ S) u
      have hS : AnalyticAt ℝ S u := by dsimp [S]; fun_prop
      have hρ : AnalyticAt ℝ rho (S u) := analyticAt_rho _
      exact hρ.comp hS
  refine ⟨(contDiff_iff_contDiffAt.mpr (fun u => (analytic u).contDiffAt)).contDiffOn,?_⟩
  intro t ht
  have hwin : (t,t)∈rectangle := ⟨ht,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  refine ⟨fun u => coefficients (t,u) i,
    (coeff_at ht t i).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl,positive hwin i,?_⟩
  apply Filter.Eventually.of_forall
  intro u
  rw [arcPower_eq_sphere_power]
  have pow := powers_on_arcs (u:=u) ht
  fin_cases i <;> first | exact pow.1 | exact pow.2.1 | exact pow.2.2

private theorem tangent_orientation_zero :
    0 < (deriv beta 0) 1 ∧ 0 < (rho 0-beta 0) 1 ∧ (rho (0+phase)-beta 0) 1 < 0 := by
  have da := ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 3)).hasFDerivAt.comp_hasDerivAt 0
    (analyticAt_beta 0).differentiableAt.hasDerivAt).deriv
  have den : 1-b≠0 := by linarith [show b<1 by nlinarith [axes.2.2.2,sq_nonneg (b-1)]]
  have trig := (Real.hasDerivAt_sin (0:ℝ)).const_mul a
  have cc := (Real.hasDerivAt_cos (2*(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (2:ℝ))
  have dr := (trig.div ((hasDerivAt_const 0 (1:ℝ)).sub (cc.const_mul b)) (by simpa using den)).deriv
  have vv : (deriv beta 0) 1 = a/(1-b) := by
    change deriv (fun u => a*Real.sin u/(1-b*Real.cos (2*u))) 0 = (deriv beta 0) 1 at da
    rw [←da]
    exact dr.trans (by simp [Pi.sub_apply]; field_simp)
  have d0 := (XY_off_pole 0).2
  have d1 := (XY_off_pole phase).2
  have nz : 0<1-b := by nlinarith [axes.2.2.2,sq_nonneg (b-1)]
  have z : beta 0 1=0 := by change a*Real.sin 0/(1-b*Real.cos (2*0))=0; simp
  have a0 : 0<rho 0 1 := by
    apply div_pos _ d0
    change 0<a/4*(Real.sin 0+3*Real.cos 0)
    simpa using (show 0<a/4*3 by linarith [axes.1])
  have a1 : rho phase 1<0 := by
    apply div_neg_of_neg_of_pos _ d1
    change a/4*(Real.sin phase+3*Real.cos phase)<0
    rw [phase_trig.1,phase_trig.2]
    linarith [axes.1]
  rw [vv]
  refine ⟨div_pos axes.1 nz,?_,?_⟩
  · change 0<rho 0 1-beta 0 1
    rwa [z,sub_zero]
  · change rho (0+phase) 1-beta 0 1<0
    rwa [zero_add,z,sub_zero]

theorem physical_signs {t : ℝ} (ht : t∈phases) :
    0<Dplus (reference H t) ∧ Dminus (reference H t)<0 ∧ 0≤H.af (t,t) := by
  let b' := fun u => rho (u+phase)
  have hd (u : ℝ) (hu : u∈phases) : rho u≠beta u ∧ b' u≠beta u ∧ rho u≠b' u ∧
      iteratedDeriv 1 beta u≠0 :=
    ⟨(separate u u).symm,(separate u _).symm,arc_points_ne hu (by decide : (1:Fin 3)≠2),
      by simpa only [iteratedDeriv_one,AnalyticLinkEmbedding.curve,ite_true] using AnalyticLinkEmbedding.velocity_ne_zero true u⟩
  obtain ⟨α,γ,_,_,alt,split⟩ := lemma_D1 isOpen_univ convex_univ (show (0:ℝ)<1 by norm_num)
    (subset_univ _) (fun u hu => (sphere_contDiffAt hu).1.differentiableAt (by simp) |>.differentiableWithinAt)
    (fun u hu => (sphere_contDiffAt hu).2.differentiableAt (by simp) |>.differentiableWithinAt)
    (exact_arc 0) (exact_arc 1) (exact_arc 2) (Γ:=link)
    (fun u _ => Or.inl ⟨u,rfl⟩) (fun u _ => Or.inr ⟨u,rfl⟩)
    (fun u _ => Or.inr ⟨u+phase,rfl⟩) hd
  have coeff (u : ℝ) (hu : u∈phases) : α u • (rho u-beta u) + γ u • (b' u-beta u)=deriv beta u := by
    have eq : arcPoint 0=beta := by funext x; rfl
    have ep : arcPoint 1=rho := by funext x; rfl
    have em : arcPoint 2=b' := by funext x; rfl
    simpa only [iteratedDeriv_one,eq,ep,em] using ((split u hu).1 (α u) (γ u)).2 ⟨rfl,rfl⟩
  have signs : 0<α t ∧ γ t<0 := by
    rcases alt with ok|bad
    · exact ok _ ht
    · obtain ⟨a0,g0⟩ := bad 0 (by constructor <;> norm_num)
      obtain ⟨v,p,m⟩ := tangent_orientation_zero
      have e := congrArg (fun x : Space => x 1) (coeff 0 ⟨le_rfl,zero_le_one⟩)
      change α 0*(rho 0-beta 0) 1 + γ 0*(rho (0+phase)-beta 0) 1=(deriv beta 0) 1 at e
      linarith [mul_neg_of_neg_of_pos a0 p,mul_neg_of_pos_of_neg g0 m]
  have g := coefficients_unique (independent ht) (coeff t ht)
  have hwin : (t,t)∈rectangle := ⟨ht,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  change 0 < coefficients (t,t) 1 * firstCoeff _ _ _ ∧ coefficients (t,t) 2 * secondCoeff _ _ _<0 ∧
    0≤coefficients (t,t) 0
  exact ⟨mul_pos (positive hwin 1) (g.1.symm ▸ signs.1),
    mul_neg_of_pos_of_neg (positive hwin 2) (g.2.symm ▸ signs.2),(positive hwin 0).le⟩

theorem four_sites :
    ∃ ξ₂ > (0:ℝ), ∃ ω₀ > (0:ℝ), ∀ t∈band, ∀ e∈Icc (1:ℝ) 2, ∀ w∈Ioo (0:ℝ) ω₀,
      ∀ F∈Icc (0:ℝ) ξ₂, ∀ G∈Icc (0:ℝ) ξ₂, F<G →
        let a := H.plus t
        let b := H.minus (t+e*w^3)
        let f := H.front (t+F*w^2)
        let g := H.front (t+G*w^2)
        AffineIndependent ℝ (![a,b,f,g] : Fin 4 → Space) ∧
          ∃ k∈Ioo 0 e, corrected H P t e F w k (t+G*w^2)=0 ∧
            ∃ r> (0:ℝ), ({a,b,f,g}:Set Space) ⊆ Metric.sphere
                (SphereSupport.center (CurveSimultaneousIncidence.tiltedPlane H Φ t e F w k)) r := by
  have sub : band ⊆ interior phases := by
    rw [phases,interior_Icc]
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact CurveSimultaneousIncidence.uniform_circumsphere H Φ isCompact_Icc
    (nonempty_Icc.mpr (by norm_num)) sub physical_data (fun _ ht => regular (sub ht))
    (fun _ ht => independent (interior_subset (sub ht))) (fun _ ht => physical_signs (interior_subset (sub ht)))

end Crossings.AnalyticLinkTilt
