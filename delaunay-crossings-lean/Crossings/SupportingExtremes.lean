-- Why a finite endpoint of a pencil must acquire an additional contact.
import Crossings.SupportingInterval
import Crossings.EndpointEmptiness
import Crossings.OrdinaryLocus

noncomputable section
namespace Crossings.SupportingExtremes

open Set Metric Filter EndpointPower PencilInterval OrdinaryPower EndpointEmptiness OrdinaryLocus
open SphereSupport SupportSlopes
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem stable_base [FiniteDimensional ℝ E] {V : Set E} (e : OpenPartialHomeomorph D V) (c p ν : E) (a : ℝ) (x : V)
    (supp : ∀ y∈V, 0≤power c p ν a y) (hx : power c p ν a x=0)
    (plane : ⟪ν,(x:E)-p⟫_ℝ=0)
    (ordinary : ChartOrdinary e (c+(a/2) • ν,dist p (c+(a/2) • ν)) x)
    (smooth : ContDiffAt ℝ 2 (fun z => (e z:E)) (e.symm x))
    (perp : ∀ v : D, ⟪ν,fderiv ℝ (fun z => (e z:E)) (e.symm x) v⟫_ℝ=0) :
    ∀ᶠ z : ℝ × V in 𝓝 (a,x), 0≤power c p ν z.1 z.2 := by
  let B (t : ℝ) := (c+(t/2) • ν,dist p (c+(t/2) • ν))
  let φ (u : D) := (e u:E)
  let u := e.symm x
  have ex : e u=x := e.right_inv ordinary.1
  have power_eq (t : ℝ) (y : E) : chartPower id (B t,y)=power c p ν t y := by
    simp [chartPower,power,B,dist_eq_norm]
  have hm : IsLocalMin (fun v => power c p ν a (φ v)) u := by
    apply Eventually.of_forall
    intro v
    simpa [φ,ex,hx] using supp (e v) (e v).property
  have df : DifferentiableAt ℝ φ u := smooth.differentiableAt (by norm_num)
  have dp : DifferentiableAt ℝ (fun v => power c p ν a (φ v)) u := by
    exact (((df.hasFDerivAt.sub_const _).norm_sq).sub_const _).differentiableAt
  have dh : HasFDerivAt (fun z => ⟪ν,φ z-p⟫_ℝ) (0 : D →L[ℝ] ℝ) u := by
    have hh := ((innerSL ℝ ν).hasFDerivAt.comp u (df.hasFDerivAt.sub_const p))
    have hzero : (innerSL ℝ ν).comp (fderiv ℝ φ u) = 0 := by
      ext v
      simpa only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,zero_apply] using perp v
    rw [← hzero]
    simpa only [Function.comp_def,innerSL_apply_apply] using hh
  have stationary (t : ℝ) : fderiv ℝ (fun v => chartPower id (B t,φ v)) u=0 := by
    have eq : (fun v => chartPower id (B t,φ v)) =
       fun v => power c p ν a (φ v)-(t-a)*⟪ν,φ v-p⟫_ℝ :=
      funext fun v => (power_eq _ _).trans (power_increment ..)
    rw [eq]
    simpa [Pi.sub_def,hm.fderiv_eq_zero] using (dp.hasFDerivAt.sub (dh.const_mul (t-a))).fderiv
  let branch : OrdinaryBranch D V B a := {
    chart := e, coord := fun _ => u, source_mem := e.map_target ordinary.1,
    coord_cont := continuousAt_const, smooth := smooth,
    initial_zero := by rw [ex,power_eq,hx],
    hessian := ordinary.2,
    critical := Eventually.of_forall stationary }
  have support : IsSupport V height (powerPlane (B a).1 ((B a).2^2)) := by
    intro y hy
    apply sub_nonneg.mp
    change 0≤gap height (powerPlane (B a).1 ((B a).2^2)) y
    rw [gap_eq_power]
    simpa [B,power,dist_eq_norm] using supp y hy
  have site (t) : branch.site t = x := ex
  obtain ⟨C,hC,_,_,localMin⟩ := branch.quadratic (by dsimp [B]; fun_prop) support
  rw [site] at localMin
  filter_upwards [localMin] with w hw
  have h := hw.2.1
  rw [site,power_eq,power_eq,power_increment c p ν (x:E) a w.1,hx,plane,mul_zero,sub_self] at h
  exact (add_nonneg le_rfl (mul_nonneg hC.le (sq_nonneg _))).trans h

theorem active_extra {V : Set E} (compact : IsCompact V) (base : Set E) (c p ν : E) (a step : ℝ)
    (supp : ∀ y∈V, 0≤power c p ν a y)
    (stable : ∀ x : V, (x:E)∈base → power c p ν a x=0 →
      ∀ᶠ z : ℝ × V in 𝓝 (a,x), 0≤power c p ν z.1 z.2)
    (endpoint : ∀ t : ℝ, 0<t → ¬ ∀ y∈V, 0≤power c p ν (a+t*step) y) :
    ∃ x ∈ V, x∉base ∧ power c p ν a x=0 ∧ 0≤step*⟪ν,x-p⟫_ℝ := by
  by_contra! none
  let _ : CompactSpace V := isCompact_iff_compactSpace.mp compact
  let good (t : ℝ) (y : V) := 0≤t → 0≤power c p ν (a+t*step) y
  have localGood (x : V) : ∀ᶠ z : ℝ × V in 𝓝 ((0:ℝ),x), good z.1 z.2 := by
    by_cases zero : power c p ν a x=0
    · by_cases belongs : (x:E)∈base
      · have T : Tendsto (fun z : ℝ × V => (a+z.1*step,z.2)) (𝓝 (0,x)) (𝓝 (a,x)) := by
          simpa using ((show Continuous (fun z : ℝ × V => (a+z.1*step,z.2)) by fun_prop).continuousAt (x:=(0,x))).tendsto
        exact (T.eventually (stable x belongs zero)).mono fun z hz _ => hz
      · have h := none (x:E) x.property belongs zero
        have slope : Continuous (fun z : ℝ × V => step*⟪ν,(z.2:E)-p⟫_ℝ) := by fun_prop
        filter_upwards [slope.continuousAt.eventually_lt continuousAt_const h] with z hz
        intro t
        rw [power_increment c p ν (z.2:E) a (a+z.1*step)]
        have s : (a+z.1*step-a)*⟪ν,(z.2:E)-p⟫_ℝ=z.1*(step*⟪ν,(z.2:E)-p⟫_ℝ) := by ring
        rw [s]
        exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos t hz.le).trans (supp _ z.2.property))
    · have pos := lt_of_le_of_ne (supp _ x.property) (Ne.symm zero)
      have cont : Continuous (fun z : ℝ × V => power c p ν (a+z.1*step) z.2) := by unfold power; fun_prop
      have p0 : 0 < power c p ν (a+(0:ℝ)*step) x := by simpa using pos
      exact (continuousAt_const.eventually_lt cont.continuousAt p0).mono fun z hz _ => hz.le
  have allGood := isCompact_univ.eventually_forall_of_forall_eventually (P:=good) (fun x _ => localGood x)
  obtain ⟨b,hb,inside⟩ := Metric.mem_nhds_iff.mp allGood
  have tpos := half_pos hb
  have valid := inside (show b/2∈ball (0:ℝ) b by simpa [mem_ball,Real.dist_eq,abs_of_pos tpos,abs_of_pos hb] using half_lt_self hb)
  exact endpoint _ tpos fun y hy => valid ⟨y,hy⟩ (mem_univ _) tpos.le

theorem opposite_endpoints {V : Set E} (compact : IsCompact V) (base : Set E) (c p ν : E)
    {l r : ℝ} (lr : l≤r)
    (feasible : ∀ a : ℝ, (∀ y∈V, 0≤power c p ν a y) ↔ a∈Icc l r)
    (baseContact : ∀ a∈Icc l r, ∀ y∈base, y∈V ∧ power c p ν a y=0)
    (stable : ∀ a∈({l,r}:Set ℝ), ∀ x : V, (x:E)∈base → power c p ν a x=0 →
      ∀ᶠ z : ℝ × V in 𝓝 (a,x), 0≤power c p ν z.1 z.2)
    (transverse : ∀ a∈({l,r}:Set ℝ), ∀ x∈V, x∉base → power c p ν a x=0 → ⟪ν,x-p⟫_ℝ≠0)
    (unique : ∀ a∈({l,r}:Set ℝ), ({x∈V | power c p ν a x=0} \ base).Subsingleton) :
    l<r ∧ ∃ x y : E, x∉base ∧ y∉base ∧ x≠y ∧ ⟪ν,x-p⟫_ℝ<0 ∧ 0<⟪ν,y-p⟫_ℝ ∧
      V ∩ sphere (c+(l/2) • ν) (dist p (c+(l/2) • ν))=insert x base ∧
      V ∩ sphere (c+(r/2) • ν) (dist p (c+(r/2) • ν))=insert y base := by
  have el : l∈({l,r}:Set ℝ) := by simp
  have er : r∈({l,r}:Set ℝ) := by simp
  have hl : l∈Icc l r := ⟨le_rfl,lr⟩
  have hr : r∈Icc l r := ⟨lr,le_rfl⟩
  obtain ⟨x,xV,xb,x0,hx⟩ := active_extra compact base c p ν l (-1) ((feasible l).mpr hl) (stable l el)
    (fun t ht h => by have hle := ((feasible _).mp h).1; linarith)
  obtain ⟨y,yV,yb,y0,hy⟩ := active_extra compact base c p ν r 1 ((feasible r).mpr hr) (stable r er)
    (fun t ht h => by have hle := ((feasible _).mp h).2; linarith)
  have neg : ⟪ν,x-p⟫_ℝ<0 := lt_of_le_of_ne (by linarith) (transverse l el x xV xb x0)
  have pos : 0<⟪ν,y-p⟫_ℝ := lt_of_le_of_ne (by linarith) (transverse r er y yV yb y0).symm
  have distinct : x≠y := fun eq => (not_lt_of_ge (eq ▸ neg.le)) pos
  have neq : l≠r := by
    rintro rfl
    exact distinct ((unique l el) ⟨⟨xV,x0⟩,xb⟩ ⟨⟨yV,y0⟩,yb⟩)
  have eqn (a) (ha:a∈({l,r}:Set ℝ)) (ok:a∈Icc l r) (z) (hz:z∈V) (out:z∉base) (w:power c p ν a z=0) :
      V ∩ sphere (c+(a/2) • ν) (dist p (c+(a/2) • ν))=insert z base := by
    have touch (u:E) : u∈sphere (c+(a/2) • ν) (dist p (c+(a/2) • ν)) ↔ power c p ν a u=0 := by
      simp only [mem_sphere,dist_eq_norm,power,sub_eq_zero]
      exact ⟨fun h => congrArg (·^2) h, fun h => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
    ext u
    constructor
    · rintro ⟨uV,us⟩
      by_cases ub : u∈base
      · exact Or.inr ub
      · exact Or.inl ((unique a ha) ⟨⟨uV,(touch u).mp us⟩,ub⟩ ⟨⟨hz,w⟩,out⟩)
    · rintro (rfl|ub)
      · exact ⟨hz,(touch _).mpr w⟩
      · exact ⟨(baseContact a ok u ub).1,(touch _).mpr (baseContact a ok u ub).2⟩
  exact ⟨lt_of_le_of_ne lr neq,x,y,xb,yb,distinct,neg,pos,eqn l el hl x xV xb x0,eqn r er hr y yV yb y0⟩

end Crossings.SupportingExtremes
