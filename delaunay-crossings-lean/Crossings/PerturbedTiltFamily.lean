-- Used in fourth-order contact on a connected analytic curve.
import Crossings.PerturbedTilt

noncomputable section
namespace Crossings.PerturbedTilt
open Set Filter Metric CircleGeometry HelicalContact HelicalAngularCharts SupportSlopes
open scoped Topology InnerProductSpace

def correction (front : ℝ → Space) (rear : Bool → ℝ → Space) (t e f w k : ℝ) : Plane Space :=
  let q := data front rear t e f w k f
  ⟨(w^3)^2 • grad q,(w^3)^2 * intercept q⟩

def totalPlane (τ : ℝ) (L : Plane Space) : Plane Space :=
  let B := SphereSupport.powerPlane (HelicalContact.center τ) 4
  ⟨B.grad+L.grad,B.intercept+L.intercept⟩

theorem total_gap (τ : ℝ) (L : Plane Space) (z : Space) :
    gap SphereSupport.height (totalPlane τ L) z=power τ z-L.eval z := by
  rw [show power τ z=gap SphereSupport.height (SphereSupport.powerPlane (HelicalContact.center τ) 4) z
    from (SphereSupport.gap_eq_power _ _ _).symm]
  simp only [totalPlane,gap,Plane.eval,inner_add_left]
  ring

def correctedPower (front : ℝ → Space) (rear : Bool → ℝ → Space) (t e f w k : ℝ) (z : Space) :=
  power (t+k*w^3) z-(correction front rear t e f w k).eval z

theorem correction_eval (front : ℝ → Space) (rear : Bool → ℝ → Space) (t e f w k : ℝ)
    (z : Space) :
    let q := data front rear t e f w k f
    (correction front rear t e f w k).eval z=
      (w^3)^2*(gx q*z 0 + gy q*z 1+ (q.2 2-(gx q*(front f) 0 +gy q*(front f) 1))) := by
  simp only [correction,Plane.eval,real_inner_smul_left,intercept,grad_eval]
  rw [show (data front rear t e f w k f).1 2=front f from rfl]
  ring

theorem time_continuous (front : ℝ → Space) (rear : Bool → ℝ → Space) (t e f w : ℝ)
    (z : Space) : Continuous (fun k => correctedPower front rear t e f w k z) := by
  have cp (v : Space) : Continuous (fun k : ℝ => power (t+k*w^3) v) := by
    exact ((continuous_const.sub (HelixGlobal.center_smooth.continuous.comp
      (continuous_const.add (continuous_id.mul continuous_const)))).norm.pow 2).sub continuous_const
  simp only [correctedPower,correction_eval]
  apply (cp _).sub
  let a := rear true t
  let b := rear false (t+e*w^3)
  let c := front f
  let den := (a 0-c 0)*(b 1-c 1)-(a 1-c 1)*(b 0-c 0)
  let V (z : Space) (k : ℝ) := power (t+k*w^3) z/(w^3)^2
  have cv (z) : Continuous (V z) := (cp z).div_const _
  let X (k : ℝ) := ((V a k-V c k)*(b 1-c 1)-(V b k-V c k)*(a 1-c 1))/den
  let Y (k : ℝ) := ((a 0-c 0)*(V b k-V c k)-(b 0-c 0)*(V a k-V c k))/den
  change Continuous (fun k : ℝ => (w^3)^2*(X k*z 0+Y k*z 1+(V c k-(X k*c 0+Y k*c 1))))
  have cx : Continuous X := ((((cv a).sub (cv c)).mul continuous_const).sub
    (((cv b).sub (cv c)).mul continuous_const)).div_const _
  have cy : Continuous Y := ((continuous_const.mul ((cv b).sub (cv c))).sub
    (continuous_const.mul ((cv a).sub (cv c)))).div_const _
  exact continuous_const.mul (((cx.mul continuous_const).add (cy.mul continuous_const)).add
    ((cv c).sub ((cx.mul continuous_const).add (cy.mul continuous_const))))

theorem front_derivative (front : ℝ → Space) (rear : Bool → ℝ → Space)
    (t e f w k u : ℝ) (hw : 0<w) (hd : DifferentiableAt ℝ front u) :
    HasDerivAt (fun v => correctedPower front rear t e f w k (front v))
      ((w^3)^2*slope (data front rear t e f w k u)) u := by
  let τ := t+k*w^3
  let q := data front rear t e f w k u
  let L := correction front rear t e f w k
  have d₀ := hd.sub_const (HelicalContact.center τ)
  have dr : DifferentiableAt ℝ (fun v => power τ (front v)) u := by
    convert (d₀.inner ℝ d₀).sub_const 4 using 1
    simp [power]
  have dl := ((innerSL ℝ L.grad).hasFDerivAt.comp_hasDerivAt u hd.hasDerivAt).add_const L.intercept
  convert! dr.hasDerivAt.sub dl using 1
  change (w^3)^2*(deriv (fun z => power τ (front z)) u/(w^3)^2-⟪grad q,deriv front u⟫_ℝ)=
    deriv (fun z => power τ (front z)) u-⟪(w^3)^2 • grad q,deriv front u⟫_ℝ
  rw [real_inner_smul_left]
  field_simp [hw.ne']

end Crossings.PerturbedTilt
