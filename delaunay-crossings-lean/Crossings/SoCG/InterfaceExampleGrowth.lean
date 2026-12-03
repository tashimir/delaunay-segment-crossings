-- Growth estimates at the change of contacts.
import Crossings.SoCG.InterfaceExample

noncomputable section
namespace Crossings.SoCG.InterfaceExample
open Set Filter Real Metric MovingProfileGeometry MovingProfileCoordinates
open scoped InnerProductSpace Topology
open Secant (Site)

theorem point_dist_sq {m : ℕ} (x y : ℝ) (u v : Site (m+1)) :
    ‖point x u-point y v‖^2 = (x-y)^2+4*‖u-v‖^2+‖x • u-y • v‖^2+
      (u 0*‖u‖^2-v 0*‖v‖^2)^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change (‖x-y‖^2 + (‖(2:ℝ) • u-(2:ℝ) • v‖^2+‖x • u-y • v‖^2))+
    ‖u 0*‖u‖^2-v 0*‖v‖^2‖^2=_
  rw [← smul_sub,norm_smul]
  simp only [Real.norm_eq_abs,sq_abs,mul_pow]
  ring

private theorem pole_dist_le {m : ℕ} {x s : ℝ} {u : Site (m+1)}
    (leaf : x^2+‖u‖^2=1) (sg : s^2=1) (near : 0 ≤ s*x) :
    ‖point x u-pole m s‖^2 ≤ 7*‖u‖^2 := by
  obtain ⟨l,h⟩ := coord_bound leaf
  have small : (u 0)^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+u 0) (by linarith : 0 ≤ 1-u 0)]
  have nq : ‖u‖^2 ≤ 1 := by nlinarith [sq_nonneg x]
  have nx : x^2 ≤ 1 := by nlinarith [sq_nonneg ‖u‖]
  have hsx : (s*x)^2 ≤ s*x := by
    have a : (s*x)^2≤1 := by rw [mul_pow,sg,one_mul]; exact nx
    have b : s*x≤1 := by nlinarith [sq_nonneg (s*x-1)]
    nlinarith [mul_nonneg near (by linarith : 0≤1-s*x)]
  have delta : (x-s)^2 ≤ ‖u‖^2 := by rw [mul_pow,sg,one_mul] at hsx; nlinarith
  have e : (u 0)^2*(‖u‖^2)^2 ≤ ‖u‖^2 := by
    calc
      _ ≤ 1 * (‖u‖^2)^2 := mul_le_mul_of_nonneg_right small (sq_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg ‖u‖) (by linarith : 0≤1-‖u‖^2)]
  rw [pole,point_dist_sq]
  simp only [sub_zero, norm_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero, smul_zero, norm_smul, Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right nx (sq_nonneg ‖u‖)]

private theorem extra_scalar {q a x : ℝ} (leaf : x^2+q=1) (hq : 0≤q) (ha : 0≤a) (haq : a^2≤q) :
    x^2+4*(q-2*a+1)+x^2*q+(a*q-1)^2 ≤ 14*(1-a^2) := by
  have q1 : q≤1 := by nlinarith [sq_nonneg x]
  have a1 : a≤1 := by nlinarith [sq_nonneg (a-1)]
  have a2a : a^2≤a := by nlinarith [mul_nonneg ha (by linarith : 0≤1-a)]
  have aq0 := mul_nonneg ha hq
  have aq1 : a*q≤1 := by nlinarith [mul_le_mul_of_nonneg_left q1 ha]
  have sq1 : (a*q-1)^2≤1-a*q := by nlinarith [mul_nonneg aq0 (by linarith : 0≤1-a*q)]
  have diff : 1-a*q ≤ 2*(1-a^2) := by nlinarith [mul_le_mul_of_nonneg_right a1 (by linarith : 0≤1-q)]
  have bound := mul_le_mul_of_nonneg_left q1 (sq_nonneg x)
  nlinarith

theorem extra_dist_le {m : ℕ} {x s : ℝ} {u : Site (m+1)}
    (leaf : x^2+‖u‖^2=1) (hs : s=1 ∨ s= -1) (near : 0≤s*u 0) :
    ‖point x u-point 0 (s • unit m)‖^2 ≤ 14*(1-(u 0)^2) := by
  have a0 := PiLp.norm_apply_le u (0:Fin (m+1))
  have a2 : (u 0)^2≤‖u‖^2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr a0
    simpa [Real.norm_eq_abs] using h
  have sgn : s^2=1 := by rcases hs with rfl|rfl <;> norm_num
  have un : ‖s • unit m‖=1 := by rcases hs with rfl|rfl <;> simp [unit_norm]
  have ua : (s • unit m) 0 = s := by simp [unit_coord]
  have dx : ‖u-s • unit m‖^2 = ‖u‖^2-2*(s*(u 0))+1 := by
    rw [norm_sub_sq_real,un,real_inner_smul_right,unit,EuclideanSpace.inner_single_right]
    simp
  have eb := extra_scalar leaf (sq_nonneg _) near (by rw [mul_pow,sgn,one_mul]; exact a2)
  rw [point_dist_sq,dx,un,ua]
  simp only [sub_zero,zero_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,one_pow,mul_one]
  rcases hs with rfl|rfl <;> simp at eb ⊢ <;> nlinarith

def phase (m : ℕ) : Ambient m →L[ℝ] ℝ :=
  (first (Site (m+1)) (Site (m+1))).comp ((ContinuousLinearMap.fst ℝ (Base m) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Base m) ℝ).toContinuousLinearMap)

def coords (m : ℕ) : Ambient m →L[ℝ] Site (m+1) :=
  (param (Site (m+1)) (Site (m+1))).comp ((ContinuousLinearMap.fst ℝ (Base m) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Base m) ℝ).toContinuousLinearMap)

@[simp] theorem phase_point {m : ℕ} (x : ℝ) (u : Site (m+1)) : phase m (point x u)=x := rfl
@[simp] theorem coords_point {m : ℕ} (x : ℝ) (u : Site (m+1)) : coords m (point x u)=u := param_site _ _ _

theorem pole_ambient_growth {m : ℕ} {s t : ℝ} {p : imageG m}
    (hs : s^2=1) (ht : t∈Set.Icc (-2:ℝ) 2) (ep : p.val=pole m s) :
    ∀ᶠ q : imageG m in 𝓝 p,
      (1/4:ℝ)*‖q.val-p.val‖^2 ≤ dist q.val (axis m t)^2 - dist p.val (axis m t)^2 := by
  have a : Continuous (fun q : imageG m => ‖coords m q.val‖) :=
    ((coords m).continuous.comp continuous_subtype_val).norm
  have b : Continuous (fun q : imageG m => s*(phase m q.val)) :=
    continuous_const.mul ((phase m).continuous.comp continuous_subtype_val)
  have hp : ‖coords m p.val‖ < 1/4 := by simp [ep,pole]
  have hx : 0<s*(phase m p.val) := by simp [ep,pole]; nlinarith
  have eqp := (mem_sphere.mp (pole_contact m hs t).2)
  filter_upwards [a.continuousAt.eventually_lt continuousAt_const hp,continuousAt_const.eventually_lt b.continuousAt hx] with q hq hqx
  obtain ⟨x,u,leaf,qu⟩ := q.property
  rw [← qu,coords_point] at hq
  rw [← qu,phase_point] at hqx
  rw [← qu,ep,eqp,radius_sq]
  linarith only [pole_growth leaf ht hq.le, pole_dist_le leaf hs hqx.le, sq_nonneg ‖u‖]

theorem extra_ambient_growth {m : ℕ} {s : ℝ} {p : imageG m} (hs : s=1 ∨ s= -1)
    (ep : p.val=point 0 (s • unit m)) :
    ∀ᶠ q : imageG m in 𝓝 p,
      (1/28:ℝ)*‖q.val-p.val‖^2 ≤ dist q.val (axis m (2*s))^2 - dist p.val (axis m (2*s))^2 := by
  have a : Continuous (fun q : imageG m => (phase m q.val)^2) :=
    ((phase m).continuous.comp continuous_subtype_val).pow 2
  let c := EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (m+1))
  have b : Continuous (fun q : imageG m => s*(coords m q.val) 0) :=
    continuous_const.mul (c.continuous.comp ((coords m).continuous.comp continuous_subtype_val))
  have hx : (phase m p.val)^2 < 1/2 := by simp [ep]
  have hs' : 0<s*(coords m p.val) 0 := by rcases hs with rfl|rfl <;> simp [ep,unit_coord]
  have hpt : point 0 (s • unit m) ∈ sphere (axis m (2*s)) (radius (2*s)) := by
    have un : ‖s • unit m‖=1 := by rcases hs with rfl|rfl <;> simp [unit_norm]
    have leaf : (0:ℝ)^2+‖s • unit m‖^2=1 := by simp [un]
    rcases hs with rfl|rfl
    · simpa only [mul_one] using (plus_contact_iff leaf).2 (.inr (by simp [unit_coord]))
    · simpa only [mul_neg_one] using (minus_contact_iff leaf).2 (.inr (by simp [unit_coord]))
  filter_upwards [a.continuousAt.eventually_lt continuousAt_const hx,continuousAt_const.eventually_lt b.continuousAt hs'] with q hq hqx
  obtain ⟨x,u,leaf,qu⟩ := q.property
  rw [← qu,phase_point] at hq
  rw [← qu,coords_point] at hqx
  rw [← qu,ep,mem_sphere.mp hpt,radius_sq]
  have hdist := extra_dist_le leaf hs hqx.le
  obtain ⟨hp,hm⟩ := extra_growth leaf hq.le
  rcases hs with rfl|rfl <;> norm_num at hdist hp hm ⊢ <;> linarith only [hp,hm,hdist]

end Crossings.SoCG.InterfaceExample
