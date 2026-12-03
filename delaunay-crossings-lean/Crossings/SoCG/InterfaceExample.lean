-- A surface exhibiting a change of contacts.
import Crossings.MovingProfileGeometry
import Crossings.MovingProfileAtlas
import Crossings.MovingProfileUniqueness
import Crossings.MovingProfileCoordinates

noncomputable section
open Set Metric Real Crossings.MovingProfileGeometry
open Crossings.Secant (Site)
open scoped InnerProductSpace
namespace Crossings.SoCG.InterfaceExample

abbrev Ambient (m : ℕ) := WithLp 2 (Space (Site (m+1)) (Site (m+1)) × ℝ)

def point {m : ℕ} (x : ℝ) (u : Site (m+1)) : Ambient m :=
  WithLp.toLp 2 (site (ContinuousLinearMap.id ℝ _) x u, u 0 * ‖u‖^2)

def axis (m : ℕ) (t : ℝ) : Ambient m := WithLp.toLp 2 (0, t)

def imageG (m : ℕ) : Set (Ambient m) :=
  {p | ∃ (x : ℝ) (u : Site (m+1)), x^2+‖u‖^2=1 ∧ point x u = p}

def bracket (x a t : ℝ) := 3 + x^2 + a^2*(1-x^2) - 2*t*a

theorem physical_power {m : ℕ} {x : ℝ} {u : Site (m+1)} (h : x^2+‖u‖^2=1) (t : ℝ) :
    dist (point x u) (axis m t)^2 - (1+t^2) = ‖u‖^2 * bracket x (u 0) t := by
  have hsub : dist (point x u) (axis m t)^2 =
      ‖site (ContinuousLinearMap.id ℝ _) x u‖^2 + (u 0 * ‖u‖^2 - t)^2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    change ⟪site (ContinuousLinearMap.id ℝ _) x u - 0, site (ContinuousLinearMap.id ℝ _) x u - 0⟫_ℝ +
      (u 0 * ‖u‖^2 - t)*(u 0 * ‖u‖^2 - t) = _
    simp [pow_two]
  rw [hsub, site_sq]
  simp only [ContinuousLinearMap.id_apply]
  have h' : ‖u‖^2=1-x^2 := by linarith
  unfold bracket
  rw [h']
  ring

theorem coord_bound {m : ℕ} {x : ℝ} {u : Site (m+1)} (h : x^2+‖u‖^2=1) :
    -1 ≤ u 0 ∧ u 0 ≤ 1 := by
  have h0 := PiLp.norm_apply_le u (0 : Fin (m+1))
  rw [Real.norm_eq_abs] at h0
  exact abs_le.mp (h0.trans (by nlinarith [sq_nonneg x, norm_nonneg u]))

theorem plus_factor (x a : ℝ) :
    bracket x a 2 = (1-a)*(3-a) + x^2*(1-a^2) := by unfold bracket; ring

theorem minus_factor (x a : ℝ) : bracket x a (-2) = bracket x (-a) 2 := by unfold bracket; ring

private theorem bracket_plus (x : ℝ) {a : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) :
    0 ≤ bracket x a 2 ∧ (bracket x a 2 = 0 ↔ a=1) := by
  have second : 0 ≤ x^2*(1-a^2) := mul_nonneg (sq_nonneg x) (by nlinarith [mul_nonneg (by linarith [ha.1] : 0 ≤ 1+a) (by linarith [ha.2] : 0 ≤ 1-a)])
  have hfirst : 0 ≤ (1-a)*(3-a) := mul_nonneg (by linarith [ha.2]) (by linarith [ha.2])
  rw [plus_factor]
  constructor
  · linarith
  constructor
  · intro h
    have : (1-a)*(3-a)=0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith [ha.2]
  · rintro rfl
    ring

theorem bracket_mid (x a t : ℝ) :
    bracket x a t = (2+t)/4*bracket x a 2 + (2-t)/4*bracket x a (-2) := by unfold bracket; ring

theorem bracket_nonneg (x : ℝ) {a t : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) (ht : -2 ≤ t ∧ t ≤ 2) :
    0 ≤ bracket x a t := by
  have hm := (bracket_plus x (a := -a) ⟨by linarith [ha.2],by linarith [ha.1]⟩).1
  rw [bracket_mid, minus_factor]
  exact add_nonneg (mul_nonneg (by linarith [ht.1]) (bracket_plus x ha).1) (mul_nonneg (by linarith [ht.2]) hm)

theorem bracket_mid_pos (x : ℝ) {a t : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) (ht : -2 < t ∧ t < 2) :
    0 < bracket x a t := by
  have hp := bracket_plus x ha
  have hm := bracket_plus x (a := -a) ⟨by linarith [ha.2],by linarith [ha.1]⟩
  rw [bracket_mid, minus_factor]
  rcases eq_or_ne a 1 with rfl | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.1]) hp.1)
      (mul_pos (by linarith [ht.2]) (lt_of_le_of_ne hm.1 (fun h => by exact (by norm_num : - (1:ℝ) ≠ 1) (hm.2.mp h.symm))))
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [ht.1]) (lt_of_le_of_ne hp.1 (fun e => h (hp.2.mp e.symm))))
      (mul_nonneg (by linarith [ht.2]) hm.1)

def radius (t : ℝ) := √(1+t^2)

theorem radius_sq (t : ℝ) : (radius t)^2=1+t^2 := sq_sqrt (by positivity)

theorem sphere_iff {m : ℕ} {x : ℝ} {u : Site (m+1)} (h : x^2+‖u‖^2=1) (t : ℝ) :
    point x u ∈ sphere (axis m t) (radius t) ↔ ‖u‖^2*bracket x (u 0) t = 0 := by
  rw [mem_sphere, ← physical_power h t, ← radius_sq]
  have h0 : 0 ≤ radius t := sqrt_nonneg _
  constructor
  · intro a; rw [a]; ring
  · intro a; nlinarith [dist_nonneg (x:=point x u) (y:=axis m t)]

theorem mid_contact_iff {m : ℕ} {x : ℝ} {u : Site (m+1)} (h : x^2+‖u‖^2=1)
    {t : ℝ} (ht : -2 < t ∧ t < 2) :
    point x u ∈ sphere (axis m t) (radius t) ↔ u=0 := by
  rw [sphere_iff h, mul_eq_zero]
  simp [ne_of_gt (bracket_mid_pos x (coord_bound h) ht)]

theorem plus_contact_iff {m : ℕ} {x : ℝ} {u : Site (m+1)} (h : x^2+‖u‖^2=1) :
    point x u ∈ sphere (axis m 2) (radius 2) ↔ u=0 ∨ u 0=1 := by
  rw [sphere_iff h, mul_eq_zero, (bracket_plus x (coord_bound h)).2]; simp

theorem minus_contact_iff {m : ℕ} {x : ℝ} {u : Site (m+1)} (h : x^2+‖u‖^2=1) :
    point x u ∈ sphere (axis m (-2)) (radius (-2)) ↔ u=0 ∨ u 0= -1 := by
  obtain ⟨lo, hi⟩ := coord_bound h
  rw [sphere_iff h, mul_eq_zero, minus_factor, (bracket_plus x (a := -(u 0)) ⟨by linarith,by linarith⟩).2]
  simp [neg_eq_iff_eq_neg]

def unit (m : ℕ) : Site (m+1) := EuclideanSpace.single 0 1

theorem unit_norm (m : ℕ) : ‖unit m‖=1 := by simp [unit]
theorem unit_coord (m : ℕ) : unit m 0=1 := by simp [unit]

theorem unit_rigidity {m : ℕ} {x : ℝ} {u : Site (m+1)} (h : x^2+‖u‖^2=1) (hu : u 0=1) :
    x=0 ∧ u=unit m := by
  have hd : ‖u-unit m‖^2 = ‖u‖^2-1 := by
    rw [norm_sub_sq_real, unit_norm]
    simp [unit, EuclideanSpace.inner_single_right, hu]
    ring
  have hz : ‖u-unit m‖=0 := by nlinarith [sq_nonneg x, sq_nonneg ‖u-unit m‖]
  exact ⟨by nlinarith [sq_nonneg x], sub_eq_zero.mp (norm_eq_zero.mp hz)⟩

theorem empty_iff {m : ℕ} (t : ℝ) :
    Disjoint (imageG m) (ball (axis m t) (radius t)) ↔ -2 ≤ t ∧ t ≤ 2 := by
  rw [Set.disjoint_left]
  constructor
  · intro hem
    have on (u : Site (m+1)) (hu : ‖u‖=1) :
        0 ≤ bracket 0 (u 0) t := by
      have leaf : (0:ℝ)^2+‖u‖^2=1 := by rw [hu]; norm_num
      have ds : radius t ≤ dist (point 0 u) (axis m t) := le_of_not_gt (fun e => hem (a:=point 0 u) ⟨0,u,leaf,rfl⟩ (mem_ball.mpr e))
      change radius t ≤ dist (point 0 u) (axis m t) at ds
      have d2 := (sq_le_sq₀ (sqrt_nonneg (1+t^2)) dist_nonneg).mpr ds
      change (radius t)^2 ≤ _ at d2
      rw [radius_sq] at d2
      have hp := physical_power leaf t
      rw [hu] at hp
      nlinarith
    have ep := on (unit m) (unit_norm m)
    have em := on (-unit m) (by simp [unit_norm])
    simp [bracket, unit_coord] at ep em
    constructor <;> linarith
  · rintro ht p ⟨x,u,h,rfl⟩
    rw [mem_ball, not_lt]
    have hpow := physical_power h t
    have hg := mul_nonneg (sq_nonneg ‖u‖) (bracket_nonneg x (coord_bound h) ht)
    have hr := radius_sq t
    have hd := dist_nonneg (x:=point x u) (y:=axis m t)
    nlinarith

abbrev Base (m : ℕ) := Space (Site (m+1)) (Site (m+1))

def horiz {m : ℕ} (z : Base m) : Ambient m := WithLp.toLp 2 (z, 0)
def pole (m : ℕ) (s : ℝ) : Ambient m := point s (0 : Site (m+1))

theorem pole_neg (m : ℕ) : pole m (-1) = -(pole m 1) := by
  apply WithLp.ofLp_injective
  ext1
  · change block (-1:ℝ) ((2:ℝ) • (0:Site (m+1))) ((-1:ℝ) • (ContinuousLinearMap.id ℝ _) 0) = -site (ContinuousLinearMap.id ℝ _) 1 (0:Site (m+1))
    simp [site, block]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp
  · simp [pole, point]

theorem mean_poles (m : ℕ) :
    (0:Ambient m) = (1/2:ℝ) • pole m 1 + (1/2:ℝ) • pole m (-1) := by
  rw [pole_neg, smul_neg, add_neg_cancel]

theorem pole_contact (m : ℕ) {s : ℝ} (hs : s^2=1) (t : ℝ) :
    pole m s ∈ imageG m ∩ sphere (axis m t) (radius t) := by
  have h : s^2 + ‖(0:Site (m+1))‖^2=1 := by simpa using hs
  exact ⟨⟨s,0,h,rfl⟩,(sphere_iff h t).mpr (by simp)⟩

theorem supporting_axis_iff (m : ℕ) (t : ℝ) :
    ((0:Ambient m), axis m t, radius t) ∈ SupportFamily.family (imageG m) univ ↔ -2 ≤ t ∧ t ≤ 2 := by
  constructor
  · intro hb; exact (empty_iff t).mp hb.2.2.1
  · intro ht
    refine ⟨Set.mem_univ _,sqrt_nonneg _,(empty_iff t).mpr ht,?_⟩
    rw [mean_poles m]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (pole_contact m (s:=1) (by norm_num) t))
      (subset_convexHull ℝ _ (pole_contact m (s:=-1) (by norm_num) t))
      (by norm_num) (by norm_num) (by norm_num)

theorem second_contact_half {m : ℕ} {s : ℝ} (hs : s=1 ∨ s= -1) :
    ∀ q ∈ segment ℝ (0:Ambient m) (point 0 (s • unit m)),
      (q,axis m (2*s), radius (2*s)) ∈ SupportFamily.family (imageG m) univ := by
  intro q hq
  have h : -2 ≤ 2*s ∧ 2*s ≤ 2 := by rcases hs with rfl|rfl <;> norm_num
  have h0 := (supporting_axis_iff m _).mpr h
  refine ⟨Set.mem_univ _,h0.2.1,h0.2.2.1,?_⟩
  apply (convex_convexHull ℝ _).segment_subset h0.2.2.2 _ hq
  apply subset_convexHull
  have hn : ‖s • unit m‖=1 := by rcases hs with rfl|rfl <;> simp [unit_norm]
  have leaf : (0:ℝ)^2+‖s • unit m‖^2=1 := by rw [hn]; norm_num
  refine ⟨⟨0,_,leaf,rfl⟩,?_⟩
  rcases hs with rfl|rfl
  · simpa only [mul_one] using (plus_contact_iff leaf).2 (.inr (by simp [unit_coord]))
  · simpa only [mul_neg_one] using (minus_contact_iff leaf).2 (.inr (by simp [unit_coord]))

open MovingProfileCoordinates MovingProfileSpan MovingProfileTangents MovingProfilePower
open Filter
open scoped Topology

def graph {m : ℕ} (y : Base m) : Ambient m :=
  let u := param (Site (m+1)) (Site (m+1)) y
  WithLp.toLp 2 (y, u 0 * ‖u‖^2)

@[simp] theorem graph_site {m : ℕ} (x : ℝ) (u : Site (m+1)) :
    graph (site (ContinuousLinearMap.id ℝ _) x u) = point x u := by simp [graph,point]

theorem graph_path {m : ℕ} {s : ℝ} {f : ℝ → Base m} {w : Base m}
    (hf : HasDerivAt f w 0) (h0 : f 0 = site (ContinuousLinearMap.id ℝ _) s (0:Site (m+1))) :
    HasDerivAt (fun t => graph (f t)) (horiz w) 0 := by
  let P := param (Site (m+1)) (Site (m+1))
  have d := P.hasFDerivAt.comp_hasDerivAt 0 hf
  have ep := (EuclideanSpace.proj (ι:=Fin (m+1)) (𝕜:=ℝ) (0:Fin (m+1))).hasFDerivAt.comp_hasDerivAt 0 d
  have z : P (f 0)=0 := by simp [h0,P]
  have dg := ep.mul d.norm_sq
  have d0 : HasDerivAt (fun t => P (f t) 0 * ‖P (f t)‖^2) 0 0 := by
    simpa [z,Function.comp_def,Pi.mul_def] using dg
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (Base m) ℝ).symm
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hf.prodMk d0)

private theorem graph_normal {m : ℕ} {s : ℝ} {w : Base m} {c : Ambient m} {R : ℝ}
    (pr : Probe (surface 0 (ContinuousLinearMap.id ℝ (Site (m+1))))
      (site (ContinuousLinearMap.id ℝ _) s (0:Site (m+1))) w)
    (empty : Disjoint (imageG m) (ball c R)) (hit : pole m s ∈ sphere c R) :
    ⟪pole m s-c,horiz w⟫_ℝ=0 := by
  obtain ⟨f,fp,df,on⟩ := pr
  let g : ℝ→ Ambient m := fun t => graph (f t)
  have gp : g 0=pole m s := by simp [g,fp,pole]
  have der : HasDerivAt g (horiz w) 0 := graph_path df fp
  have h : IsLocalMin (fun t => ‖g t-c‖^2) 0 := by
    filter_upwards [on] with t ht
    obtain ⟨x,u,leaf,hu⟩ := ht
    have mem : g t ∈ imageG m := by
      refine ⟨x,u,?_,?_⟩
      · simp [level] at leaf; linarith
      · simp [g,← hu]
    have rg : dist (g 0) c=R := gp ▸ mem_sphere.mp hit
    have ge : R≤dist (g t) c := le_of_not_gt (fun bad => disjoint_left.mp empty mem (mem_ball.mpr bad))
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by simpa only [dist_eq_norm] using rg.le.trans ge)
  have v := h.hasDerivAt_eq_zero (der.sub_const c).norm_sq
  rw [gp] at v
  linarith

theorem centres {m : ℕ} {c : Ambient m} {R : ℝ}
    (hc : ((0:Ambient m),c,R)∈SupportFamily.family (imageG m) univ) :
    ∃ t ∈ Set.Icc (-2:ℝ) 2, c=axis m t ∧ R=radius t := by
  let U := Site (m+1)
  let P := ContinuousLinearMap.id ℝ U
  have hzero := (supporting_axis_iff m 0).mpr (by norm_num)
  have hp0 := pole_contact m (s:=1) (by norm_num) 0
  have hm0 := pole_contact m (s:=-1) (by norm_num) 0
  obtain ⟨hpc,hmc⟩ := MovingProfileSupport.shared (mean_poles m) hzero hc hp0 hm0
  let W := (innerSL ℝ c.ofLp.1).ker
  have K {w : Base m} {s : ℝ}
      (pr : Probe (surface 0 P) (site P s (0:U)) w)
      (hp : pole m s ∈ sphere (axis m 0) (radius 0)) (hc' : pole m s ∈ sphere c R) : w ∈ W := by
    have v := graph_normal pr hzero.2.2.1 hp
    have u := graph_normal pr hc.2.2.1 hc'
    rw [inner_sub_left] at v u
    change ⟪c.ofLp.1,w⟫_ℝ=0
    have ht : ⟪c,horiz w⟫_ℝ=⟪c.ofLp.1,w⟫_ℝ := by
      change ⟪c.ofLp.1,w⟫_ℝ + 0*c.ofLp.2=_
      rw [zero_mul,add_zero]
    have hz : axis m 0 = 0 := rfl
    change ⟪pole m s,horiz w⟫_ℝ-⟪axis m 0,horiz w⟫_ℝ=0 at v
    change ⟪pole m s,horiz w⟫_ℝ-⟪c,horiz w⟫_ℝ=0 at u
    rw [hz,inner_zero_left,sub_zero] at v
    linarith
  have ch : site P 1 (0:U)-site P (-1) (0:U) ∈ W := by
    have e : dist (pole m 1) c = dist (pole m (-1)) c := (mem_sphere.mp hpc).trans (mem_sphere.mp hmc).symm
    rw [pole_neg] at e
    have e2 := congrArg (fun z : ℝ => z^2) e
    simp only [dist_eq_norm,norm_sub_sq_real,norm_neg,inner_neg_left] at e2
    have hp : ⟪c,pole m 1⟫_ℝ=0 := by rw [real_inner_comm]; linarith
    have hm : ⟪c,pole m (-1)⟫_ℝ=0 := by rw [pole_neg,inner_neg_right,hp,neg_zero]
    have hx (s : ℝ) : ⟪c,pole m s⟫_ℝ=⟪c.ofLp.1,site P s (0:U)⟫_ℝ := by
      change ⟪c.ofLp.1,site P s (0:U)⟫_ℝ + ((0:U) 0*‖(0:U)‖^2)*c.ofLp.2=_
      rw [norm_zero]; ring
    change ⟪c.ofLp.1,site P 1 0-site P (-1) 0⟫_ℝ=0
    rw [inner_sub_right,← hx,← hx,hp,hm,sub_zero]
  have allW : W=⊤ := MovingProfileSpan.span P (fun x => ⟨x,rfl⟩) (by norm_num) (0:U) W ch (fun v => by
    have hpos : 0<level 0 (‖(0:U)‖^2) := by simp [level]
    obtain ⟨b,up,dn⟩ := probes P 0 (0:U) v hpos
    simp [level] at up dn
    exact ⟨b,K up hp0.2 hpc,K dn hm0.2 hmc⟩)
  have self : c.ofLp.1 ∈ W := allW ▸ Submodule.mem_top
  have bc : c.ofLp.1=0 := inner_self_eq_zero.mp self
  have he : c=axis m c.ofLp.2 := by
    apply WithLp.ofLp_injective
    exact Prod.ext bc rfl
  have hs := (pole_contact m (s:=1) (by norm_num) c.ofLp.2).2
  have re : R=radius c.ofLp.2 := (mem_sphere.mp hpc).symm.trans (by simpa only [← he] using mem_sphere.mp hs)
  have h' := hc
  rw [re] at h'
  have ha : ((0:Ambient m),axis m c.ofLp.2,radius c.ofLp.2)∈SupportFamily.family (imageG m) univ :=
    he ▸ h'
  exact ⟨_,(supporting_axis_iff m _).mp ha,he,re⟩

theorem pole_growth {m : ℕ} {x t : ℝ} {u : Site (m+1)}
    (leaf : x^2+‖u‖^2=1) (ht : t ∈ Set.Icc (-2:ℝ) 2)
    (near : ‖u‖ ≤ 1/4) :
    2*‖u‖^2 ≤ dist (point x u) (axis m t)^2-(1+t^2) := by
  rw [physical_power leaf t, mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ha := PiLp.norm_apply_le u (0:Fin (m+1))
  rw [Real.norm_eq_abs] at ha
  have ha' : |u 0| ≤ 1/4 := ha.trans near
  have ht' : |t| ≤ 2 := abs_le.mpr ht
  have hp : t*(u 0) ≤ 2*(1/4:ℝ) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ht' ha' (abs_nonneg _) (by norm_num))
  have hv : 0 ≤ (u 0)^2*(1-x^2) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg ‖u‖])
  unfold bracket
  linarith [sq_nonneg x]

theorem extra_growth {m : ℕ} {x : ℝ} {u : Site (m+1)}
    (leaf : x^2+‖u‖^2=1) (near : x^2 ≤ 1/2) :
    (1-(u 0)^2)/2 ≤ dist (point x u) (axis m 2)^2-(1+2^2) ∧
    (1-(u 0)^2)/2 ≤ dist (point x u) (axis m (-2))^2-(1+(-2)^2) := by
  obtain ⟨hl,hu⟩ := coord_bound leaf
  have aux (a : ℝ) (hlo : -1 ≤ a) (hhi : a ≤ 1) :
      (1-a^2)/2 ≤ ‖u‖^2*bracket x a 2 := by
    have hn : 0 ≤ 1-a^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+a) (by linarith : 0 ≤ 1-a)]
    have b : 1-a^2 ≤ bracket x a 2 := by rw [plus_factor]; nlinarith [sq_nonneg (1-a),mul_nonneg (sq_nonneg x) hn]
    have q : 1/2 ≤ ‖u‖^2 := by linarith
    nlinarith [mul_le_mul q b hn (sq_nonneg ‖u‖)]
  rw [physical_power leaf, physical_power leaf, minus_factor]
  constructor
  · exact aux _ hl hu
  · simpa using aux (-(u 0)) (by linarith) (by linarith)

theorem extra_transverse {m : ℕ} {s : ℝ} (hs : s=1 ∨ s= -1) :
    HasDerivAt (fun t => dist (point 0 (s • unit m)) (axis m t)^2 - (1+t^2)) (-2*s) (2*s) ∧ -2*s ≠ 0 := by
  have h : ‖s • unit m‖=1 := by rcases hs with rfl|rfl <;> simp [unit_norm]
  have leaf : (0:ℝ)^2+‖s • unit m‖^2=1 := by rw [h]; norm_num
  have eqn : (fun t => dist (point 0 (s • unit m)) (axis m t)^2-(1+t^2)) =
      (fun t => (3+s^2) + (-2*s)*t) := by
    funext t
    rw [physical_power leaf, h]
    simp [bracket,unit_coord]
    ring
  rw [eqn]
  constructor
  · simpa using ((hasDerivAt_id' (2*s)).const_mul (-2*s)).const_add (3+s^2)
  · rcases hs with rfl|rfl <;> norm_num

end Crossings.SoCG.InterfaceExample
