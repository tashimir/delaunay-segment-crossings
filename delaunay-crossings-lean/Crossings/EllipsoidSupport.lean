-- The supporting sphere of an ellipsoid with one strictly shortest axis.
import Crossings.SupportFamily
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section

namespace Crossings.EllipsoidSupport

open Set Metric Filter
open Crossings.SupportFamily Crossings.SupportSlopes Crossings.SphereSupport
open scoped InnerProductSpace Topology

abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))
variable {k : ℕ}

def level (a : Fin (k+1) → ℝ) (p : Space k) : ℝ :=
  ∑ i, (p i / a i)^2

def boundary (a : Fin (k+1) → ℝ) : Set (Space k) := {p | level a p = 1}

def solid (a : Fin (k+1) → ℝ) : Set (Space k) := {p | level a p ≤ 1}

def coeff (a : Fin (k+1) → ℝ) (i : Fin k) : ℝ := 1 - (a 0)^2/(a i.succ)^2

def horizontalLevel (a : Fin (k+1) → ℝ) (p : Space k) : ℝ :=
  ∑ i : Fin k, (p i.succ/a i.succ)^2

def halfWidth (a : Fin (k+1) → ℝ) (p : Space k) : ℝ :=
  a 0 * Real.sqrt (1 - horizontalLevel a p)

def point (q : Space k) (z : ℝ) : Space k :=
  WithLp.toLp 2 (Fin.cons z (fun i => q i.succ))

@[simp] theorem point_zero (q : Space k) (z : ℝ) : point q z 0 = z := by simp [point]
@[simp] theorem point_succ (q : Space k) (z : ℝ) (i : Fin k) :
    point q z i.succ = q i.succ := by simp [point]

theorem coeff_pos {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) (i : Fin k) : 0 < coeff a i := by
  unfold coeff
  exact sub_pos.mpr ((div_lt_one₀ (sq_pos_of_pos (ha _))).mpr
    ((sq_lt_sq₀ (ha _).le (ha _).le).mpr (hshort i)))

theorem level_split (a : Fin (k+1) → ℝ) (p : Space k) :
    level a p = (p 0/a 0)^2 + horizontalLevel a p := Fin.sum_univ_succ _

theorem width_properties {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) {q : Space k}
    (hq : level a q < 1) : |q 0| < halfWidth a q ∧
      (halfWidth a q/a 0)^2 = 1-horizontalLevel a q := by
  rw [level_split] at hq
  have h : 0 < 1-horizontalLevel a q := by linarith [sq_nonneg (q 0/a 0)]
  have hw : 0 < halfWidth a q := mul_pos (ha _) (Real.sqrt_pos.2 h)
  have hs : (halfWidth a q / a 0)^2 = 1-horizontalLevel a q := by
    simp [halfWidth, (ha 0).ne', Real.sq_sqrt h.le]
  refine ⟨?_,hs⟩
  have hsq : (q 0)^2 < (halfWidth a q)^2 := by
    have lt : (q 0/a 0)^2 < (halfWidth a q/a 0)^2 := by linarith
    simpa only [div_pow, div_lt_div_iff_of_pos_right (sq_pos_of_pos (ha 0))] using lt
  rw [← abs_of_pos hw]
  exact sq_lt_sq.mp hsq

theorem endpoints_mem {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) {q : Space k}
    (hq : level a q < 1) :
    point q (-halfWidth a q) ∈ boundary a ∧ point q (halfWidth a q) ∈ boundary a := by
  have eqn := (width_properties ha hq).2
  constructor <;> change level a _ = 1 <;> rw [level_split] <;>
    simp only [horizontalLevel,point_succ,point_zero,neg_div,neg_sq] at * <;> linarith

def envelope (a : Fin (k+1) → ℝ) (q : Space k) : ℝ :=
  (a 0)^2 + ∑ i : Fin k, coeff a i * (q i.succ)^2

theorem height_eq_envelope {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) {p : Space k}
    (hp : p ∈ boundary a) : height p = envelope a p := by
  change level a p = 1 at hp
  rw [level_split] at hp
  have h0 : (a 0)^2 * (p 0/a 0)^2 = (p 0)^2 := by field_simp [(ha 0).ne']
  have sumid : (∑ i : Fin k, (p i.succ)^2) =
      (a 0)^2 * horizontalLevel a p + ∑ i : Fin k, coeff a i * (p i.succ)^2 := by
    unfold horizontalLevel coeff
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(ha i.succ).ne']
    ring
  rw [height, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, envelope, sumid]
  nlinarith [congrArg (fun z : ℝ => (a 0)^2*z) hp]

def plane (a : Fin (k+1) → ℝ) (q : Space k) : Plane (Space k) :=
  ⟨WithLp.toLp 2 (Fin.cons 0 (fun i => 2*coeff a i*q i.succ)),
    (a 0)^2 - ∑ i : Fin k, coeff a i*(q i.succ)^2⟩

theorem envelope_gap (a : Fin (k+1) → ℝ) (q p : Space k) :
    envelope a p - (plane a q).eval p = ∑ i : Fin k, coeff a i*(p i.succ-q i.succ)^2 := by
  simp only [envelope,plane,Plane.eval,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add]
  have hsum :
      (∑ i : Fin k, coeff a i * (p i.succ)^2) -
      (∑ i : Fin k, 2 * coeff a i * q i.succ * p i.succ) +
      (∑ i : Fin k, coeff a i * (q i.succ)^2) =
      ∑ i : Fin k, coeff a i*(p i.succ-q i.succ)^2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  linarith

theorem open_chord {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i) {q : Space k}
    (hq : level a q < 1) :
    q ∈ openSegment ℝ (point q (-halfWidth a q)) (point q (halfWidth a q)) := by
  let b := halfWidth a q
  have h : |q 0| < b := (width_properties ha hq).1
  have hb : 0 < b := (abs_nonneg _).trans_lt h
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  refine ⟨(b-q 0)/(2*b),(b+q 0)/(2*b),div_pos (by linarith) (by positivity),
    div_pos (by linarith) (by positivity),?_,?_⟩
  · field_simp [hb.ne']
    ring
  · ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (b-q 0)/(2*b) * (-b) + (b+q 0)/(2*b) * b = q 0
      field_simp [hb.ne']
      ring
    · change (b-q 0)/(2*b) * q j.succ + (b+q 0)/(2*b) * q j.succ = q j.succ
      field_simp [hb.ne']
      ring

theorem plane_support {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) (q : Space k) :
    IsSupport (boundary a) height (plane a q) := by
  intro p hp
  rw [height_eq_envelope ha hp]
  apply sub_nonneg.mp
  rw [envelope_gap]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (coeff_pos ha hshort i).le (sq_nonneg _)

theorem contact_iff_horizontal {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) (q : Space k) {p : Space k} (hp : p ∈ boundary a) :
    (plane a q).eval p = height p ↔ ∀ i : Fin k, p i.succ = q i.succ := by
  rw [height_eq_envelope ha hp, eq_comm, ← sub_eq_zero, envelope_gap]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (coeff_pos ha hshort i).le (sq_nonneg _))]
  simp [sub_eq_zero, fun i => (coeff_pos ha hshort i).ne']

theorem query_cell {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) {q : Space k} (hq : level a q < 1) :
    q ∈ cell (boundary a) height (plane a q) := by
  obtain ⟨hm,hp⟩ := endpoints_mem ha hq
  have cm : point q (-halfWidth a q) ∈ contacts (boundary a) height (plane a q) :=
    ⟨hm,(contact_iff_horizontal ha hshort q hm).mpr (by simp)⟩
  have cp : point q (halfWidth a q) ∈ contacts (boundary a) height (plane a q) :=
    ⟨hp,(contact_iff_horizontal ha hshort q hp).mpr (by simp)⟩
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ cm)
    (subset_convexHull ℝ _ cp) (openSegment_subset_segment _ _ _ (open_chord ha hq))

theorem envelope_at_query {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) {q : Space k} (hq : level a q < 1) :
    lowerHeight (boundary a) height q = envelope a q := by
  rw [lowerHeight_eq_on_cell (plane_support ha hshort q) (query_cell ha hshort hq)]
  have h := envelope_gap a q q
  simp at h
  linarith

private theorem local_comparison {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) {q : Space k} (hq : level a q < 1)
    (P : Plane (Space k)) (hP : IsSupport (boundary a) height P) (u : Space k) :
    ∀ᶠ t : ℝ in 𝓝 0, P.eval (q+t • u) ≤ envelope a (q+t • u) := by
  have hcont : Continuous (fun t : ℝ => level a (q+t • u)) := by unfold level; fun_prop
  have hnear := (isOpen_lt hcont (g:=fun _ => (1:ℝ)) continuous_const).mem_nhds
    (x:=0) (show level a (q+(0:ℝ) • u) < 1 by simpa using hq)
  filter_upwards [hnear] with t ht
  rw [← envelope_at_query ha hshort ht]
  have hp := query_cell ha hshort ht
  have hs := plane_support ha hshort (q+t • u)
  rw [lowerHeight_eq_on_cell hs hp]
  exact support_le_lift hP (face_lift hp)

private theorem envelope_step (a : Fin (k+1) → ℝ) (q u : Space k) (t : ℝ) :
    envelope a (q+t • u) = (plane a q).eval (q+t • u) +
      (∑ i : Fin k, coeff a i*(u i.succ)^2)*t^2 := by
  have h := envelope_gap a q (q+t • u)
  have hsum : (∑ i : Fin k, coeff a i*((q+t • u) i.succ-q i.succ)^2) =
      (∑ i : Fin k, coeff a i*(u i.succ)^2)*t^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change coeff a i * ((q i.succ + t*u i.succ)-q i.succ)^2 = _
    ring
  linarith

private theorem eval_step (P : Plane (Space k)) (q u : Space k) (t : ℝ) :
    P.eval (q+t • u) = P.eval q + t*⟪P.grad,u⟫_ℝ := by
  simp only [Plane.eval,inner_add_right,real_inner_smul_right]
  ring

theorem plane_of_family {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) {Q : Set (Space k)} {q c : Space k} {r : ℝ}
    (hq : level a q < 1) (hf : (q,c,r) ∈ family (boundary a) Q) :
    powerPlane c (r^2) = plane a q := by
  let P := powerPlane c (r^2)
  let T := plane a q
  have hs : IsSupport (boundary a) height P := (support_iff_empty_ball _ _ hf.2.1).mpr hf.2.2.1
  have hcell : q ∈ cell (boundary a) height P := by
    simpa only [cell,P,contacts_eq_sphere _ _ hf.2.1] using hf.2.2.2
  have hev : P.eval q = T.eval q :=
    (lowerHeight_eq_on_cell hs hcell).symm.trans
      (lowerHeight_eq_on_cell (plane_support ha hshort q) (query_cell ha hshort hq))
  have gradPair (u : Space k) : ⟪T.grad,u⟫_ℝ - ⟪P.grad,u⟫_ℝ = 0 := by
    let M := ∑ i : Fin k, coeff a i*(u i.succ)^2
    let b := ⟪T.grad,u⟫_ℝ - ⟪P.grad,u⟫_ℝ
    let f := fun t : ℝ => M*t^2 + t*b
    have hmin : IsLocalMin f 0 := by
      filter_upwards [local_comparison ha hshort hq P hs u] with t h
      rw [envelope_step,eval_step,eval_step,hev] at h
      change M*0^2+0*b ≤ M*t^2 + t*b
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add]
      dsimp [M,b,T] at *
      linarith
    have df : HasDerivAt f b 0 := by
      simpa [f, pow_two, Pi.add_def] using
        ((((hasDerivAt_id (0:ℝ)).mul (hasDerivAt_id 0)).const_mul M).add ((hasDerivAt_id (0:ℝ)).mul_const b))
    exact hmin.hasDerivAt_eq_zero df
  have same : T.grad = P.grad := by
    have h := gradPair (T.grad - P.grad)
    rw [← inner_sub_left,real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp (by simpa using h)
  have sameI : T.intercept = P.intercept := by
    unfold Plane.eval at hev
    rw [same] at hev
    linarith
  have extPlane (X Y : Plane (Space k)) (hg : X.grad = Y.grad) (hi : X.intercept = Y.intercept) :
      X = Y := by cases X; cases Y; simp_all
  exact extPlane P T same.symm sameI.symm

theorem power_eq {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) {Q : Set (Space k)} {q c : Space k} {r : ℝ}
    (hq : level a q < 1) (hf : (q,c,r) ∈ family (boundary a) Q)
    {p : Space k} (hp : p ∈ boundary a) :
    ‖p-c‖^2-r^2 = ∑ i : Fin k, coeff a i*(p i.succ-q i.succ)^2 := by
  rw [← gap_eq_power,plane_of_family ha hshort hq hf,gap,height_eq_envelope ha hp,envelope_gap]

theorem contacts_fiber {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) {Q : Set (Space k)} {q c : Space k} {r : ℝ}
    (hq : level a q < 1) (hf : (q,c,r) ∈ family (boundary a) Q) :
    boundary a ∩ sphere c r = {point q (-halfWidth a q), point q (halfWidth a q)} := by
  rw [← contacts_eq_sphere _ _ hf.2.1,plane_of_family ha hshort hq hf]
  ext p
  constructor
  · rintro ⟨hp,he⟩
    have horiz := (contact_iff_horizontal ha hshort q hp).mp he
    have same : horizontalLevel a p = horizontalLevel a q := by simp [horizontalLevel,horiz]
    have lv : level a p = 1 := hp
    rw [level_split,same] at lv
    have w := (width_properties ha hq).2
    have sq : (p 0/a 0)^2 = (halfWidth a q/a 0)^2 := by linarith
    rw [div_pow, div_pow,div_left_inj' (sq_pos_of_pos (ha 0)).ne'] at sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with hz | hz
    · right
      ext i
      exact Fin.cases (by simpa using hz) (by simpa using horiz) i
    · left
      ext i
      exact Fin.cases (by simpa using hz) (by simpa using horiz) i
  · have ends := endpoints_mem ha hq
    rintro (rfl | hp)
    · exact ⟨ends.1,(contact_iff_horizontal ha hshort q ends.1).mpr (by simp)⟩
    · have eqn : p = point q (halfWidth a q) := hp
      subst p
      exact ⟨ends.2,(contact_iff_horizontal ha hshort q ends.2).mpr (by simp)⟩

theorem parameters_of_family {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) {Q : Set (Space k)} {q c : Space k} {r : ℝ}
    (hq : level a q < 1) (hf : (q,c,r) ∈ family (boundary a) Q) :
    c = center (plane a q) ∧ r = Real.sqrt (radiusSq (plane a q)) := by
  rw [← plane_of_family ha hshort hq hf]
  have hc : SphereSupport.center (powerPlane c (r^2)) = c := by
    simp [SphereSupport.center, powerPlane,smul_smul]
  rw [hc,radiusSq,hc]
  simp [powerPlane,Real.sqrt_sq hf.2.1]

theorem canonical_support {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) {Q : Set (Space k)} {q : Space k}
    (hq : level a q < 1) (hQ : q ∈ Q) :
    (q, center (plane a q), Real.sqrt (radiusSq (plane a q))) ∈ family (boundary a) Q := by
  have hc := query_cell ha hshort hq
  have hP : powerPlane (center (plane a q)) ((Real.sqrt (radiusSq (plane a q)))^2) = plane a q := by
    rw [Real.sq_sqrt (radiusSq_nonneg_of_cell hc),recover_plane]
  refine ⟨hQ,Real.sqrt_nonneg _,(support_iff_empty_ball _ _ (Real.sqrt_nonneg _)).mp ?_,?_⟩
  · rw [hP]
    exact plane_support ha hshort q
  · rw [← contacts_eq_sphere _ _ (Real.sqrt_nonneg _),hP]
    exact hc

theorem common_support {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hshort : ∀ i : Fin k, a 0 < a i.succ) {Q : Set (Space k)} {x y : Space k}
    (hx : level a x < 1) (hy : level a y < 1) (hQx : x ∈ Q) (hQy : y ∈ Q)
    (hxy : ∀ i : Fin k, x i.succ = y i.succ) :
    ∃ c r, (x,c,r) ∈ family (boundary a) Q ∧ (y,c,r) ∈ family (boundary a) Q := by
  have hP : plane a x = plane a y := by simp [plane,hxy]
  exact ⟨_,_,canonical_support ha hshort hx hQx,hP ▸ canonical_support ha hshort hy hQy⟩

end Crossings.EllipsoidSupport
