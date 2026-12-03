-- The contacts and the empty open sphere are in the actual Euclidean embedding.
import Crossings.MovingProfileGeometry

noncomputable section
namespace Crossings.MovingProfileContacts
open Real Set Metric MovingProfilePower MovingProfileGeometry
open scoped InnerProductSpace
variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [InnerProductSpace ℝ U] in
theorem pole_pos {k : ℝ} {v : U} (k1 : k≤1) (vs : ‖v‖^2≤5/256) :
    0<level k (‖v‖^2) := by
  have sq := mul_self_le_mul_self (sq_nonneg ‖v‖) vs
  have prod := mul_le_mul_of_nonneg_right k1 (sq_nonneg (‖v‖^2))
  unfold level
  nlinarith

theorem rear_dist (P : U →L[ℝ] Z) (a b : ℝ) (v : U) :
    dist (site P (-a) v) (center b v)=dist (site P a v) (center b v) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,norm_sub_sq_real,site_sq,center_dot,neg_sq]

theorem exact_contacts (P : U →L[ℝ] Z) {a b k : ℝ} {v : U} (pole : a^2=level k (‖v‖^2))
    (sep : ∀ (u : U) (x : ℝ), x^2=level k (‖u‖^2) → u≠v →
      dist (site P a v) (center b v) ^2 < dist (site P x u) (center b v) ^2) :
    let c := center (Z:=Z) b v
    let R := dist (site P a v) c
    Disjoint (surface k P) (ball c R) ∧
      surface k P ∩ sphere c R = {site P a v,site P (-a) v} := by
  dsimp only
  have cases' (x : ℝ) (hx : x^2=level k (‖v‖^2)) : x=a ∨ x= -a :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans pole.symm)
  have outside {u : U} {x : ℝ} (h : x^2=level k (‖u‖^2)) (ne : u≠v) :=
    (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (sep u x h ne)
  constructor
  · apply disjoint_left.mpr
    rintro y ⟨x,u,h,rfl⟩ inside
    by_cases same : u=v
    · subst u
      rcases cases' x h with rfl|rfl
      · exact (lt_irrefl _ (mem_ball.mp inside))
      · exact (not_lt_of_ge (rear_dist P a b v).ge) inside
    · exact (outside h same).not_gt inside
  · ext y
    constructor
    · rintro ⟨⟨x,u,h,rfl⟩,hit⟩
      have eqn := mem_sphere.mp hit
      by_cases same : u=v
      · subst u
        rcases cases' x h with rfl|rfl <;> simp
      · exact ((outside h same).ne eqn.symm).elim
    · rintro (rfl|hy)
      · exact ⟨⟨a,v,pole,rfl⟩,mem_sphere.mpr rfl⟩
      · obtain rfl := mem_singleton_iff.mp hy
        exact ⟨⟨-a,v,by simpa only [neg_sq] using pole,rfl⟩,mem_sphere.mpr (rear_dist P a b v)⟩

theorem projected (P : U →L[ℝ] Z) {k : ℝ} {v : U} (k0 : 0≤k) (k1 : k≤1)
    (vs : ‖v‖^2≤5/256) (ip : ∀ u, ⟪P u,P v⟫_ℝ=⟪u,v⟫_ℝ) :
    let a := √(level k (‖v‖^2))
    let c := center (Z:=Z) (slope k (‖v‖^2)) v
    let R := dist (site P a v) c
    0<a ∧ Disjoint (surface k P) (ball c R) ∧
      surface k P ∩ sphere c R = {site P a v,site P (-a) v} := by
  have pos := pole_pos k1 vs
  refine ⟨sqrt_pos.mpr pos,exact_contacts P (sq_sqrt pos.le) ?_⟩
  intro u x leaf ne
  have nv := ip v
  simp only [real_inner_self_eq_norm_sq] at nv
  have gap := power_lower P k0 k1 vs (sq_sqrt pos.le) leaf nv (ip u) ne
  dsimp only at gap
  linarith [sq_nonneg ‖u-v‖]

theorem unprojected_flat (v : U) (vs : ‖v‖^2≤5/256) :
    let P : U →L[ℝ] Z := 0
    let a := √(level 0 (‖v‖^2))
    let c := center (Z:=Z) 3 v
    let R := dist (site P a v) c
    0<a ∧ Disjoint (surface 0 P) (ball c R) ∧
      surface 0 P ∩ sphere c R = {site P a v,site P (-a) v} := by
  have pos := pole_pos (by norm_num : (0:ℝ)≤1) vs
  refine ⟨sqrt_pos.mpr pos,exact_contacts _ (sq_sqrt pos.le) ?_⟩
  intro u x leaf ne
  have gap := flat_power (Z:=Z) (by simpa [level] using sq_sqrt pos.le) (by simpa [level] using leaf)
  dsimp only at gap
  simp only [level,zero_mul,zero_div,sub_zero] at *
  linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))]

end Crossings.MovingProfileContacts
