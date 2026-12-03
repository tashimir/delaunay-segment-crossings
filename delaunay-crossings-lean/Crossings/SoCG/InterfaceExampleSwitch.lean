-- The two contact configurations at the transition.
import Crossings.SoCG.InterfaceExampleFacts
noncomputable section
namespace Crossings.SoCG.InterfaceExample
open Set Metric SupportFamily SphereSupport SupportSlopes
open scoped InnerProductSpace

theorem half_unique {m : ℕ} {s w : ℝ} (hs : s=1 ∨ s= -1)
    (hw : 0<w ∧ w<1) {c : Ambient m} {R : ℝ}
    (hc : (w • point 0 (s • unit m),c,R) ∈ family (imageG m) univ) :
    c=axis m (2*s) ∧ R=radius (2*s) := by
  let e := point 0 (s • unit m)
  let q := w • e
  let t := 2*s
  have on : q∈segment ℝ (0:Ambient m) e :=
    ⟨1-w,w,by linarith [hw.2],hw.1.le,by ring,by simp [q]⟩
  have old := second_contact_half hs q on
  let A := powerPlane (axis m t) ((radius t)^2)
  let B := powerPlane c (R^2)
  have sa : IsSupport (imageG m) height A := (support_iff_empty_ball _ _ old.2.1).mpr old.2.2.1
  have sb : IsSupport (imageG m) height B := (support_iff_empty_ball _ _ hc.2.1).mpr hc.2.2.1
  have hr : 0≤radius t := Real.sqrt_nonneg _
  have qa : q∈cell (imageG m) height A := by
    simpa only [A,cell,contacts_eq_sphere _ _ hr] using old.2.2.2
  have qb : q∈cell (imageG m) height B := by
    simpa only [B,cell,contacts_eq_sphere _ _ hc.2.1] using hc.2.2.2
  have qe := (lowerHeight_eq_on_cell sa qa).symm.trans (lowerHeight_eq_on_cell sb qb)
  have eh : e∈imageG m ∩ sphere (axis m t) (radius t) := by
    rw [end_contacts m hs]; exact Or.inl rfl
  have ph := pole_contact m (s:=1) (by norm_num) t
  have mh := pole_contact m (s:=-1) (by norm_num) t
  have diff (p : Ambient m) (hit : p∈imageG m ∩ sphere (axis m t) (radius t)) :
      0≤A.eval p-B.eval p := by
    have cp : p∈contacts (imageG m) height A := by
      simpa only [A,contacts_eq_sphere _ _ hr] using hit
    linarith [cp.2,sb p hit.1]
  have qmix : q=(1-w) • (0:Ambient m) + w • e := by simp [q]
  rw [qmix,eval_at_mix _ _ _ (by ring),eval_at_mix _ _ _ (by ring)] at qe
  let gap (p : Ambient m) := A.eval p-B.eval p
  have hmid : gap 0=(1/2:ℝ)*gap (pole m 1)+(1/2:ℝ)*gap (pole m (-1)) := by
    dsimp [gap]
    rw [mean_poles m,eval_at_mix _ _ _ (by norm_num),eval_at_mix _ _ _ (by norm_num)]
    ring
  have pp : 0≤gap (pole m 1) := diff _ ph
  have mm : 0≤gap (pole m (-1)) := diff _ mh
  have ee : 0≤gap e := diff _ eh
  have zz : 0≤gap 0 := by linarith
  have bal : (1-w)*gap 0+w*gap e=0 := by dsimp [gap]; linarith only [qe]
  have p0 : (1-w)*gap 0=0 := by nlinarith [mul_nonneg (by linarith [hw.2] : 0≤1-w) zz,mul_nonneg hw.1.le ee]
  have gz := (mul_eq_zero.mp p0).resolve_left (by linarith [hw.2])
  have ge : gap e=0 := by rw [gz,mul_zero,zero_add] at bal; exact (mul_eq_zero.mp bal).resolve_left hw.1.ne'
  have conv (p : Ambient m) (hit : p∈imageG m ∩ sphere (axis m t) (radius t)) (hp : gap p=0) :
      p∈imageG m∩sphere c R := by
    have pA : p∈contacts (imageG m) height A := by simpa only [A,contacts_eq_sphere _ _ hr] using hit
    change A.eval p-B.eval p=0 at hp
    have pB : p∈contacts (imageG m) height B := ⟨hit.1,by linarith [pA.2]⟩
    simpa only [B,contacts_eq_sphere _ _ hc.2.1] using pB
  have pB := conv _ ph (by linarith)
  have mB := conv _ mh (by linarith)
  have eB := conv e eh ge
  have zB : ((0:Ambient m),c,R)∈family (imageG m) univ := by
    refine ⟨Set.mem_univ _,hc.2.1,hc.2.2.1,?_⟩
    rw [mean_poles m]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ pB) (subset_convexHull ℝ _ mB)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T,_,ec,er⟩ := centres zB
  have fn : ‖s • unit m‖=1 := by rcases hs with rfl|rfl <;> simp [unit_norm]
  have leaf : (0:ℝ)^2+‖s • unit m‖^2=1 := by simp [fn]
  have contact : point 0 (s • unit m)∈sphere (axis m T) (radius T) := by simpa only [←ec,←er] using eB.2
  have e0 := (sphere_iff leaf T).mp contact
  have ts : T=2*s := by
    rw [fn] at e0
    rcases hs with rfl|rfl <;> norm_num [bracket,unit_coord] at e0 ⊢ <;> linarith
  exact ⟨ts ▸ ec,ts ▸ er⟩
end Crossings.SoCG.InterfaceExample
