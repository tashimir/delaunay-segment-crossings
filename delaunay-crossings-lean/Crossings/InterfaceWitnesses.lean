-- Used in window estimates for regular contacts.
import Crossings.InterfacePhysical
import Crossings.InterfaceFrame

namespace Crossings.InterfaceWitnesses

open Set Metric Crossings.SupportSlopes Crossings.InterfaceDisk Crossings.InterfaceFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem base_height_of_gaps {S : Set E} {H : E → ℝ} {u v : Plane E} {x : E}
    (hu : IsSupport S H u) (hv : IsSupport S H v) (hx : x ∈ S)
    {z : E →ₗ[ℝ] ℝ} {m₀ m K t : ℝ} (h₀ : 0 < m₀) (hm : m₀ ≤ m)
    (hdiff : u.eval x - v.eval x = m * z x)
    (hxu : gap H u x ≤ K*t^2) (hxv : gap H v x ≤ K*t^2) :
    |z x| ≤ (K/m₀)*t^2 := by
  have hu₀ := hu x hx
  have hv₀ := hv x hx
  unfold gap at hxu hxv
  have h : |m*z x| ≤ K*t^2 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_of_pos (lt_of_lt_of_le h₀ hm)] at h
  have hl := (mul_le_mul_of_nonneg_right hm (abs_nonneg (z x))).trans h
  have hh : |z x| ≤ (K*t^2)/m₀ := (le_div_iff₀ h₀).mpr (by linarith only [hl])
  calc
    _ ≤ _ := hh
    _ = _ := by ring

private theorem absolute_tip_gap {H : E → ℝ} {u v : Plane E} {x : E}
    {z : E →ₗ[ℝ] ℝ} {m₁ m K A M t : ℝ} (hm : 0 ≤ m) (hm₁ : m ≤ m₁)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hM : 0 ≤ M) (ht : t ∈ Icc (0:ℝ) 1)
    (hdiff : u.eval x-v.eval x=m*z x) (hz : |z x| ≤ A*M)
    (hg : gap H v x ≤ K*t^2) : gap H u x ≤ K+m₁*A*M := by
  have ht₂ : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hsize := (mul_le_mul_of_nonneg_left ht₂ hK)
  have hnorm := (mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hm)
  have hmAM := mul_le_mul_of_nonneg_right hm₁ (mul_nonneg hA hM)
  unfold gap at hg ⊢
  linarith

theorem physicalFrame_of_occupied {ι : Type*} [Fintype ι] {S : Set E} {H : E → ℝ}
    {u v : Plane E} (hu : IsSupport S H u) (hv : IsSupport S H v)
    (z : E →ₗ[ℝ] ℝ) {A B₀ B₁ m C K M R t : ℝ}
    (hA : 0 ≤ A) (_hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h₀ : 0 < B₀) (hm : B₀ ≤ m) (hm₁ : m ≤ B₁)
    (ht : t ∈ Ioc (0:ℝ) 1) (hsmall : A*(C*t) ≤ 1)
    (hz : ∀ w, |z w| ≤ A*‖w‖) (hdom : ∀ w ∈ S, ‖w‖ ≤ M)
    (hdiff : ∀ x, u.eval x - v.eval x = m*z x)
    (frame : ι → z.ker) (hframe : closedBall 0 (R*t) ⊆ convexHull ℝ (range frame))
    (P : ι → Set E) (Ppos Pneg : Set E) (p n : E)
    (hp : 2 ≤ z p) (hn : z n ≤ -2)
    (hbase : ∀ i x, x ∈ S ∩ P i → ‖x-(frame i:E)‖ ≤ (R/4)*t ∧
      gap H u x ≤ K*t^2 ∧ gap H v x ≤ K*t^2)
    (hpos : ∀ x ∈ S ∩ Ppos, ‖x-p‖ ≤ C*t ∧ gap H u x ≤ K*t^2)
    (hneg : ∀ x ∈ S ∩ Pneg, ‖x-n‖ ≤ C*t ∧ gap H v x ≤ K*t^2)
    (hit : ∀ i, (S ∩ P i).Nonempty) (hitp : (S ∩ Ppos).Nonempty) (hitn : (S ∩ Pneg).Nonempty) :
    ∃ W : PhysicalFrame z S H u v R (K/B₀) (2*M) (K+B₁*A*M) K M t,
       ‖W.pos-p‖ ≤ C*t ∧ ‖W.neg-n‖ ≤ C*t := by
  classical
  obtain ⟨pos,hposS,hposP⟩ := hitp
  obtain ⟨neg,hnegS,hnegP⟩ := hitn
  choose X hX using hit
  obtain ⟨hpnear,hpgap⟩ := hpos _ ⟨hposS,hposP⟩
  obtain ⟨hnnear,hngap⟩ := hneg _ ⟨hnegS,hnegP⟩
  have tilt (x y : E) (hxy : ‖x-y‖ ≤ C*t) : |z x - z y| ≤ 1 := by
    rw [← map_sub]
    exact ((hz _).trans (mul_le_mul_of_nonneg_left hxy hA)).trans hsmall
  have diameter (x y : E) (hx : x ∈ S) (hy : y ∈ S) : ‖x-y‖ ≤ 2*M := by
    linarith [norm_sub_le x y,hdom x hx,hdom y hy]
  have hposZ : 1 ≤ z pos := by linarith [(abs_le.mp (tilt pos p hpnear)).1]
  have hnegZ : z neg ≤ -1 := by linarith [(abs_le.mp (tilt neg n hnnear)).2]
  have hmpos := (lt_of_lt_of_le h₀ hm).le
  have hnormal := (hz neg).trans (mul_le_mul_of_nonneg_left (hdom _ hnegS) hA)
  have hcross := absolute_tip_gap hmpos hm₁ hK hA hM ⟨ht.1.le,ht.2⟩ (hdiff neg) hnormal hngap
  have ht₂ : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)]
  have hpg : gap H u pos ≤ K+B₁*A*M := by
    nlinarith [mul_le_mul_of_nonneg_left ht₂ hK, mul_nonneg (mul_nonneg (hmpos.trans hm₁) hA) hM]
  refine ⟨⟨pos,neg,hposS,hnegS,hposZ,hnegZ,hdom _ hposS,hdom _ hnegS,
    Fintype.card ι,enumerate frame,enumerate X,by simpa using hframe,?_,
    ⟨hpgap,hngap⟩,⟨hpg,hcross⟩⟩, hpnear, hnnear⟩
  intro j
  let i := (Fintype.equivFin ι).symm j
  obtain ⟨hnear, hgu, hgv⟩ := hbase i (X i) (hX i)
  have hxS := (hX i).1
  exact ⟨hxS,hnear,base_height_of_gaps hu hv hxS h₀ hm (hdiff _) hgu hgv,hgu,
     diameter _ _ hposS hxS,diameter _ _ hnegS hxS⟩

open Crossings.InterfacePhysical Crossings.SphereSupport Crossings.InterfaceWindow

theorem exists_envelope_of_occupied {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {R A C K M B₀ B₁ : ℝ}
    (hR : 0<R) (hA : 0≤A) (hC : 0≤C) (hK : 0≤K) (hM : 0≤M)
    (h₀ : 0<B₀) (h₁ : B₀≤B₁) :
    ∃ b > (0:ℝ), ∃ μ₀ > (0:ℝ), ∃ t₀ > (0:ℝ),
    ∀ (q : F) (z : F →ₗ[ℝ] ℝ), (∀ w, |z w| ≤ A*‖w‖) →
    ∀ {t μ : ℝ}, t ∈ Ioc 0 t₀ → μ ∈ Icc 0 μ₀ →
    ∀ {S : Set F} {u v : Plane F}, S.Finite → IsSupport S height u → IsSupport S height v →
    (∀ w ∈ S, ‖w-q‖ ≤ M) → ∀ {m : ℝ}, B₀ ≤ m → m ≤ B₁ →
    (∀ x, u.eval (q+x)-v.eval (q+x)=m*z x) →
    ∀ {ι : Type} [Fintype ι] (frame : ι → z.ker),
    closedBall 0 (R*t) ⊆ convexHull ℝ (range frame) →
    ∀ (P : ι → Set F) (Ppos Pneg : Set F) (p n : F),
    2≤z (p-q) → z (n-q)≤ -2 →
    (∀ i x, x ∈ S ∩ P i → ‖x-(q+(frame i:F))‖ ≤ (R/4)*t ∧
      gap height u x ≤ K*t^2 ∧ gap height v x ≤ K*t^2) →
    (∀ x ∈ S ∩ Ppos, ‖x-p‖ ≤ C*t ∧ gap height u x ≤ K*t^2) →
    (∀ x ∈ S ∩ Pneg, ‖x-n‖ ≤ C*t ∧ gap height v x ≤ K*t^2) →
    (∀ i, (S ∩ P i).Nonempty) → (S ∩ Ppos).Nonempty → (S ∩ Pneg).Nonempty →
    ∀ (bounds : Bounds), bounds.γ ≤ b → K+(K/B₀)*(K+B₁*A*M) ≤ bounds.error →
    Nonempty (Envelope S u v ((1-μ) • q + μ • p) t bounds) ∧
    Nonempty (Envelope S u v ((1-μ) • q + μ • n) t bounds) := by
  have hgap : 0 ≤ K+B₁*A*M := by have := h₀.le.trans h₁; positivity
  obtain ⟨b,hb,μ₀,hm₀,T,hT,make⟩ := exists_envelope_of_physical_witnesses (F:=F)
    hR hA (div_nonneg hK h₀.le) (show 0≤2*M by positivity) hgap hK hM hC
  have hden : 0 < 1+A*C := by positivity
  refine ⟨b,hb,μ₀,hm₀,min T (min 1 (1/(1+A*C))),lt_min hT
    (lt_min zero_lt_one (one_div_pos.mpr hden)),?_⟩
  intro q z hz t μ ht hμ S u v hS hu hv hdom m hm hm₁ hdiff ι inst frame hframe
    P Ppos Pneg p n hp hn hbase hpos hneg hit hitp hitn bounds hγ herr
  have htT := ht.2.trans (min_le_left _ _)
  have hinner := ht.2.trans (min_le_right _ _)
  have ht₁ : t ≤ 1 := hinner.trans (min_le_left _ _)
  have hsmall : A*(C*t) ≤ 1 := by
    linarith [(le_div_iff₀ hden).mp (hinner.trans (min_le_right _ _)),ht.1]
  let H := fun x : F => height (q+x)
  let Sr := relativeSites q S
  have support (f : Plane F) (hf : IsSupport S height f) :
      IsSupport Sr H (relativePlane q f) := by
    intro w hw
    simpa [H] using hf _ hw
  have relhit {P' : Set F} (h : (S ∩ P').Nonempty) :
      (Sr ∩ relativeSites q P').Nonempty := by
    obtain ⟨x,hxs,hxp⟩ := h
    refine ⟨x-q,?_⟩
    change q+(x-q)∈S ∧ q+(x-q)∈P'
    simpa only [show q+(x-q)=x by abel] using And.intro hxs hxp
  have relGap (f : Plane F) (w : F) : gap H (relativePlane q f) w = gap height f (q+w) := by
    simp [gap,H]
  have reltip (Q : Set F) (y : F) (f : Plane F)
      (hq : ∀ x ∈ S ∩ Q, ‖x-y‖ ≤ C*t ∧ gap height f x ≤ K*t^2) :
      ∀ w ∈ Sr ∩ relativeSites q Q, ‖w-(y-q)‖ ≤ C*t ∧ gap H (relativePlane q f) w ≤ K*t^2 := by
    intro w hw
    obtain ⟨hnear,hg⟩ := hq (q+w) hw
    rw [relGap]
    exact ⟨by rwa [show w-(y-q) = q+w-y by abel],hg⟩
  obtain ⟨W,hposNear,hnegNear⟩ := physicalFrame_of_occupied (support u hu) (support v hv) z
    hA hC hK hM h₀ hm hm₁ ⟨ht.1,ht₁⟩ hsmall hz
    (by intro w hw; simpa only [add_sub_cancel_left] using hdom (q+w) hw)
    (by simpa only [relativePlane_eval] using hdiff) frame hframe
    (fun i => relativeSites q (P i)) (relativeSites q Ppos) (relativeSites q Pneg)
    (p-q) (n-q) hp hn
    (by
      intro i w hw
      obtain ⟨hnear,hgu,hgv⟩ := hbase i (q+w) hw
      simpa only [add_sub_add_left_eq_sub,relGap] using And.intro hnear (And.intro hgu hgv))
    (reltip Ppos p u hpos) (reltip Pneg n v hneg) (fun i => relhit (hit i))
    (relhit hitp) (relhit hitn)
  have heq (w) (hw : z w = 0) : u.eval (q+w) = v.eval (q+w) := by
    have := hdiff w
    rw [hw,mul_zero] at this
    exact sub_eq_zero.mp this
  have near (w y : F) (h : ‖w-(y-q)‖ ≤ C*t) : ‖y-(q+w)‖ ≤ C*t := by
    rwa [norm_sub_rev,show q+w-y = w-(y-q) by abel]
  exact ⟨make q z hz ⟨ht.1,htT⟩ hμ hS hu heq W p (Or.inl (near _ _ hposNear)) bounds hγ herr,
    make q z hz ⟨ht.1,htT⟩ hμ hS hu heq W n (Or.inr (near _ _ hnegNear)) bounds hγ herr⟩

end Crossings.InterfaceWitnesses
