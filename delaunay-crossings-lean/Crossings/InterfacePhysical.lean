-- Used in window estimates for regular contacts.
import Crossings.InterfaceDisk
import Crossings.InterfaceWindow

namespace Crossings.InterfacePhysical

open Set Metric Crossings.SupportSlopes Crossings.SphereSupport Crossings.InterfaceDisk
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def relativeSites (q : E) (S : Set E) : Set E := (fun x => q+x) ⁻¹' S

noncomputable def relativePlane (q : E) (u : Plane E) : Plane E := ⟨u.grad,u.eval q⟩

@[simp] theorem relativePlane_eval (q : E) (u : Plane E) (x : E) :
    (relativePlane q u).eval x = u.eval (q+x) := by
  simp only [relativePlane, Plane.eval, inner_add_right]
  ring

private theorem translated_hull {F : Type*} [AddCommGroup F] [Module ℝ F] (q : F) (S : Set F) :
    (fun x => q+x) '' convexHull ℝ S = convexHull ℝ ((fun x => q+x) '' S) :=
  (AffineEquiv.constVAdd ℝ F q).toAffineMap.image_convexHull S

omit [InnerProductSpace ℝ E] in
theorem image_relativeSites (q : E) (S : Set E) :
    (fun x => q+x) '' relativeSites q S = S := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hx
    refine ⟨x-q, ?_, by abel⟩
    change q+(x-q) ∈ S
    rwa [show q+(x-q)=x by abel]

theorem lowerHeight_translate (q : E) (S : Set E) (H : E → ℝ) (x : E) :
    lowerHeight S H (q+x) = lowerHeight (relativeSites q S) (fun w => H (q+w)) x := by
  have hg : (fun v : E×ℝ => (q,(0:ℝ))+v) ''
        ((fun w => (w,H (q+w))) '' relativeSites q S) = (fun y => (y,H y)) '' S := by
    ext a
    constructor
    · rintro ⟨_, ⟨w,hw,rfl⟩,rfl⟩
      exact ⟨q+w,hw,by simp⟩
    · rintro ⟨y,hy,rfl⟩
      have he : q+(y-q)=y := by abel
      refine ⟨_,⟨y-q,?_,rfl⟩,?_⟩
      · change q+(y-q) ∈ S
        rwa [he]
      · simp [he]
  have hh : (fun v : E×ℝ => (q,(0:ℝ))+v) ''
      liftedHull (relativeSites q S) (fun w => H (q+w)) = liftedHull S H := by
    unfold liftedHull
    rw [translated_hull, hg]
  unfold lowerHeight
  congr 1
  ext y
  change (q+x,y) ∈ liftedHull S H ↔ _
  rw [← hh]
  constructor
  · rintro ⟨⟨u,v⟩,hm,he⟩
    have hx : u=x := add_left_cancel (congrArg Prod.fst he)
    have hy : v=y := by simpa only [Prod.snd_add,zero_add] using congrArg Prod.snd he
    simpa [← hx,← hy] using hm
  · intro hm
    exact ⟨(x,y),hm,by simp⟩

theorem exists_envelope_of_physical_witnesses {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {R A B D G K M C : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ∃ b > (0:ℝ), ∃ μ₀ > (0:ℝ), ∃ t₀ > (0:ℝ),
    ∀ (q : F) (z : F →ₗ[ℝ] ℝ), (∀ w, |z w| ≤ A*‖w‖) →
    ∀ {t μ : ℝ}, t ∈ Ioc 0 t₀ → μ ∈ Icc 0 μ₀ →
    ∀ {S : Set F} {u v : Plane F}, S.Finite → IsSupport S height u →
      (∀ w, z w = 0 → u.eval (q+w) = v.eval (q+w)) →
      ∀ (W : PhysicalFrame z (relativeSites q S) (fun w => height (q+w))
        (relativePlane q u) (relativePlane q v) R B D G K M t) (p : F),
      (‖p-(q+W.pos)‖ ≤ C*t ∨ ‖p-(q+W.neg)‖ ≤ C*t) →
      ∀ (bounds : InterfaceWindow.Bounds), bounds.γ ≤ b → K+B*G ≤ bounds.error →
      Nonempty (InterfaceWindow.Envelope S u v ((1-μ) • q + μ • p) t bounds) := by
  obtain ⟨b,hb,μ₀,hμ₀,t₀,ht₀,make⟩ := sampled_cones (E:=F) hR hA hB hD hG hK hM hC
  refine ⟨b,hb,μ₀,hμ₀,t₀,ht₀,?_⟩
  intro q z hz t μ ht hμ S u v hS hu heq W p hp bounds hγ herr
  have hfin : (relativeSites q S).Finite := hS.preimage (add_right_injective q).injOn
  have hu' : IsSupport (relativeSites q S) (fun w => height (q+w)) (relativePlane q u) := by
    intro w hw
    simpa using hu (q+w) hw
  have hnear (w : F) : p-q-w = p-(q+w) := by abel
  obtain ⟨base,hpos,hneg,cover⟩ := make z hz ht hμ hfin hu' (by simpa using heq) W (p-q)
    (by simpa only [hnear] using hp)
  let disk := interfaceDisk z ((R/2)*t)
  have hconv {L : Set F} {x : F} (hx : x ∈ convexHull ℝ L) :
      q+x ∈ convexHull ℝ ((fun w => q+w) '' L) := by
    rw [← translated_hull]
    exact mem_image_of_mem _ hx
  have error := mul_le_mul_of_nonneg_right herr (sq_nonneg t)
  refine ⟨⟨(fun w => q+w) '' disk,q+W.pos,q+W.neg,W.pos_mem,W.neg_mem,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨hm,he,hheight⟩ := base w hw
    have hh := hconv hm
    rw [image_relativeSites] at hh
    rw [lowerHeight_translate]
    refine ⟨hh,by simpa using he,?_⟩
    rw [relativePlane_eval] at hheight
    exact hheight.trans (add_le_add le_rfl error)
  · rw [relativePlane_eval] at hpos
    exact hpos.trans (add_le_add le_rfl error)
  · rw [relativePlane_eval] at hneg
    exact hneg.trans (add_le_add le_rfl error)
  · intro x hx
    have hc : (1-μ) • q + μ • p = q+μ • (p-q) := by
      rw [sub_smul,one_smul,smul_sub]
      abel
    have hv : (x-q)-μ • (p-q) = x-(q+μ • (p-q)) := by abel
    have hd : x-q ∈ closedBall (μ • (p-q)) (b*t) := by
      rw [mem_closedBall, dist_eq_norm] at hx ⊢
      rw [hv,← hc]
      exact hx.trans (mul_le_mul_of_nonneg_right hγ ht.1.le)
    have rebuild : q+(x-q) = x := by abel
    rcases cover hd with h | h
    · exact Or.inl (by simpa only [image_insert_eq,rebuild,disk] using hconv h)
    · exact Or.inr (by simpa only [image_insert_eq,rebuild,disk] using hconv h)

end Crossings.InterfacePhysical
