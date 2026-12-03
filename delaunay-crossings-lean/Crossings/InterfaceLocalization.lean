-- One collector for persistent sites and both extra sites of a transverse interface.
import Crossings.InterfaceCollector

noncomputable section

namespace Crossings.InterfaceLocalization

open Set Metric Crossings.SupportSlopes Crossings.InterfaceCollector
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gap_combination {a b : ℝ} (hab : a+b=1) (u v : Plane E) (H : E → ℝ) (p : E) :
    gap H (combination a b u v) p = a*gap H u p + b*gap H v p := by
  simp only [gap,Plane.eval,combination,inner_add_left,real_inner_smul_left]
  linear_combination (H p)*(-hab)

theorem gap_difference_bound (H : E → ℝ) (u v : Plane E) (w p : E) :
    (gap H v w-gap H u w) - (gap H v p-gap H u p) ≤ ‖u.grad-v.grad‖*dist p w := by
  have h := real_inner_le_norm (u.grad-v.grad) (w-p)
  rw [dist_comm,dist_eq_norm]
  simpa only [gap,Plane.eval,inner_sub_left,inner_sub_right] using (show
    H w-(⟪v.grad,w⟫_ℝ+v.intercept)-(H w-(⟪u.grad,w⟫_ℝ+u.intercept))-
    (H p-(⟪v.grad,p⟫_ℝ+v.intercept)-(H p-(⟪u.grad,p⟫_ℝ+u.intercept))) ≤
    ‖u.grad-v.grad‖*‖w-p‖ by
      simp only [inner_sub_left,inner_sub_right] at h
      linarith)

inductive Kind where
  | persistent | extraLeft | extraRight

def BothOrOwn (k : Kind) (left right : Prop) : Prop :=
  match k with
  | .persistent => left ∧ right
  | .extraLeft => left
  | .extraRight => right

def radiusFactor (c H L D B β Z : ℝ) := 1+(H+(L+(B/β)*Z)*(1+D))/c

omit [InnerProductSpace ℝ E] in
private theorem at_extra {G g h : E → ℝ} {p w o : E} {α c H L D B β Z t : ℝ}
    (hβ : 0 < β) (hα : 0 ≤ α) (hB : 0 ≤ B) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hc : 0 < c) (hH : 0 ≤ H) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (height : β ≤ h p-g p) (rough : G p ≤ B*t)
    (mix : ∀ x, G x = g x+α*(h x-g x))
    (lip : (h w-g w)-(h p-g p) ≤ Z*dist p w)
    (compare : G p ≤ G w+L*t*dist p w)
    (quad : c*(dist p o)^2 ≤ g p) (near : dist w o ≤ D*t) (low : g w ≤ H*t^2) :
    dist p o ≤ radiusFactor c H L D B β Z*t :=
  endpoint_vertex_localization (z := fun x => h x-g x) hβ hα hB hL hZ hc hH hD ht
    height rough (mix p) (mix w) lip compare quad near low

theorem localizes {ι : Type*} {V S : Set E} (sub : S ⊆ V) {H : E → ℝ} {u v φ : Plane E}
    {a b c K L D diam β Z η t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hc : 0 < c) (hK : 0 ≤ K) (hL : 0 ≤ L) (hD : 0 ≤ D) (hdiam : 0 ≤ diam)
    (hβ : 0 < β) (hZ : ‖u.grad-v.grad‖ ≤ Z) (ht : 0 < t) (ht₁ : t ≤ 1)
    (small : (K+L*diam)*t < η) (bounded : ∀ p ∈ V, ∀ w ∈ V, dist p w ≤ diam)
    (centre : ι → E) (kind : ι → Kind)
    (charts : ∀ p ∈ V, min (gap H u p) (gap H v p) < η → ∃ i,
      BothOrOwn (kind i) (c*(dist p (centre i))^2 ≤ gap H u p)
                         (c*(dist p (centre i))^2 ≤ gap H v p) ∧
      (kind i = .extraLeft → β ≤ gap H v p-gap H u p) ∧
      (kind i = .extraRight → β ≤ gap H u p-gap H v p))
    (common : ∃ w ∈ S, gap H u w ≤ K*t^2 ∧ gap H v w ≤ K*t^2)
    (witness : ∀ i, ∃ w ∈ S, dist w (centre i) ≤ D*t ∧
      BothOrOwn (kind i) (gap H u w ≤ K*t^2) (gap H v w ≤ K*t^2))
    (compare : ∀ p ∈ contacts S H φ, ∀ w ∈ S,
      gap H (combination a b u v) p ≤ gap H (combination a b u v) w+L*t*dist p w) :
    ∀ p ∈ contacts S H φ, ∃ i, dist p (centre i) ≤ radiusFactor c K L D (K+L*diam) β Z*t := by
  let G := gap H (combination a b u v)
  let B := K+L*diam
  have hB : 0 ≤ B := add_nonneg hK (mul_nonneg hL hdiam)
  have hZ' : 0 ≤ Z := (norm_nonneg _).trans hZ
  have mix (x : E) : G x = a*gap H u x + b*gap H v x := gap_combination hab u v H x
  have upper {x : E} {s : ℝ} (hu : gap H u x ≤ s) (hv : gap H v x ≤ s) : G x ≤ s := by
    rw [mix]
    calc _ ≤ a*s+b*s := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
         _ = s := by rw [← add_mul,hab,one_mul]
  have lower {x : E} {s : ℝ} (hu : s ≤ gap H u x) (hv : s ≤ gap H v x) : s ≤ G x := by
    rw [mix]
    calc s = a*s+b*s := by rw [← add_mul,hab,one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  obtain ⟨w₀,hw₀,hu₀,hv₀⟩ := common
  intro p hp
  have hd := bounded p (sub hp.1) w₀ (sub hw₀)
  have rough : G p ≤ B*t := by
    calc G p ≤ G w₀+L*t*dist p w₀ := compare p hp w₀ hw₀
         _ ≤ K*t^2+L*t*diam := add_le_add (upper hu₀ hv₀)
           (mul_le_mul_of_nonneg_left hd (mul_nonneg hL ht.le))
         _ ≤ B*t := by dsimp [B]; nlinarith [mul_nonneg (mul_nonneg hK ht.le) (sub_nonneg.mpr ht₁)]
  obtain ⟨i,hquad,hpos,hneg⟩ := charts p (sub hp.1)
    ((lower (min_le_left ..) (min_le_right ..)).trans_lt (rough.trans_lt small))
  obtain ⟨w,hw,hnear,hlow⟩ := witness i
  have hcmp := compare p hp w hw
  refine ⟨i,?_⟩
  cases hkind : kind i with
  | persistent =>
    rw [hkind] at hquad hlow
    have Lbig : L ≤ L+(B/β)*Z := le_add_of_nonneg_right (mul_nonneg (div_nonneg hB hβ.le) hZ')
    exact base_vertex_localization (g:=G) hc hK (hL.trans Lbig) hD ht.le
      (lower hquad.1 hquad.2) hnear (upper hlow.1 hlow.2)
      (hcmp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right Lbig ht.le) dist_nonneg)))
  | extraLeft =>
    rw [hkind] at hquad hlow
    apply at_extra (G:=G) (g:=gap H u) (h:=gap H v) hβ hb hB hL hZ' hc hK hD ht.le
      (hpos hkind) rough _ _ hcmp hquad hnear hlow
    · intro x
      rw [mix]
      linear_combination (gap H u x)*hab
    · exact (gap_difference_bound H u v w p).trans (mul_le_mul_of_nonneg_right hZ dist_nonneg)
  | extraRight =>
    rw [hkind] at hquad hlow
    apply at_extra (G:=G) (g:=gap H v) (h:=gap H u) hβ ha hB hL hZ' hc hK hD ht.le
      (hneg hkind) rough _ _ hcmp hquad hnear hlow
    · intro x
      rw [mix]
      linear_combination (gap H v x)*hab
    · have hz : ‖v.grad-u.grad‖ ≤ Z := by rwa [norm_sub_rev]
      exact (gap_difference_bound H v u w p).trans (mul_le_mul_of_nonneg_right hz dist_nonneg)

end Crossings.InterfaceLocalization
