-- Two rows of witnesses around a transverse contact slice.
import Crossings.SliceWindow
import Crossings.InterfaceCone
import Mathlib.Analysis.Convex.Combination

noncomputable section

namespace Crossings.SliceEnclosure

open Set Metric Crossings.SupportSlopes Crossings.SliceWindow

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def scaled (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] W) (q : E) (t : ℝ) : E →ᵃ[ℝ] ℝ × W where
  toFun p := ((x p-x q)/t, y p-y q)
  linear := (t⁻¹ • x).prod y
  map_vadd' p v := by
    ext <;> simp [div_eq_inv_mul, mul_add, mul_sub] <;> abel

theorem in_scaled_ball (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] W) (q : E) {t r : ℝ}
    (ht : 0<t) (p : E) :
    p ∈ box x y q r t ↔ scaled x y q t p ∈ closedBall 0 r := by
  change (|x p-x q| ≤ r*t ∧ ‖y p-y q‖ ≤ r) ↔
    dist (((x p-x q)/t, y p-y q) : ℝ×W) 0 ≤ r
  simp [dist_eq_norm, abs_of_pos ht, div_le_iff₀ ht]

theorem injective_scaled (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] W)
    (hinj : Function.Injective (x.prod y)) (q : E) {t : ℝ} (ht : t≠0) :
    Function.Injective (scaled x y q t) := by
  intro p w he
  have h1 : (x p-x q)/t = (x w-x q)/t := congrArg Prod.fst he
  have h2 : y p-y q=y w-y q := congrArg Prod.snd he
  apply hinj
  ext
  · exact sub_left_inj.mp ((div_left_inj' ht).mp h1)
  · exact sub_left_inj.mp h2

theorem enclosure (x : E →ₗ[ℝ] ℝ) (y : E →ₗ[ℝ] W)
    (hinj : Function.Injective (x.prod y)) (q : E) {t r ε : ℝ} (ht : 0<t)
    (hr : 0<r) (hr₁ : r ≤ 1) (F : Set W) (T : Set E) (hT : T.Finite)
    (hf : closedBall (0:W) r ⊆ convexHull ℝ F)
    (sites : ∀ a ∈ ({-1,1} : Set ℝ), ∀ w ∈ F,
      ∃ p ∈ T, ‖(a,w) - scaled x y q t p‖ ≤ ε) :
    box x y q (r-ε) t ⊆ convexHull ℝ T := by
  let B := ({-1,1} : Set ℝ) ×ˢ F
  let f := scaled x y q t
  have nominal : closedBall (0 : ℝ×W) r ⊆ convexHull ℝ B := by
    rw [show B = _ from rfl,convexHull_prod,convexHull_pair,
      segment_eq_Icc (show (-1:ℝ) ≤ 1 by norm_num)]
    intro p hp
    change dist p 0 ≤ r at hp
    rw [Prod.dist_eq,max_le_iff] at hp
    refine ⟨?_,hf hp.2⟩
    change -1 ≤ p.1 ∧ p.1 ≤ 1
    have he : |p.1| ≤ r := by simpa only [Real.dist_eq,Prod.fst_zero,sub_zero] using hp.1
    have hh := abs_le.mp he
    exact ⟨by linarith [hh.1],hh.2.trans hr₁⟩
  have pert := closedBall_subset_convexHull_of_perturbation hr (hT.image f) nominal (ε:=ε)
    (by
      rintro ⟨a,w⟩ ⟨ha,hw⟩
      obtain ⟨p,hp,hclose⟩ := sites a ha w hw
      exact ⟨f p,mem_image_of_mem _ hp,hclose⟩)
  intro p hp
  have hmem := pert ((in_scaled_ball x y q ht p).mp hp)
  rw [← AffineMap.image_convexHull] at hmem
  obtain ⟨u,hu,hu'⟩ := hmem
  exact (injective_scaled x y hinj q ht.ne' hu') ▸ hu

theorem interior_enclosure {x : E →ₗ[ℝ] ℝ} {y : E →ₗ[ℝ] W}
    (cx : Continuous x) (cy : Continuous y) (q : E) {t ρ : ℝ} (ht : 0<t) (hr : 0<ρ)
    {S : Set E} (hull : box x y q (2*ρ) t ⊆ convexHull ℝ S) :
    box x y q ρ t ⊆ interior (convexHull ℝ S) := by
  let U := {p | |x p-x q| < 2*ρ*t ∧ ‖y p-y q‖ < 2*ρ}
  have ho : IsOpen U := (isOpen_lt (cx.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (cy.sub continuous_const).norm continuous_const)
  have hh : U ⊆ convexHull ℝ S := fun p hp => hull ⟨hp.1.le,hp.2.le⟩
  intro p hp
  exact (ho.subset_interior_iff.mpr hh) ⟨lt_of_le_of_lt hp.1 (by nlinarith [mul_pos hr ht]),
    lt_of_le_of_lt hp.2 (by linarith)⟩

end Crossings.SliceEnclosure
