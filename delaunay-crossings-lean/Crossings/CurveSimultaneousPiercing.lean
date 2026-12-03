-- Stable intersections of two faces along the common rear edge.
import Crossings.CircleGeometry
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace Crossings.CurveSimultaneousPiercing

open Set Metric Filter Topology Crossings.CircleGeometry
open scoped Matrix

abbrev Configuration := Fin 5 → Space

def frame (p : Configuration) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
  ![p 1 i - p 0 i, p 2 i - p 0 i, p 3 i - p 4 i] j

def rhs (p : Configuration) (i : Fin 3) : ℝ := p 3 i - p 0 i

def parameters (p : Configuration) : Fin 3 → ℝ :=
  (frame p).det⁻¹ • (frame p).cramer (rhs p)

theorem solve {p : Configuration} (hd : (frame p).det ≠ 0) :
    (frame p) *ᵥ (parameters p) = rhs p := by
  rw [parameters, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem face_equation (p : Configuration) (z : Fin 3 → ℝ) :
    (frame p) *ᵥ z = rhs p ↔
    AffineMap.lineMap (p 3) (p 4) (z 2) = p 0 + (z 0) • (p 1-p 0) + (z 1) • (p 2-p 0) := by
  constructor
  · intro he
    ext i
    have h := congrFun he i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frame, Matrix.of_apply] at h
    change ((p 1 i-p 0 i)*z 0+(p 2 i-p 0 i)*z 1+(p 3 i-p 4 i)*z 2) = _ at h
    rw [AffineMap.lineMap_apply_module]
    change (1-z 2)*p 3 i + z 2*p 4 i = p 0 i+z 0*(p 1 i-p 0 i)+z 1*(p 2 i-p 0 i)
    unfold rhs at h
    linarith
  · intro he
    funext i
    have h := congrArg (fun v : Space => v i) he
    rw [AffineMap.lineMap_apply_module] at h
    change (1-z 2)*p 3 i + z 2*p 4 i = p 0 i+z 0*(p 1 i-p 0 i)+z 1*(p 2 i-p 0 i) at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frame, Matrix.of_apply, rhs]
    change (p 1 i-p 0 i)*z 0+(p 2 i-p 0 i)*z 1+(p 3 i-p 4 i)*z 2=p 3 i-p 0 i
    linarith

private theorem continuous_frame : Continuous frame := by
  apply continuous_matrix
  intro i j
  fin_cases j <;> simp [frame] <;> fun_prop

private theorem continuous_rhs : Continuous rhs := by
  apply continuous_pi
  intro i
  unfold rhs
  fun_prop

def Strict (z : Fin 3 → ℝ) : Prop :=
  0 < z 0 ∧ 0 < z 1 ∧ z 0+z 1<1 ∧ 0<z 2 ∧ z 2<1

theorem stable_face {p : Configuration} {z : Fin 3 → ℝ}
    (hd : (frame p).det ≠ 0) (hz : Strict z) (he : (frame p) *ᵥ z = rhs p) :
    ∃ r > (0:ℝ), ∀ q : Configuration, (∀ i, dist (q i) (p i) < r) →
      Strict (parameters q) ∧
      AffineMap.lineMap (q 3) (q 4) (parameters q 2) =
        q 0 + parameters q 0 • (q 1-q 0) + parameters q 1 • (q 2-q 0) := by
  have hdet := continuous_frame.matrix_det
  have hpar : ContinuousAt parameters p :=
    (hdet.continuousAt.inv₀ hd).smul (continuous_frame.matrix_cramer continuous_rhs).continuousAt
  have hz' : parameters p = z := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)) ((solve hd).trans he.symm)
  have openStrict : IsOpen {v : Fin 3 → ℝ | Strict v} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 2) continuous_const))))
  have parEv : ∀ᶠ q in 𝓝 p, Strict (parameters q) := hpar.tendsto (openStrict.mem_nhds (hz' ▸ hz))
  have detEv : ∀ᶠ q in 𝓝 p, (frame q).det ≠ 0 := hdet.continuousAt.eventually_ne hd
  have ev := parEv.and detEv
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨r,hr,fun q hq => ?_⟩
  have close : q ∈ ball p r := by
    rw [ball_pi _ hr]
    exact fun i _ => hq i
  exact ⟨(hs close).1, (face_equation _ _).mp (solve (hs close).2)⟩

theorem two_faces {x : Fin 4 → Space} (full : AffineIndependent ℝ x) {u v : Space}
    {z w : Fin 3 → ℝ} (sz : Strict z) (sw : Strict w)
    (hf : AffineMap.lineMap u v (z 2) = x 0 + z 0 • (x 1-x 0) + z 1 • (x 2-x 0))
    (hg : AffineMap.lineMap u v (w 2) = x 0 + w 0 • (x 1-x 0) + w 1 • (x 3-x 0)) :
    (openSegment ℝ u v ∩ interior (convexHull ℝ (range x))).Nonempty := by
  let b : AffineBasis (Fin 4) ℝ Space := ⟨x,full,
    full.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace])⟩
  let a : Fin 4 → ℝ := ![(2-z 0-z 1-w 0-w 1)/2,(z 0+w 0)/2,z 1/2,w 1/2]
  have ha : ∑ i, a i = 1 := by
    simp [a,Fin.sum_univ_four]
    ring
  have pos (i) : 0 < a i := by
    rcases sz with ⟨hz,hb,hs,_⟩
    rcases sw with ⟨hw,hc,ht,_⟩
    fin_cases i <;> simp [a] <;> linarith
  let q := Finset.univ.affineCombination ℝ x a
  have hq : q ∈ interior (convexHull ℝ (range x)) := by
    change q ∈ interior (convexHull ℝ (range b))
    rw [b.interior_convexHull]
    intro i
    change 0 < b.coord i (Finset.univ.affineCombination ℝ b a)
    simpa only [b.coord_apply_combination_of_mem (Finset.mem_univ _) ha] using pos i
  refine ⟨q,?_,hq⟩
  have hmid : q = AffineMap.lineMap u v ((z 2+w 2)/2) := by
    calc
      q = (1/2:ℝ) • (AffineMap.lineMap u v (z 2)) + (1/2:ℝ) • (AffineMap.lineMap u v (w 2)) := by
        rw [hf,hg]
        dsimp only [q]
        rw [Finset.univ.affineCombination_eq_linear_combination x a ha]
        simp only [Fin.sum_univ_four]
        dsimp [a]
        module
      _ = _ := by simp only [AffineMap.lineMap_apply_module]; module
  rw [hmid]
  apply lineMap_mem_openSegment
  rcases sz with ⟨_,_,_,hl,hr⟩
  rcases sw with ⟨_,_,_,hl',hr'⟩
  constructor <;> linarith

theorem common_radius {p : Configuration} {z : Fin 3 → ℝ}
    (hd : (frame p).det ≠ 0) (hz : Strict z) (he : (frame p) *ᵥ z = rhs p) :
    ∃ r > (0:ℝ), ∀ a ∈ ball (p 0) r, ∀ b ∈ ball (p 1) r,
      ∀ f ∈ ball (p 2) r, ∀ g ∈ ball (p 2) r,
      AffineIndependent ℝ (![a,b,f,g] : Fin 4 → Space) →
      ∀ u ∈ ball (p 3) r, ∀ v ∈ ball (p 4) r,
      (openSegment ℝ u v ∩ interior (convexHull ℝ (range (![a,b,f,g] : Fin 4 → Space)))).Nonempty := by
  obtain ⟨r,hr,each⟩ := stable_face hd hz he
  refine ⟨r,hr,fun a ha b hb f hf g hg ind u hu v hv => ?_⟩
  have pierce (c : Space) (hc : c ∈ ball (p 2) r) := each ![a,b,c,u,v]
    (by intro i; fin_cases i <;> first | exact ha | exact hb | exact hc | exact hu | exact hv)
  obtain ⟨hz',eq₁⟩ := pierce f hf
  obtain ⟨hw',eq₂⟩ := pierce g hg
  exact two_faces ind hz' hw' eq₁ eq₂

theorem endpoint_balls (A B F : Space) {K : Set Space}
    (ind : LinearIndependent ℝ ![B-A,F-A]) {α β : ℝ} (ha : 0<α) (hb : 0<β) (hs : α+β<1)
    (inside : A+α • (B-A)+β • (F-A) ∈ interior K) :
    ∃ u v : Space, ∃ r > (0:ℝ), ball u r ⊆ interior K ∧ ball v r ⊆ interior K ∧
      Disjoint (ball u r) (ball v r) ∧
      ∀ a ∈ ball A r, ∀ b ∈ ball B r, ∀ f ∈ ball F r, ∀ g ∈ ball F r,
        AffineIndependent ℝ (![a,b,f,g] : Fin 4 → Space) →
        ∀ x ∈ ball u r, ∀ y ∈ ball v r,
        (openSegment ℝ x y ∩ interior (convexHull ℝ (range (![a,b,f,g] : Fin 4 → Space)))).Nonempty := by
  let m := A+α • (B-A)+β • (F-A)
  let M := Submodule.span ℝ (range (![B-A,F-A] : Fin 2 → Space))
  obtain ⟨d,hd⟩ : ∃ d : Space, d ∉ M := by
    by_contra! hall
    have ht : M = ⊤ := top_unique (fun d _ => hall d)
    have hdim := finrank_span_eq_card ind
    change Module.finrank ℝ M = Fintype.card (Fin 2) at hdim
    rw [ht,finrank_top] at hdim
    norm_num [finrank_euclideanSpace] at hdim
  have hd0 : d ≠ 0 := fun he => hd (he ▸ M.zero_mem)
  have contP : Continuous (fun t : ℝ => m+t • d) := by fun_prop
  have contM : Continuous (fun t : ℝ => m-t • d) := by fun_prop
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), m+t • d ∈ interior K :=
    contP.continuousAt.tendsto (isOpen_interior.mem_nhds (by simpa [m] using inside))
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), m-t • d ∈ interior K :=
    contM.continuousAt.tendsto (isOpen_interior.mem_nhds (by simpa [m] using inside))
  obtain ⟨t,⟨hu,hv⟩,ht⟩ := (((hp.and hn).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t)).exists
  let u := m+t • d
  let v := m-t • d
  have diff : u-v=(2*t) • d := by dsimp only [u,v]; module
  have dt : (2*t:ℝ) ≠ 0 := by positivity
  have hsep : u≠v := by
    intro e
    exact (smul_ne_zero dt hd0) (diff.symm.trans (sub_eq_zero.mpr e))
  let p : Configuration := ![A,B,F,u,v]
  have det_ne : (frame p).det ≠ 0 := by
    rw [←isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
      Matrix.mulVec_injective_iff]
    let cols : Fin 3 → Space := Fin.snoc (![B-A,F-A] : Fin 2 → Space) (u-v)
    have independent : LinearIndependent ℝ cols := by
      apply linearIndependent_finSnoc.mpr
      refine ⟨ind,?_⟩
      rw [diff]
      intro absent
      have back := M.smul_mem ((2*t)⁻¹) absent
      rw [smul_smul,inv_mul_cancel₀ dt,one_smul] at back
      exact hd back
    let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
    change LinearIndependent ℝ (frame p).col
    have hm : (frame p).col = e ∘ cols := by
      funext j i
      fin_cases j <;> rfl
    rw [hm]
    exact (e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)).mpr independent
  let z : Fin 3 → ℝ := ![α,β,1/2]
  have zpos : Strict z := ⟨ha,hb,hs,by norm_num [z],by norm_num [z]⟩
  have equation : (frame p) *ᵥ z = rhs p := by
    apply (face_equation _ _).mpr
    change AffineMap.lineMap u v (1/2) = m
    rw [AffineMap.lineMap_apply_module]
    dsimp only [u,v]
    module
  obtain ⟨δ,hδ,hit⟩ := common_radius det_ne zpos equation
  obtain ⟨r₁,h₁,B₁⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  obtain ⟨r₂,h₂,B₂⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
  let r := min (dist u v/2) (min δ (min r₁ r₂))
  have hr : 0 < r := lt_min (by positivity [dist_pos.mpr hsep]) (lt_min hδ (lt_min h₁ h₂))
  have small : r ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have sr₁ : r ≤ r₁ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have sr₂ : r ≤ r₂ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨u,v,r,hr,(ball_subset_ball sr₁).trans B₁,(ball_subset_ball sr₂).trans B₂,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have dis := dist_triangle u x v
    rw [dist_comm u x] at dis
    have bound : r ≤ dist u v / 2 := min_le_left ..
    linarith [mem_ball.mp hx,mem_ball.mp hy]
  · intro a ha b hb f hf g hg full x hx y hy
    exact hit a (ball_subset_ball small ha) b (ball_subset_ball small hb)
      f (ball_subset_ball small hf) g (ball_subset_ball small hg) full
      x (ball_subset_ball small hx) y (ball_subset_ball small hy)

end Crossings.CurveSimultaneousPiercing
