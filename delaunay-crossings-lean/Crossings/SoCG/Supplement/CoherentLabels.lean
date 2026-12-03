-- Dependence of the choice of diagonal on the labels of cospherical sites.
import Crossings.SoCG.Supplement.Base

noncomputable section
namespace Crossings.SoCG.CoherentLabels
open Set Function Metric Crossings Crossings.SoCG

section GeneralPosition
open CoherentMeasurable
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d n : ℕ}

omit [FiniteDimensional ℝ E] in
theorem lower_add_const (x : Fin n → E) (y : Fin n → ℝ) (c : ℝ) (I : Finset (Fin n)) :
    Lower x (fun i => y i + c) I ↔ Lower x y I := by
  constructor
  · rintro ⟨f, hb, he⟩
    refine ⟨f - AffineMap.const ℝ E c, fun i => ?_, fun i hi => ?_⟩
    · have h := hb i
      show f (x i) - c ≤ y i
      linarith
    · have h := he i hi
      show f (x i) - c = y i
      linarith
  · rintro ⟨f, hb, he⟩
    refine ⟨f + AffineMap.const ℝ E c, fun i => ?_, fun i hi => ?_⟩
    · have h := hb i
      show f (x i) + c ≤ y i + c
      linarith
    · have h := he i hi
      show f (x i) + c = y i + c
      linarith

omit [FiniteDimensional ℝ E] in

theorem weights_zero (x : Fin n → E) :
    Weighted.weights original 0 x = fun i => original x i + 1 := by
  funext i
  simp [Weighted.weights]

theorem first_zero_of_general (hd : Module.finrank ℝ E = d) (x : Fin n → E)
    (gp : ∀ I : Finset (Fin n), I.card = d+1 → AffineIndependent ℝ (fun i : I => x i) →
      Lower x (original x) I → ∀ j ∉ I, ¬ Lower x (original x) (insert j I)) :
    first d (CoherentSelection.existsGood hd) x = 0 := by
  classical
  have g0 : Good d 0 x := by
    intro I card ind low
    change Lower x (Weighted.weights original 0 x) I at low
    rw [weights_zero] at low
    have low' : Lower x (original x) I := (lower_add_const x (original x) 1 I).mp low
    refine ⟨low', fun j hj hl => gp I card ind low' j hj ?_⟩
    change Lower x (Weighted.weights original 0 x) (insert j I) at hl
    rw [weights_zero] at hl
    exact (lower_add_const x (original x) 1 (insert j I)).mp hl
  exact (Nat.find_eq_zero _).mpr g0

theorem indices_of_general (hd : Module.finrank ℝ E = d) (x : Fin n → E)
    (gp : ∀ I : Finset (Fin n), I.card = d+1 → AffineIndependent ℝ (fun i : I => x i) →
      Lower x (original x) I → ∀ j ∉ I, ¬ Lower x (original x) (insert j I))
    (I : Finset (Fin n)) :
    I ∈ CoherentSelection.indices hd x ↔
      I.card = d+1 ∧ AffineIndependent ℝ (fun i : I => x i) ∧ Lower x (original x) I := by
  rw [CoherentSelection.indices, members_iff, first_zero_of_general hd x gp]
  change _ ∧ _ ∧ Lower x (Weighted.weights original 0 x) I ↔ _
  rw [weights_zero, lower_add_const]

end GeneralPosition

abbrev P := EuclideanSpace ℝ (Fin 2)
def vec (a b : ℝ) : P := WithLp.toLp 2 ![a, b]

theorem physical_count {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d n : ℕ}
    (hd : Module.finrank ℝ E = d) (V : Set E) (x : Fin n → E) (S : Set E) :
    (SegmentCount.hits ((CoherentSelection.rule V hd).cells n x)
        (fun s => interior (WindowWalk.simplex s)) S).card =
      (SegmentCount.hits (CoherentSelection.indices hd x)
        (fun I => interior (convexHull ℝ (x '' (I : Set (Fin n))))) S).card := by
  classical
  have himg : SegmentCount.hits ((CoherentSelection.rule V hd).cells n x)
        (fun s => interior (WindowWalk.simplex s)) S =
      (SegmentCount.hits (CoherentSelection.indices hd x)
        (fun I => interior (convexHull ℝ (x '' (I : Set (Fin n))))) S).image
        (fun I => MeasurableSimplices.sampledVertices I x) := by
    ext s
    constructor
    · intro hs
      have h1 := Finset.mem_filter.mp hs
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h1.1
      refine Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨hI, ?_⟩, rfl⟩
      simpa only [WindowWalk.simplex, MeasurableSimplices.sampledVertices, Finset.coe_image]
        using h1.2
    · intro hs
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hs
      have h1 := Finset.mem_filter.mp hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨I, h1.1, rfl⟩, ?_⟩
      simpa only [WindowWalk.simplex, MeasurableSimplices.sampledVertices, Finset.coe_image]
        using h1.2
  rw [himg, Finset.card_image_of_injOn]
  intro I hI J hJ e
  exact (CoherentSelection.indices_unique (hd := hd) (x := x))
    (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hJ).1 e

theorem mem_interior_of_weights {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} (u : Fin 3 → F) (hu : ∀ i, u i ∈ S) (w : F → Fin 3 → ℝ) (hw : Continuous w)
    (hsum : ∀ q, ∑ i, w q i = 1) (hrec : ∀ q, ∑ i, w q i • u i = q) {p : F}
    (hp : ∀ i, 0 < w p i) : p ∈ interior (convexHull ℝ S) := by
  let V : Set F := ⋂ i, {q | 0 < w q i}
  have hopen : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp hw)
  have hsub : V ⊆ convexHull ℝ S := by
    intro q hq
    have hq' : ∀ i, 0 < w q i := fun i => Set.mem_iInter.mp hq i
    have key := (convex_convexHull ℝ S).sum_mem (t := Finset.univ) (fun i _ => (hq' i).le)
      (hsum q) (fun i _ => subset_convexHull ℝ S (hu i))
    rwa [hrec q] at key
  exact interior_maximal hsub hopen (Set.mem_iInter.mpr hp)

def a : P := vec (1/10) (1/5)
def b : P := vec (3/10) (1/5)
def pL : P := vec (3/20) (1/5)
def pR : P := vec (1/4) (1/5)
theorem pL_seg : pL ∈ segment ℝ a b :=
  ⟨3/4, 1/4, by norm_num, by norm_num, by norm_num,
    by ext i; fin_cases i <;> norm_num [pL, a, b, vec]⟩
theorem pR_seg : pR ∈ segment ℝ a b :=
  ⟨1/4, 3/4, by norm_num, by norm_num, by norm_num,
    by ext i; fin_cases i <;> norm_num [pR, a, b, vec]⟩

private theorem possibilities : ∀ I : Finset (Fin 4), I.card=3 → ¬(0∈I ∧ 2∈I) →
    I={0,1,3} ∨ I={1,2,3} := by decide

namespace Orig
open CoherentMeasurable
def x : Fin 4 → P := ![vec 0 0, vec 1 0, vec 1 1, vec 0 1]
def T : Finset (Fin 4) := {0, 1, 3}
def U : Finset (Fin 4) := {1, 2, 3}
theorem dim : Module.finrank ℝ P = 2 := by simp [P]

private theorem spanned (u v w : Fin 4) (I : Finset (Fin 4)) (hu : u∈I) (hv : v∈I) (hw : w∈I)
    (coords : ∀ q : P, ∃ a b : ℝ, a • (x v-x u)+b • (x w-x u)+x u=q) :
    affineSpan ℝ (x '' (I:Set (Fin 4)))=⊤ := by
  let S := affineSpan ℝ (x '' (I:Set (Fin 4)))
  have m i (hi : i∈I) : x i∈S := subset_affineSpan ℝ _ ⟨i,hi,rfl⟩
  apply top_unique
  intro q _
  obtain ⟨a,b,eq⟩ := coords q
  rw [←eq]
  apply S.vadd_mem_of_mem_direction _ (m u hu)
  exact S.direction.add_mem (S.direction.smul_mem a (S.vsub_mem_direction (m v hv) (m u hu)))
    (S.direction.smul_mem b (S.vsub_mem_direction (m w hw) (m u hu)))

private theorem spT : affineSpan ℝ (x '' (T:Set (Fin 4)))=⊤ := by
  apply spanned 0 1 3 T (by decide) (by decide) (by decide)
  intro q
  refine ⟨q 0,q 1,?_⟩
  ext i;fin_cases i <;> simp [x,vec]

private theorem spU : affineSpan ℝ (x '' (U:Set (Fin 4)))=⊤ := by
  apply spanned 2 3 1 U (by decide) (by decide) (by decide)
  intro q
  refine ⟨1-q 0,1-q 1,?_⟩
  ext i;fin_cases i <;> simp [x,vec]

abbrev selected := CoherentSelection.indices dim x
private abbrev H := CoherentSelection.score dim x

private theorem even_split : H 1+H 3 ≤ H 0+H 2 := by
  let k := first 2 (CoherentSelection.existsGood dim) x
  let r := 1/((k:ℝ)+1)
  have pos : 0<r := by dsimp [r];positivity
  have small : r≤1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have diff : 0 ≤ r*(1-r)*(1+r^2) := by positivity
  change weights k x 1+weights k x 3 ≤ weights k x 0+weights k x 2
  norm_num [weights,Weighted.weights,original,x,vec,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have h : 1+r^2+(1+r^4) ≤ r+(2+r^3) := by nlinarith only [diff]
  simpa [r,div_pow] using h

private def supportT := affine (vec (H 1-H 0) (H 3-H 0),H 0)
private def supportU := affine (vec (H 2-H 3) (H 2-H 1),H 1+H 3-H 2)
private theorem evalT :
    (∀ i∈T,supportT (x i)=H i) ∧ supportT (x 2)=H 1+H 3-H 0 := by
  constructor
  · intro i hi;fin_cases i <;> norm_num [T] at hi <;>
      simp [supportT,eval_affine,x,vec,PiLp.inner_apply,Fin.sum_univ_two]
  · simp [supportT,eval_affine,x,vec,PiLp.inner_apply,Fin.sum_univ_two];ring

private theorem evalU :
    (∀ i∈U,supportU (x i)=H i) ∧ supportU (x 0)=H 1+H 3-H 2 := by
  constructor
  · intro i hi;fin_cases i <;> norm_num [U] at hi <;>
      simp [supportU,eval_affine,x,vec,PiLp.inner_apply,Fin.sum_univ_two]
    ring
  · simp [supportU,eval_affine,x,vec,PiLp.inner_apply,Fin.sum_univ_two]

private theorem memT : T∈selected := by
  apply (members_iff _ _ _ _).mpr
  have card : T.card=2+1 := by decide
  refine ⟨card,CoherentApplication.independent_of_solid dim card spT,supportT,?_,evalT.1⟩
  intro i
  by_cases hi : i∈T
  · exact (evalT.1 i hi).le
  · have eq : i=2 := by fin_cases i <;> norm_num [T] at *
    rw [eq,evalT.2];linarith [even_split]

private theorem memU : U∈selected := by
  apply (members_iff _ _ _ _).mpr
  have card : U.card=2+1 := by decide
  refine ⟨card,CoherentApplication.independent_of_solid dim card spU,supportU,?_,evalU.1⟩
  intro i
  by_cases hi : i∈U
  · exact (evalU.1 i hi).le
  · have eq : i=0 := by fin_cases i <;> norm_num [U] at *
    rw [eq,evalU.2];linarith [even_split]

private theorem strict_split : H 1+H 3 < H 0+H 2 := by
  refine even_split.lt_of_ne (fun e => ?_)
  apply (CoherentSelection.stable memT).2 2 (by decide)
  refine ⟨supportT,?_,?_⟩
  · intro i
    by_cases hi : i∈T
    · exact (evalT.1 i hi).le
    · have eq : i=2 := by fin_cases i <;> norm_num [T] at *
      rw [eq,evalT.2];linarith
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|inside
    · rw [evalT.2];linarith
    · exact evalT.1 i inside

private theorem parallelogram (f : P →ᵃ[ℝ] ℝ) : f (x 0)+f (x 2)=f (x 1)+f (x 3) := by
  have e : AffineMap.lineMap (x 0) (x 2) (1/2:ℝ)=AffineMap.lineMap (x 1) (x 3) (1/2:ℝ) := by
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module];ext i;fin_cases i <;> norm_num [x,vec]
  have h := (f.apply_lineMap (x 0) (x 2) (1/2:ℝ)).symm.trans ((congrArg f e).trans (f.apply_lineMap (x 1) (x 3) (1/2:ℝ)))
  simp only [AffineMap.lineMap_apply_module,smul_eq_mul] at h
  linarith

theorem exact_diagonal : selected={T,U} := by
  ext I
  constructor
  · intro hi
    obtain ⟨card,_,f,below,hon⟩ := (members_iff _ _ _ _).mp hi
    have missing : ¬(0∈I ∧ 2∈I) := by
      rintro ⟨z,y⟩
      have eq := parallelogram f
      rw [hon 0 z,hon 2 y] at eq
      linarith [below 1,below 3,strict_split]
    simpa [T, U] using possibilities I card missing
  · intro hi
    rcases Finset.mem_insert.mp hi with rfl|one
    · exact memT
    · exact Finset.mem_singleton.mp one ▸ memU

theorem U_halfplane : ∀ p ∈ convexHull ℝ (x '' (U : Set (Fin 4))), 1 ≤ p 0 + p 1 := by
  intro p hp
  have hconv : Convex ℝ {q : P | 1 ≤ q 0 + q 1} := by
    intro u hu v hv s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    have e0 : (s • u + t • v) 0 = s * u 0 + t * v 0 := by simp
    have e1 : (s • u + t • v) 1 = s * u 1 + t * v 1 := by simp
    rw [e0, e1]
    nlinarith
  refine convexHull_min ?_ hconv hp
  rintro _ ⟨i, hi, rfl⟩
  simp only [Set.mem_ofPred_eq]
  fin_cases i <;> norm_num [U] at hi <;> norm_num [x, vec]

theorem T_interior : pR ∈ interior (convexHull ℝ (x '' (T : Set (Fin 4)))) := by
  refine mem_interior_of_weights ![x 0, x 1, x 3] ?_ (fun q => ![1 - q 0 - q 1, q 0, q 1])
    (by fun_prop) ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [⟨0, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨1, Finset.mem_coe.mpr (by decide), rfl⟩,
      ⟨3, Finset.mem_coe.mpr (by decide), rfl⟩]
  · intro q; simp [Fin.sum_univ_three] <;> ring
  · intro q; ext j; fin_cases j <;> simp [Fin.sum_univ_three, x, vec] <;> ring
  · intro i; fin_cases i <;> norm_num [pR, vec]

theorem count_one :
    (SegmentCount.hits selected (fun I => interior (convexHull ℝ (x '' (I : Set (Fin 4)))))
      (segment ℝ a b)) = {T} := by
  classical
  rw [exact_diagonal]
  unfold SegmentCount.hits
  ext I
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hit⟩
    · rfl
    · exfalso
      obtain ⟨p, hpU, hps⟩ := hit
      have h1 := U_halfplane p (interior_subset hpU)
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hps
      norm_num [a, b, vec] at h1
      nlinarith
  · rintro rfl
    exact ⟨Or.inl rfl, pR, T_interior, pR_seg⟩
end Orig

namespace Relab
open CoherentMeasurable
def x : Fin 4 → P := ![vec 1 0, vec 1 1, vec 0 1, vec 0 0]
def T : Finset (Fin 4) := {0, 1, 3}
def U : Finset (Fin 4) := {1, 2, 3}
theorem dim : Module.finrank ℝ P = 2 := by simp [P]

theorem same_sites : range x = range Orig.x := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private theorem spanned (u v w : Fin 4) (I : Finset (Fin 4)) (hu : u∈I) (hv : v∈I) (hw : w∈I)
    (coords : ∀ q : P, ∃ a b : ℝ, a • (x v-x u)+b • (x w-x u)+x u=q) :
    affineSpan ℝ (x '' (I:Set (Fin 4)))=⊤ := by
  let S := affineSpan ℝ (x '' (I:Set (Fin 4)))
  have m i (hi : i∈I) : x i∈S := subset_affineSpan ℝ _ ⟨i,hi,rfl⟩
  apply top_unique
  intro q _
  obtain ⟨a,b,eq⟩ := coords q
  rw [←eq]
  apply S.vadd_mem_of_mem_direction _ (m u hu)
  exact S.direction.add_mem (S.direction.smul_mem a (S.vsub_mem_direction (m v hv) (m u hu)))
    (S.direction.smul_mem b (S.vsub_mem_direction (m w hw) (m u hu)))

private theorem spT : affineSpan ℝ (x '' (T:Set (Fin 4)))=⊤ := by
  apply spanned 3 0 1 T (by decide) (by decide) (by decide)
  intro q
  refine ⟨q 0 - q 1, q 1, ?_⟩
  ext i;fin_cases i <;> simp [x,vec]

private theorem spU : affineSpan ℝ (x '' (U:Set (Fin 4)))=⊤ := by
  apply spanned 3 2 1 U (by decide) (by decide) (by decide)
  intro q
  refine ⟨q 1 - q 0, q 0, ?_⟩
  ext i;fin_cases i <;> simp [x,vec]

abbrev selected := CoherentSelection.indices dim x
private abbrev H := CoherentSelection.score dim x

private theorem even_split : H 1+H 3 ≤ H 0+H 2 := by
  set k := first 2 (CoherentSelection.existsGood dim) x with hk
  have e0 : H 0 = ‖x 0‖^2 + (1/((k:ℝ)+1))^1 := rfl
  have e1 : H 1 = ‖x 1‖^2 + (1/((k:ℝ)+1))^2 := rfl
  have e2 : H 2 = ‖x 2‖^2 + (1/((k:ℝ)+1))^3 := rfl
  have e3 : H 3 = ‖x 3‖^2 + (1/((k:ℝ)+1))^4 := rfl
  have n0 : ‖x 0‖^2 = 1 := by norm_num [x, vec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have n1 : ‖x 1‖^2 = 2 := by norm_num [x, vec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have n2 : ‖x 2‖^2 = 1 := by norm_num [x, vec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have n3 : ‖x 3‖^2 = 0 := by norm_num [x, vec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hr : 0 < 1/((k:ℝ)+1) := by positivity
  have hr1 : 1/((k:ℝ)+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  rw [e0, e1, e2, e3, n0, n1, n2, n3]
  generalize 1/((k:ℝ)+1) = r at hr hr1 ⊢
  have key : 0 ≤ r * (1 - r) * (1 + r^2) :=
    mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hr1)) (by positivity)
  nlinarith [key]

private def supportT := affine (vec (H 0-H 3) (H 1-H 0),H 3)

private def supportU := affine (vec (H 1-H 2) (H 2-H 3),H 3)

private theorem evalT :
    (∀ i∈T,supportT (x i)=H i) ∧ supportT (x 2)=H 1+H 3-H 0 := by
  constructor
  · intro i hi;fin_cases i <;> norm_num [T] at hi <;>
      simp [supportT,eval_affine,x,vec,PiLp.inner_apply,Fin.sum_univ_two] <;> ring
  · simp [supportT,eval_affine,x,vec,PiLp.inner_apply,Fin.sum_univ_two]; ring

private theorem evalU :
    (∀ i∈U,supportU (x i)=H i) ∧ supportU (x 0)=H 1+H 3-H 2 := by
  constructor
  · intro i hi;fin_cases i <;> norm_num [U] at hi <;>
      simp [supportU,eval_affine,x,vec,PiLp.inner_apply,Fin.sum_univ_two] <;> ring
  · simp [supportU,eval_affine,x,vec,PiLp.inner_apply,Fin.sum_univ_two]; ring

private theorem memT : T∈selected := by
  apply (members_iff _ _ _ _).mpr
  have card : T.card=2+1 := by decide
  refine ⟨card,CoherentApplication.independent_of_solid dim card spT,supportT,?_,evalT.1⟩
  intro i
  by_cases hi : i∈T
  · exact (evalT.1 i hi).le
  · have eq : i=2 := by fin_cases i <;> norm_num [T] at *
    rw [eq,evalT.2];linarith [even_split]

private theorem memU : U∈selected := by
  apply (members_iff _ _ _ _).mpr
  have card : U.card=2+1 := by decide
  refine ⟨card,CoherentApplication.independent_of_solid dim card spU,supportU,?_,evalU.1⟩
  intro i
  by_cases hi : i∈U
  · exact (evalU.1 i hi).le
  · have eq : i=0 := by fin_cases i <;> norm_num [U] at *
    rw [eq,evalU.2];linarith [even_split]

private theorem strict_split : H 1+H 3 < H 0+H 2 := by
  refine even_split.lt_of_ne (fun e => ?_)
  apply (CoherentSelection.stable memT).2 2 (by decide)
  refine ⟨supportT,?_,?_⟩
  · intro i
    by_cases hi : i∈T
    · exact (evalT.1 i hi).le
    · have eq : i=2 := by fin_cases i <;> norm_num [T] at *
      rw [eq,evalT.2];linarith
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|inside
    · rw [evalT.2];linarith
    · exact evalT.1 i inside

private theorem parallelogram (f : P →ᵃ[ℝ] ℝ) : f (x 0)+f (x 2)=f (x 1)+f (x 3) := by
  have e : AffineMap.lineMap (x 0) (x 2) (1/2:ℝ)=AffineMap.lineMap (x 1) (x 3) (1/2:ℝ) := by
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module];ext i;fin_cases i <;> norm_num [x,vec]
  have h := (f.apply_lineMap (x 0) (x 2) (1/2:ℝ)).symm.trans ((congrArg f e).trans (f.apply_lineMap (x 1) (x 3) (1/2:ℝ)))
  simp only [AffineMap.lineMap_apply_module,smul_eq_mul] at h
  linarith

theorem exact_diagonal : selected={T,U} := by
  ext I
  constructor
  · intro hi
    obtain ⟨card,_,f,below,hon⟩ := (members_iff _ _ _ _).mp hi
    have missing : ¬(0∈I ∧ 2∈I) := by
      rintro ⟨z,y⟩
      have eq := parallelogram f
      rw [hon 0 z,hon 2 y] at eq
      linarith [below 1,below 3,strict_split]
    simpa [T, U] using possibilities I card missing
  · intro hi
    rcases Finset.mem_insert.mp hi with rfl|one
    · exact memT
    · exact Finset.mem_singleton.mp one ▸ memU

theorem T_interior : pR ∈ interior (convexHull ℝ (x '' (T : Set (Fin 4)))) := by

  refine mem_interior_of_weights ![x 0, x 1, x 3] ?_ (fun q => ![q 0 - q 1, q 1, 1 - q 0])
    (by fun_prop) ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [⟨0, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨1, Finset.mem_coe.mpr (by decide), rfl⟩,
      ⟨3, Finset.mem_coe.mpr (by decide), rfl⟩]
  · intro q; simp [Fin.sum_univ_three] <;> ring
  · intro q; ext j; fin_cases j <;> simp [Fin.sum_univ_three, x, vec] <;> ring
  · intro i; fin_cases i <;> norm_num [pR, vec]

theorem U_interior : pL ∈ interior (convexHull ℝ (x '' (U : Set (Fin 4)))) := by

  refine mem_interior_of_weights ![x 1, x 2, x 3] ?_ (fun q => ![q 0, q 1 - q 0, 1 - q 1])
    (by fun_prop) ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [⟨1, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨2, Finset.mem_coe.mpr (by decide), rfl⟩,
      ⟨3, Finset.mem_coe.mpr (by decide), rfl⟩]
  · intro q; simp [Fin.sum_univ_three] <;> ring
  · intro q; ext j; fin_cases j <;> simp [Fin.sum_univ_three, x, vec] <;> ring
  · intro i; fin_cases i <;> norm_num [pL, vec]

theorem count_two :
    (SegmentCount.hits selected (fun I => interior (convexHull ℝ (x '' (I : Set (Fin 4)))))
      (segment ℝ a b)) = {T, U} := by
  classical
  rw [exact_diagonal]
  unfold SegmentCount.hits
  apply Finset.filter_true_of_mem
  intro I hI
  rcases Finset.mem_insert.mp hI with rfl | h
  · exact ⟨pR, T_interior, pR_seg⟩
  · rw [Finset.mem_singleton.mp h]
    exact ⟨pL, U_interior, pL_seg⟩
end Relab

theorem label_dependence :
    range Relab.x = range Orig.x ∧
    (SegmentCount.hits ((CoherentSelection.rule (univ : Set P) (d := 2) (by simp [P])).cells 4 Orig.x)
      (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card = 1 ∧
    (SegmentCount.hits ((CoherentSelection.rule (univ : Set P) (d := 2) (by simp [P])).cells 4 Relab.x)
      (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card = 2 := by
  refine ⟨Relab.same_sites, ?_, ?_⟩
  · rw [physical_count, Orig.count_one] <;> decide
  · rw [physical_count, Relab.count_two] <;> decide

end Crossings.SoCG.CoherentLabels
