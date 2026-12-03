-- The difference between triangulated cells and all empty-circle simplices on four cocircular sites.
import Crossings.SoCG.Supplement.Base

noncomputable section
namespace Crossings.SoCG.CoherentSquareCount
open Set Crossings Crossings.SoCG CoherentMeasurable

abbrev P := EuclideanSpace ℝ (Fin 2)
def vec (a b : ℝ) : P := WithLp.toLp 2 ![a, b]
def x : Fin 4 → P := ![vec 0 0, vec 1 0, vec 1 1, vec 0 1]
def T : Finset (Fin 4) := {0, 1, 3}
def U : Finset (Fin 4) := {1, 2, 3}
def A : Finset (Fin 4) := {0, 1, 2}
def B : Finset (Fin 4) := {0, 2, 3}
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

private theorem possibilities : ∀ I : Finset (Fin 4), I.card=3 → ¬(0∈I ∧ 2∈I) → I=T ∨ I=U := by decide

theorem exact_diagonal : selected={T,U} := by
  ext I
  constructor
  · intro hi
    obtain ⟨card,_,f,below,on⟩ := (members_iff _ _ _ _).mp hi
    have missing : ¬(0∈I ∧ 2∈I) := by
      rintro ⟨z,y⟩
      have eq := parallelogram f
      rw [on 0 z,on 2 y] at eq
      linarith [below 1,below 3,strict_split]
    simpa using possibilities I card missing
  · intro hi
    rcases Finset.mem_insert.mp hi with rfl|one
    · exact memT
    · exact Finset.mem_singleton.mp one ▸ memU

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

def p1 : P := vec (1/4) (1/2)
def p2 : P := vec (3/4) (1/2)
def p3 : P := vec (1/2) (1/4)

theorem in_T (p : P) (h0 : 0 < 1 - p 0 - p 1) (h1 : 0 < p 0) (h2 : 0 < p 1) :
    p ∈ interior (convexHull ℝ (x '' (T : Set (Fin 4)))) := by
  refine mem_interior_of_weights ![x 0, x 1, x 3] ?_ (fun q => ![1 - q 0 - q 1, q 0, q 1])
    (by fun_prop) ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [⟨0, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨1, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨3, Finset.mem_coe.mpr (by decide), rfl⟩]
  · intro q; simp [Fin.sum_univ_three] <;> ring
  · intro q; ext j; fin_cases j <;> simp [Fin.sum_univ_three, x, vec] <;> ring
  · intro i; fin_cases i
    exacts [h0, h1, h2]

theorem in_U (p : P) (h0 : 0 < 1 - p 1) (h1 : 0 < p 0 + p 1 - 1) (h2 : 0 < 1 - p 0) :
    p ∈ interior (convexHull ℝ (x '' (U : Set (Fin 4)))) := by
  refine mem_interior_of_weights ![x 1, x 2, x 3] ?_ (fun q => ![1 - q 1, q 0 + q 1 - 1, 1 - q 0])
    (by fun_prop) ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [⟨1, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨2, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨3, Finset.mem_coe.mpr (by decide), rfl⟩]
  · intro q; simp [Fin.sum_univ_three] <;> ring
  · intro q; ext j; fin_cases j <;> simp [Fin.sum_univ_three, x, vec] <;> ring
  · intro i; fin_cases i
    exacts [h0, h1, h2]

theorem in_A (p : P) (h0 : 0 < 1 - p 0) (h1 : 0 < p 0 - p 1) (h2 : 0 < p 1) :
    p ∈ interior (convexHull ℝ (x '' (A : Set (Fin 4)))) := by
  refine mem_interior_of_weights ![x 0, x 1, x 2] ?_ (fun q => ![1 - q 0, q 0 - q 1, q 1])
    (by fun_prop) ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [⟨0, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨1, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨2, Finset.mem_coe.mpr (by decide), rfl⟩]
  · intro q; simp [Fin.sum_univ_three] <;> ring
  · intro q; ext j; fin_cases j <;> simp [Fin.sum_univ_three, x, vec] <;> ring
  · intro i; fin_cases i
    exacts [h0, h1, h2]

theorem in_B (p : P) (h0 : 0 < 1 - p 1) (h1 : 0 < p 0) (h2 : 0 < p 1 - p 0) :
    p ∈ interior (convexHull ℝ (x '' (B : Set (Fin 4)))) := by
  refine mem_interior_of_weights ![x 0, x 2, x 3] ?_ (fun q => ![1 - q 1, q 0, q 1 - q 0])
    (by fun_prop) ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [⟨0, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨2, Finset.mem_coe.mpr (by decide), rfl⟩, ⟨3, Finset.mem_coe.mpr (by decide), rfl⟩]
  · intro q; simp [Fin.sum_univ_three] <;> ring
  · intro q; ext j; fin_cases j <;> simp [Fin.sum_univ_three, x, vec] <;> ring
  · intro i; fin_cases i
    exacts [h0, h1, h2]

theorem p1_T : p1 ∈ interior (convexHull ℝ (x '' (T : Set (Fin 4)))) :=
  in_T p1 (by norm_num [p1, vec]) (by norm_num [p1, vec]) (by norm_num [p1, vec])
theorem p1_B : p1 ∈ interior (convexHull ℝ (x '' (B : Set (Fin 4)))) :=
  in_B p1 (by norm_num [p1, vec]) (by norm_num [p1, vec]) (by norm_num [p1, vec])
theorem p2_U : p2 ∈ interior (convexHull ℝ (x '' (U : Set (Fin 4)))) :=
  in_U p2 (by norm_num [p2, vec]) (by norm_num [p2, vec]) (by norm_num [p2, vec])
theorem p2_A : p2 ∈ interior (convexHull ℝ (x '' (A : Set (Fin 4)))) :=
  in_A p2 (by norm_num [p2, vec]) (by norm_num [p2, vec]) (by norm_num [p2, vec])
theorem p3_T : p3 ∈ interior (convexHull ℝ (x '' (T : Set (Fin 4)))) :=
  in_T p3 (by norm_num [p3, vec]) (by norm_num [p3, vec]) (by norm_num [p3, vec])
theorem p3_A : p3 ∈ interior (convexHull ℝ (x '' (A : Set (Fin 4)))) :=
  in_A p3 (by norm_num [p3, vec]) (by norm_num [p3, vec]) (by norm_num [p3, vec])

def a : P := vec (1/10) (1/2)
def b : P := vec (9/10) (1/2)

theorem p1_seg : p1 ∈ segment ℝ a b :=
  ⟨13/16, 3/16, by norm_num, by norm_num, by norm_num,
    by ext i; fin_cases i <;> norm_num [p1, a, b, vec]⟩
theorem p2_seg : p2 ∈ segment ℝ a b :=
  ⟨3/16, 13/16, by norm_num, by norm_num, by norm_num,
    by ext i; fin_cases i <;> norm_num [p2, a, b, vec]⟩

def ω : Fin 4 → (univ : Set P) := fun j => ⟨x j, mem_univ _⟩
theorem points_ω : SliceWalkUpper.points ω = x := rfl

theorem region_eq (I : Finset (Fin 4)) :
    SliceWalkUpper.region ω I = convexHull ℝ (x '' (I : Set (Fin 4))) := by
  simp only [SliceWalkUpper.region, WindowWalk.simplex, MeasurableSimplices.sampledVertices,
    Finset.coe_image, points_ω]

open scoped InnerProductSpace in
theorem circle (j : Fin 4) : ⟪vec 1 1, x j⟫_ℝ + 0 = ‖x j‖ ^ 2 := by
  fin_cases j <;> norm_num [x, vec, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    Fin.sum_univ_two]

theorem all_cells : (ELL.delaunayRule (univ : Set P) 2).cells 4 ω =
    Finset.univ.filter (fun I : Finset (Fin 4) => I.card = 3) := by
  ext I
  rw [ELL.mem_cells_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, (ELL.lowerFace_iff ω I).mpr ⟨(vec 1 1, 0), fun j => (circle j).le,
      fun j _ => circle j⟩⟩

def canonical : SliceWalkUpper.Selection (univ : Set P) (fun p : P => ‖p‖ ^ 2) 2 :=
  CoherentWeighted.rule (univ : Set P) (fun p : P => ‖p‖ ^ 2) (fun p : P => ‖p‖ ^ 2)
    (continuous_norm.pow 2) (fun _ _ => rfl) dim

theorem canonical_cells : canonical.cells 4 ω = {T, U} := by
  show CoherentSelection.indices dim (SliceWalkUpper.points ω) = {T, U}
  rw [points_ω]
  exact exact_diagonal

private theorem four : ∀ I : Finset (Fin 4), I.card = 3 → I = T ∨ I = U ∨ I = A ∨ I = B := by
  decide

theorem hits_all : SegmentCount.hits ((ELL.delaunayRule (univ : Set P) 2).cells 4 ω)
    (fun I => interior (SliceWalkUpper.region ω I)) (segment ℝ a b) =
    Finset.univ.filter (fun I : Finset (Fin 4) => I.card = 3) := by
  classical
  rw [all_cells]
  unfold SegmentCount.hits
  apply Finset.filter_true_of_mem
  intro I hI
  show (interior (SliceWalkUpper.region ω I) ∩ segment ℝ a b).Nonempty
  rw [region_eq]
  rcases four I (Finset.mem_filter.mp hI).2 with rfl | rfl | rfl | rfl
  · exact ⟨p1, p1_T, p1_seg⟩
  · exact ⟨p2, p2_U, p2_seg⟩
  · exact ⟨p2, p2_A, p2_seg⟩
  · exact ⟨p1, p1_B, p1_seg⟩

theorem hits_canonical : SegmentCount.hits (canonical.cells 4 ω)
    (fun I => interior (SliceWalkUpper.region ω I)) (segment ℝ a b) = {T, U} := by
  classical
  rw [canonical_cells]
  unfold SegmentCount.hits
  apply Finset.filter_true_of_mem
  intro I hI
  show (interior (SliceWalkUpper.region ω I) ∩ segment ℝ a b).Nonempty
  rw [region_eq]
  rcases Finset.mem_insert.mp hI with rfl | h
  · exact ⟨p1, p1_T, p1_seg⟩
  · rw [Finset.mem_singleton.mp h]
    exact ⟨p2, p2_U, p2_seg⟩

theorem separation :
    (SegmentCount.hits ((ELL.delaunayRule (univ : Set P) 2).cells 4 ω)
      (fun I => interior (SliceWalkUpper.region ω I)) (segment ℝ a b)).card = 4 ∧
    (SegmentCount.hits (canonical.cells 4 ω)
      (fun I => interior (SliceWalkUpper.region ω I)) (segment ℝ a b)).card = 2 ∧
    SliceWalkLower.CoversHull (ELL.delaunayRule (univ : Set P) 2) 4 ∧
    SliceWalkLower.CoversHull canonical 4 := by
  refine ⟨?_, ?_, ELL.delaunayRule_covers _ dim 4, CoherentWeighted.covers _ _ _ _ _ dim 4⟩
  · rw [hits_all]; decide
  · rw [hits_canonical]; decide

theorem overlap : T ∈ (ELL.delaunayRule (univ : Set P) 2).cells 4 ω ∧
    A ∈ (ELL.delaunayRule (univ : Set P) 2).cells 4 ω ∧
    ¬ Disjoint (interior (SliceWalkUpper.region ω T)) (interior (SliceWalkUpper.region ω A)) ∧
    A ∉ canonical.cells 4 ω ∧ B ∉ canonical.cells 4 ω := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [all_cells]; decide
  · rw [all_cells]; decide
  · rw [region_eq, region_eq, Set.not_disjoint_iff]
    exact ⟨p3, p3_T, p3_A⟩
  · rw [canonical_cells]; decide
  · rw [canonical_cells]; decide

end Crossings.SoCG.CoherentSquareCount
