-- Projected lower faces of an indexed height function meet face to face.
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.Linarith

noncomputable section
namespace Crossings.SoCG.CoherentFaces
open Set
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def region (x : ι → E) (I : Set ι) := convexHull ℝ (x '' I)

structure Lower (x : ι → E) (h : ι → ℝ) (I : Set ι) (f : E →ᵃ[ℝ] ℝ) : Prop where
  below : ∀ i, f (x i) ≤ h i
  tight : ∀ i, i∈I ↔ f (x i)=h i

private theorem mix (f : E →ᵃ[ℝ] ℝ) (u v : E) (a b : ℝ) (s : a+b=1) :
    f (a • u+b • v)=a*f u+b*f v := by
  have e := f.apply_lineMap u v b
  simpa only [AffineMap.lineMap_apply_module,show 1-b=a by linarith,smul_eq_mul] using e

variable {x : ι → E} {h : ι → ℝ} {I J : Set ι} {f g : E →ᵃ[ℝ] ℝ}

theorem split (hf : Lower x h I f) (hg : Lower x h J g) {p : E} (hp : p ∈ region x I) :
    (p ∈ region x (I∩J) ∧ f p=g p) ∨ g p<f p := by
  let C : Set E := {p | (p∈region x (I∩J) ∧ f p=g p) ∨ g p<f p}
  have cv : Convex ℝ C := by
    apply convex_iff_forall_pos.mpr
    intro u hu v hv a b ha hb hs
    change (_ ∧ _) ∨ _ at hu hv ⊢
    rw [mix f u v a b hs,mix g u v a b hs]
    rcases hu with ⟨um,eu⟩|lu <;> rcases hv with ⟨vm,ev⟩|lv
    · exact Or.inl ⟨(convex_convexHull ℝ _) um vm ha.le hb.le hs,by rw [eu,ev]⟩
    · right; rw [eu]; exact add_lt_add_right (mul_lt_mul_of_pos_left lv hb) _
    · right; rw [ev]; exact add_lt_add_left (mul_lt_mul_of_pos_left lu ha) _
    · exact Or.inr (add_lt_add (mul_lt_mul_of_pos_left lu ha) (mul_lt_mul_of_pos_left lv hb))
  have inc : x '' I ⊆ C := by
    rintro _ ⟨i,hi,rfl⟩
    by_cases hj : i∈J
    · exact Or.inl ⟨subset_convexHull ℝ _ ⟨i,⟨hi,hj⟩,rfl⟩,((hf.tight i).mp hi).trans ((hg.tight i).mp hj).symm⟩
    · apply Or.inr
      rw [(hf.tight i).mp hi]
      exact lt_of_le_of_ne (hg.below i) (fun e => hj ((hg.tight i).mpr e))
  exact convexHull_min inc cv hp

theorem intersection (hf : Lower x h I f) (hg : Lower x h J g) :
    region x I ∩ region x J = region x (I∩J) := by
  ext p
  constructor
  · rintro ⟨u,v⟩
    rcases split hf hg u with ⟨w,_⟩|lt
    · exact w
    · rcases split hg hf v with ⟨_,eq⟩|gt <;> linarith
  · intro w
    exact ⟨convexHull_mono (image_mono inter_subset_left) w,
      convexHull_mono (image_mono inter_subset_right) w⟩

theorem common_face (hf : Lower x h I f) (hg : Lower x h J g) :
    IsExtreme ℝ (region x I) (region x (I∩J)) := by
  have sub : region x (I∩J) ⊆ region x I := convexHull_mono (image_mono inter_subset_left)
  have agree : (x '' (I∩J)).EqOn f g := by
    rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
    exact ((hf.tight i).mp hi).trans ((hg.tight i).mp hj).symm
  refine ⟨sub,?_⟩
  rintro u hu v hv p hp ⟨a,b,ha,hb,hs,rfl⟩
  have eq := AffineMap.eqOn_affineSpan agree (convexHull_subset_affineSpan _ hp)
  rw [mix f u v a b hs,mix g u v a b hs] at eq
  rcases split hf hg hu with ⟨w,_⟩|lt
  · exact w
  · have v_le : g v≤f v := (split hf hg hv).elim (fun e => e.2.ge) le_of_lt
    exact False.elim ((ne_of_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt ha)
      (mul_le_mul_of_nonneg_left v_le hb.le))) eq.symm)

theorem disjoint_interiors (hf : Lower x h I f) (hg : Lower x h J g) (different : I≠J) :
    Disjoint (interior (region x I)) (interior (region x J)) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra ne
  let U := interior (region x I) ∩ interior (region x J)
  have sp : affineSpan ℝ U=⊤ := (isOpen_interior.inter isOpen_interior).affineSpan_eq_top (Set.nonempty_iff_ne_empty.mpr ne)
  have agree : U.EqOn f g := by
    intro p hp
    rcases split hf hg (interior_subset hp.1) with ⟨_,e⟩|a
    · exact e
    · rcases split hg hf (interior_subset hp.2) with ⟨_,e⟩|b <;> linarith
  have eq := AffineMap.ext_on sp agree
  exact different (Set.ext fun i => (hf.tight i).trans (eq ▸ (hg.tight i).symm))

section finite
variable [DecidableEq ι]

def GeneralHeight (x : ι → E) (h : ι → ℝ) (d : ℕ) : Prop :=
  ∀ (T : Finset ι), T.card=d+2 → affineSpan ℝ (x '' (T : Set ι))=⊤ →
    ∀ f : E →ᵃ[ℝ] ℝ, ¬ ∀ i∈T, f (x i)=h i

theorem exact_simplex {T : Finset ι} {d : ℕ} (height : GeneralHeight x h d)
    (card : T.card=d+1) (span : affineSpan ℝ (x '' (T : Set ι))=⊤)
    (below : ∀ i, f (x i)≤h i) (tight : ∀ i∈T, f (x i)=h i) :
    Lower x h (T : Set ι) f := by
  refine ⟨below,fun i => ⟨tight i,?_⟩⟩
  intro eq
  by_contra out
  have out' : i∉T := out
  apply height (insert i T) (by rw [Finset.card_insert_of_notMem out',card])
    (top_unique (span ▸ affineSpan_mono ℝ (image_mono (show (T : Set ι) ⊆ (insert i T : Finset ι)
      from fun _ hj => Finset.mem_insert_of_mem hj)))) f
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|inT
  · exact eq
  · exact tight j inT

theorem exact_of_no_extra {T : Finset ι}
    (through : ∀ j∉T, ¬ ∃ g : E →ᵃ[ℝ] ℝ, ∀ i∈insert j T, g (x i)=h i)
    (below : ∀ i, f (x i)≤h i) (on : ∀ i∈T, f (x i)=h i) :
    Lower x h (T : Set ι) f := by
  refine ⟨below,fun i => ⟨on i,?_⟩⟩
  intro eq
  by_contra out
  apply through i out
  refine ⟨f,?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|mem
  · exact eq
  · exact on j mem

theorem compatible_pair {T U : Finset ι} (ne : T≠U)
    (avoid : ∀ A ∈ ({T,U} : Finset (Finset ι)), ∀ j∉A,
      ¬ ∃ g : E →ᵃ[ℝ] ℝ, ∀ i∈insert j A, g (x i)=h i)
    (lower : ∀ A ∈ ({T,U} : Finset (Finset ι)),
      ∃ g : E →ᵃ[ℝ] ℝ, (∀ i,g (x i)≤h i) ∧ ∀ i∈A,g (x i)=h i) :
    let X := region x (T : Set ι)
    let Y := region x (U : Set ι)
    let Z := region x ((T∩U : Finset ι) : Set ι)
    X ∩ Y=Z ∧ IsExtreme ℝ X Z ∧ IsExtreme ℝ Y Z ∧ Disjoint (interior X) (interior Y) := by
  obtain ⟨f,lf,of'⟩ := lower T (by simp)
  obtain ⟨g,lg,og⟩ := lower U (by simp)
  have hf := exact_of_no_extra (avoid T (by simp)) lf of'
  have hg := exact_of_no_extra (avoid U (by simp)) lg og
  dsimp only
  rw [Finset.coe_inter]
  refine ⟨intersection hf hg,common_face hf hg,?_,disjoint_interiors hf hg (fun e => ne (Finset.coe_injective e))⟩
  simpa only [Finset.coe_inter,Set.inter_comm] using common_face hg hf

theorem exact_of_no_lower {T : Finset ι}
    (avoid : ∀ j∉T, ¬ ∃ g : E →ᵃ[ℝ] ℝ, (∀ i,g (x i)≤h i) ∧ ∀ i∈insert j T,g (x i)=h i)
    (below : ∀ i, f (x i)≤h i) (on : ∀ i∈T, f (x i)=h i) :
    Lower x h (T : Set ι) f := by
  refine ⟨below,fun i => ⟨on i,?_⟩⟩
  intro eq
  by_contra out
  apply avoid i out
  refine ⟨f,below,?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|mem
  · exact eq
  · exact on j mem

theorem compatible_pair_of_no_lower {T U : Finset ι} (ne : T≠U)
    (avoid : ∀ A ∈ ({T,U} : Finset (Finset ι)), ∀ j∉A,
      ¬ ∃ g : E →ᵃ[ℝ] ℝ, (∀ i,g (x i)≤h i) ∧ ∀ i∈insert j A,g (x i)=h i)
    (lower : ∀ A ∈ ({T,U} : Finset (Finset ι)),
      ∃ g : E →ᵃ[ℝ] ℝ, (∀ i,g (x i)≤h i) ∧ ∀ i∈A,g (x i)=h i) :
    region x (T:Set ι) ∩ region x (U:Set ι) = region x ((T∩U : Finset ι):Set ι) ∧
    IsExtreme ℝ (region x (T:Set ι)) (region x ((T∩U : Finset ι):Set ι)) ∧
    IsExtreme ℝ (region x (U:Set ι)) (region x ((T∩U : Finset ι):Set ι)) ∧
    Disjoint (interior (region x (T:Set ι))) (interior (region x (U:Set ι))) := by
  obtain ⟨f,lf,of'⟩ := lower T (by simp)
  obtain ⟨g,lg,og⟩ := lower U (by simp)
  have hf := exact_of_no_lower (avoid T (by simp)) lf of'
  have hg := exact_of_no_lower (avoid U (by simp)) lg og
  rw [Finset.coe_inter]
  refine ⟨intersection hf hg,common_face hf hg,?_,disjoint_interiors hf hg (fun e => ne (Finset.coe_injective e))⟩
  simpa only [Set.inter_comm] using common_face hg hf

end finite
end Crossings.SoCG.CoherentFaces
