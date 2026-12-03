-- The full block, a single row, and an empty transverse block cover the tested ambient dimensions.
import Crossings.MovingProfileTangents
import Crossings.SupportFamily
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Crossings.MovingProfileExamples
open Real Set Metric MovingProfilePower MovingProfileGeometry MovingProfileContacts
open scoped InnerProductSpace
variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem level_range {w : U} (hw : ‖w‖=1) {t : ℝ} (ht : |t|≤√5/16) : ‖t • w‖^2≤5/256 := by
  rw [norm_smul,Real.norm_eq_abs,hw,mul_one]
  have sq := (sq_le_sq₀ (abs_nonneg t) (by positivity)).mpr ht
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

def direction (n : ℕ) : EuclideanSpace ℝ (Fin (n+2)) :=
  (√5)⁻¹ • (EuclideanSpace.single 0 2 + EuclideanSpace.single 1 1)

theorem direction_unit (n : ℕ) : ‖direction n‖=1 := by
  have sq : ‖direction n‖^2=1 := by
    rw [direction,norm_smul,mul_pow,norm_add_sq_real]
    have ne : (0:Fin (n+2))≠1 := by intro e; have z := congrArg Fin.val e; simp at z
    norm_num [PiLp.norm_single,EuclideanSpace.inner_single_left,ne,
      Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5)),inv_pow]
  nlinarith [norm_nonneg (direction n)]

theorem row {w : U} (hw : ‖w‖=1) (t : ℝ) :
    let P := innerSL ℝ w
    Function.Surjective P ∧ ∀ u, ⟪P u,P (t • w)⟫_ℝ=⟪u,t • w⟫_ℝ := by
  have eqn (s:ℝ) : innerSL ℝ w (s • w)=s := by simp [hw]
  exact ⟨fun z => ⟨z • w,eqn z⟩,fun u => by
    simp [eqn,real_inner_smul_right,real_inner_comm w u]⟩

theorem identity (v : U) :
    let P := ContinuousLinearMap.id ℝ U
    Function.Surjective P ∧ ∀ u, ⟪P u,P v⟫_ℝ=⟪u,v⟫_ℝ := ⟨fun u => ⟨u,rfl⟩,fun _ => rfl⟩

theorem no_row [Subsingleton Z] : Function.Surjective (0 : U→L[ℝ]Z) :=
  fun z => ⟨0,Subsingleton.elim _ z⟩

theorem midpoint_eq (P : U →L[ℝ] Z) (a : ℝ) (v : U) :
    (1/2:ℝ) • site P a v + (1/2:ℝ) • site P (-a) v=query v := by
  unfold site query block
  apply WithLp.ofLp_injective 2
  ext1
  · change 1/2*a+1/2*(-a)=0
    ring
  · apply WithLp.ofLp_injective 2
    ext1
    · change (1/2:ℝ) • ((2:ℝ) • v)+(1/2:ℝ) • ((2:ℝ) • v)=(2:ℝ) • v
      module
    · change (1/2:ℝ) • (a • P v)+(1/2:ℝ) • ((-a) • P v)=0
      module

theorem in_family (P : U →L[ℝ] Z) (a k : ℝ) (v : U) {c : Space U Z} {R : ℝ}
    (nn : 0≤R) (empty : Disjoint (surface k P) (ball c R))
    (contacts : surface k P ∩ sphere c R = {site P a v,site P (-a) v}) :
    (query v,c,R) ∈ SupportFamily.family (surface k P) univ := by
  refine ⟨mem_univ _,nn,empty,?_⟩
  rw [contacts,←midpoint_eq P a v]
  apply convex_convexHull ℝ _
  · exact subset_convexHull ℝ _ (show site P a v ∈ ({site P a v,site P (-a) v} : Set _) from Or.inl rfl)
  · exact subset_convexHull ℝ _ (show site P (-a) v ∈ ({site P a v,site P (-a) v} : Set _) from Or.inr rfl)
  all_goals norm_num

end Crossings.MovingProfileExamples
