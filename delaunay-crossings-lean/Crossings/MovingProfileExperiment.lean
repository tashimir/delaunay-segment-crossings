-- Regularity on the physical query segment and the crossing estimate for all six profiles.
import Crossings.MovingProfileSeries
import Crossings.MovingProfileOrdinary

noncomputable section
namespace Crossings.MovingProfileExperiment
open Real Set Metric MeasureTheory MovingProfilePower MovingProfileGeometry MovingProfileExamples
open MovingProfileContacts MovingProfileRegular MovingProfileSeries
open RegularManifold RegularTheorem SamplingLaw
open Secant (Site)
open scoped InnerProductSpace
variable {δ : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
local notation "U" => Site δ

def Verified (k : ℝ) (k0 : 0≤k) (P : U →L[ℝ] Z) (w : U) : Prop :=
  Q (Z:=Z) w ⊆ regular (MovingProfileAtlas.atlas k k0 P) ∧ Rate k P w

theorem projected_case (dim : 0<δ) (k : ℝ) (k0 : 0≤k) (k1 : k≤1) (P : U →L[ℝ] Z)
    (surj : Function.Surjective P) (w : U) (hw : ‖w‖=1)
    (matchrow : ∀ t : ℝ, ∀ u : U, ⟪P u,P (t • w)⟫_ℝ=⟪u,t • w⟫_ℝ) : Verified k k0 P w := by
  apply from_regular _ _ _ _ dim
  intro t ht
  let v := t • w
  have vs := level_range hw ht
  have pos := pole_pos k1 vs
  let A := MovingProfileAtlas.atlas k k0 P
  obtain ⟨_,empty,sites⟩ := projected P k0 k1 vs (matchrow t)
  apply of_ordinary P surj k v pos dist_nonneg empty sites A
  intro z hz
  have on := sites.subset ⟨z.property,hz⟩
  rcases on with plus | minus
  · exact MovingProfileOrdinary.projected P (sign:=1) (by norm_num) k0 k1 vs (matchrow t)
      A z (by simpa [MovingProfileHessian.sheet] using plus) _
  · exact MovingProfileOrdinary.projected P (sign:=-1) (by norm_num) k0 k1 vs (matchrow t)
      A z (by simpa [MovingProfileHessian.sheet] using mem_singleton_iff.mp minus) _

theorem flat_case [Subsingleton Z] (dim : 0<δ) (w : U) (hw : ‖w‖=1) :
    Verified 0 (by norm_num) (0:U →L[ℝ] Z) w := by
  apply from_regular _ _ _ _ dim
  intro t ht
  let v := t • w
  let A := MovingProfileAtlas.atlas 0 (by norm_num) (0:U →L[ℝ] Z)
  have vs := level_range hw ht
  have pos := pole_pos (by norm_num : (0:ℝ)≤1) vs
  obtain ⟨_,empty,sites⟩ := unprojected_flat (Z:=Z) v vs
  apply of_ordinary _ no_row 0 v pos dist_nonneg empty sites A
  intro z hz
  rcases sites.subset ⟨z.property,hz⟩ with plus | minus
  · exact MovingProfileOrdinary.flat (sign:=1) (by norm_num) vs A z
      (by simpa [MovingProfileHessian.sheet] using plus) _
  · exact MovingProfileOrdinary.flat (sign:=-1) (by norm_num) vs A z
      (by simpa [MovingProfileHessian.sheet] using mem_singleton_iff.mp minus) _

theorem rank_one (k : ℝ) (k0 : 0≤k) (k1 : k≤1) (j : ℕ) :
    Verified k k0 (innerSL ℝ (direction j)) (direction j) :=
  projected_case (by omega) k k0 k1 _ (row (direction_unit j) 0).1 _ (direction_unit j)
    (fun t => (row (direction_unit j) t).2)

theorem rank_two (k : ℝ) (k0 : 0≤k) (k1 : k≤1) :
    Verified k k0 (ContinuousLinearMap.id ℝ (Site 2)) (direction 0) :=
  projected_case (by decide) k k0 k1 _ Function.surjective_id _ (direction_unit 0) (fun _ _ => rfl)

theorem six_profiles :
    (Verified 0 (by norm_num) (innerSL ℝ (direction 0)) (direction 0) ∧
     Verified 0 (by norm_num) (ContinuousLinearMap.id ℝ (Site 2)) (direction 0)) ∧
    (Verified 0 (by norm_num) (0:Site 3 →L[ℝ] Site 0) (direction 1) ∧
     Verified 0 (by norm_num) (innerSL ℝ (direction 1)) (direction 1)) ∧
    (Verified 1 (by norm_num) (innerSL ℝ (direction 0)) (direction 0) ∧
     Verified 1 (by norm_num) (ContinuousLinearMap.id ℝ (Site 2)) (direction 0)) := by
  exact ⟨⟨rank_one 0 (by norm_num) (by norm_num) 0,rank_two 0 (by norm_num) (by norm_num)⟩,
    ⟨flat_case (Z:=Site 0) (by decide) _ (direction_unit 1),rank_one 0 (by norm_num) (by norm_num) 1⟩,
    rank_one 1 (by norm_num) (by norm_num) 0,rank_two 1 (by norm_num) (by norm_num)⟩

end Crossings.MovingProfileExperiment
