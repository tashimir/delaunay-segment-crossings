-- A second supporting sphere at the midpoint must pass through both contacts.
import Crossings.MovingProfileExamples

noncomputable section
namespace Crossings.MovingProfileSupport
open Real Set Metric SupportFamily SphereSupport SupportSlopes
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V Q : Set E}

theorem shared {p s q c z : E} {r R : ℝ} (mid : q=(1/2:ℝ) • p + (1/2:ℝ) • s)
    (old : (q,c,r)∈family V Q) (new' : (q,z,R)∈family V Q)
    (pOld : p∈V∩sphere c r) (sOld : s∈V∩sphere c r) :
    p∈sphere z R ∧ s∈sphere z R := by
  let A := powerPlane c (r^2)
  let B := powerPlane z (R^2)
  have a : IsSupport V height A := (support_iff_empty_ball V c old.2.1).mpr old.2.2.1
  have b : IsSupport V height B := (support_iff_empty_ball V z new'.2.1).mpr new'.2.2.1
  have cq : q∈cell V height A := by
    simpa only [A,cell,contacts_eq_sphere _ _ old.2.1] using old.2.2.2
  have cq' : q∈cell V height B := by
    simpa only [B,cell,contacts_eq_sphere _ _ new'.2.1] using new'.2.2.2
  have eqn := (lowerHeight_eq_on_cell a cq).symm.trans (lowerHeight_eq_on_cell b cq')
  rw [mid,eval_at_mix _ _ _ (by norm_num),eval_at_mix _ _ _ (by norm_num)] at eqn
  have cp : p∈contacts V height A := by simpa only [A,contacts_eq_sphere _ _ old.2.1] using pOld
  have cs : s∈contacts V height A := by simpa only [A,contacts_eq_sphere _ _ old.2.1] using sOld
  have hp : B.eval p=height p := by linarith [b p pOld.1,b s sOld.1,cp.2,cs.2]
  have hs : B.eval s=height s := by linarith [b p pOld.1,b s sOld.1,cp.2,cs.2]
  have pp : p∈contacts V height B := ⟨pOld.1,hp⟩
  have ss : s∈contacts V height B := ⟨sOld.1,hs⟩
  rw [show contacts V height B=V∩sphere z R from contacts_eq_sphere _ _ new'.2.1] at pp ss
  exact ⟨pp.2,ss.2⟩

end Crossings.MovingProfileSupport
