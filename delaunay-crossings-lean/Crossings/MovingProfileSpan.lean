-- The velocities of the two sheets and their chord span all physical directions.
import Crossings.MovingProfileContacts

noncomputable section
namespace Crossings.MovingProfileSpan
open Real Set MovingProfilePower MovingProfileGeometry
variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [InnerProductSpace ℝ U] [InnerProductSpace ℝ Z] in
private theorem add_block (x y : ℝ) (h k : U) (z w : Z) :
    block x h z + block y k w = block (x+y) (h+k) (z+w) := rfl
omit [InnerProductSpace ℝ U] [InnerProductSpace ℝ Z] in
private theorem sub_block (x y : ℝ) (h k : U) (z w : Z) :
    block x h z - block y k w = block (x-y) (h-k) (z-w) := rfl
private theorem scale_block (s x : ℝ) (h : U) (z : Z) :
    s • block x h z = block (s*x) (s • h) (s • z) := rfl

def velocity (P : U →L[ℝ] Z) (a b : ℝ) (v h : U) :=
  block b ((2:ℝ) • h) (b • P v + a • P h)

theorem span (P : U →L[ℝ] Z) (surj : Function.Surjective P) {a : ℝ} (ap : 0<a) (v : U)
    (W : Submodule ℝ (Space U Z)) (chord : site P a v-site P (-a) v ∈ W)
    (both : ∀ h : U, ∃ b : ℝ, velocity P a b v h∈W ∧ velocity P (-a) (-b) v h∈W) :
    W=⊤ := by
  have C (x : ℝ) : block x (0:U) (x • P v)∈W := by
    have H := W.smul_mem (x/(2*a)) chord
    have xa : x/(2*a)*(a- -a)=x := by field_simp; ring
    simpa only [site,sub_block,scale_block,sub_self,smul_zero,←sub_smul,smul_smul,xa] using H
  have Y (h : U) : block 0 h (0:Z)∈W := by
    obtain ⟨b,h₁,h₂⟩ := both ((1/4:ℝ) • h)
    have H := W.add_mem h₁ h₂
    simp only [velocity,add_block,neg_smul,add_neg_cancel,smul_smul] at H
    convert H using 1
    congr 2 <;> module
  have Z0 (z : Z) : block 0 (0:U) z∈W := by
    obtain ⟨h,hh⟩ := surj ((1/a) • z)
    obtain ⟨b,hb,_⟩ := both h
    have H := W.sub_mem (W.sub_mem hb (C b)) (Y ((2:ℝ) • h))
    simpa [velocity,sub_block,hh,smul_smul,ap.ne'] using H
  apply top_unique
  intro z _
  let x := z.ofLp.1
  let h := z.ofLp.2.ofLp.1
  let j := z.ofLp.2.ofLp.2
  have H := W.add_mem (W.add_mem (C x) (Y h)) (Z0 (j-x • P v))
  have rec' : block x h j=z := by rfl
  simpa only [add_block,add_zero,zero_add,add_sub_cancel_left,add_sub_cancel,rec'] using H

end Crossings.MovingProfileSpan
