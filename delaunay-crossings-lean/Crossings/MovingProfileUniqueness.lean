-- All supporting spheres based at the midpoint have the same centre and radius.
import Crossings.MovingProfileSupport
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Crossings.MovingProfileUniqueness
open Real Set Metric Filter MovingProfilePower MovingProfileGeometry MovingProfileContacts
open MovingProfileSpan MovingProfileTangents MovingProfileExamples MovingProfileSupport SupportFamily
open scoped Topology InnerProductSpace
variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem probe_normal {V : Set (Space U Z)} {p w c : Space U Z} {r : ℝ}
    (pr : Probe V p w) (empty : Disjoint V (ball c r)) (hit : p∈sphere c r) :
    ⟪p-c,w⟫_ℝ=0 := by
  obtain ⟨f,rfl,d,on⟩ := pr
  have h : IsLocalMin (fun t => ‖f t-c‖^2) 0 := by
    filter_upwards [on] with t ht
    have rg : dist (f 0) c=r := mem_sphere.mp hit
    have ge : r≤dist (f t) c := le_of_not_gt (fun bad => disjoint_left.mp empty ht (mem_ball.mpr bad))
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by simpa only [dist_eq_norm] using rg.le.trans ge)
  have der := (d.sub_const c).norm_sq
  linarith [h.hasDerivAt_eq_zero der]

theorem unique (P : U →L[ℝ] Z) (surj : Function.Surjective P) (k : ℝ) (v : U)
    (pos : 0<level k (‖v‖^2)) {c z : Space U Z} {r R : ℝ}
    (old : (query v,c,r) ∈ family (surface k P) univ) (other : (query v,z,R) ∈ family (surface k P) univ)
    (sites : let a := √(level k (‖v‖^2)); surface k P ∩ sphere c r = {site P a v,site P (-a) v}) :
    z=c ∧ R=r := by
  let a := √(level k (‖v‖^2))
  let plus := site P a v
  let minus := site P (-a) v
  have hp : plus∈surface k P ∩ sphere c r := by rw [sites]; exact Or.inl rfl
  have hm : minus∈surface k P ∩ sphere c r := by rw [sites]; exact Or.inr rfl
  obtain ⟨hp',hm'⟩ := shared (midpoint_eq P a v).symm old other hp hm
  have normal {p w : Space U Z} (pr : Probe (surface k P) p w) (hc : p∈sphere c r) (hz : p∈sphere z R) :
      ⟪z-c,w⟫_ℝ=0 := by
    have l := probe_normal pr old.2.2.1 hc
    have r' := probe_normal pr other.2.2.1 hz
    rw [inner_sub_left] at l r' ⊢; linarith
  let W := (innerSL ℝ (z-c)).ker
  have ch : plus-minus∈W := by
    have e (q : Space U Z) (hr : plus∈sphere q (dist minus q)) :
        ‖plus‖^2-2*⟪q,plus⟫_ℝ=‖minus‖^2-2*⟪q,minus⟫_ℝ := by
      have h := congrArg (fun t : ℝ => t^2) (mem_sphere.mp hr)
      simp only [dist_eq_norm,norm_sub_sq_real] at h
      rw [real_inner_comm plus q,real_inner_comm minus q]
      linarith
    have ec := e c ((mem_sphere.mp hm.2).symm ▸ hp.2)
    have ez := e z ((mem_sphere.mp hm').symm ▸ hp')
    change ⟪z-c,plus-minus⟫_ℝ=0
    simp only [inner_sub_left,inner_sub_right]
    linarith
  have allW := span P surj (sqrt_pos.mpr pos) v W ch (fun h => by
    obtain ⟨b,up,dn⟩ := probes P k v h pos
    exact ⟨b,normal up hp.2 hp',normal dn hm.2 hm'⟩)
  have self : z-c∈W := allW ▸ Submodule.mem_top
  have ce : z=c := sub_eq_zero.mp (inner_self_eq_zero.mp self)
  subst z
  exact ⟨rfl,(mem_sphere.mp hp').symm.trans (mem_sphere.mp hp.2)⟩

end Crossings.MovingProfileUniqueness
