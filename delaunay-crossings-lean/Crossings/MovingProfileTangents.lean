-- Tangent-cone witnesses from actual parameter curves of each sheet.
import Crossings.MovingProfileSpan
import Crossings.RegularManifold
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Crossings.MovingProfileTangents
open Real Set Filter MovingProfilePower MovingProfileGeometry MovingProfileSpan
open RegularManifold RegularContacts
open scoped Topology
variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private theorem block_deriv {f : ℝ→ℝ} {g : ℝ→U} {j : ℝ→Z} {x : ℝ} {b : ℝ} {h : U} {w : Z}
    (hf : HasDerivAt f b x) (hg : HasDerivAt g h x) (hj : HasDerivAt j w x) :
    HasDerivAt (fun t => block (f t) (g t) (j t)) (block b h w) x := by
  let A := (WithLp.prodContinuousLinearEquiv 2 ℝ U Z).symm
  let B := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (U×Z))).symm
  have gh := A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (HasDerivAt.prodMk hg hj)
  exact B.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (HasDerivAt.prodMk hf gh)

private theorem path_tangent {V : Set (Space U Z)} {f : ℝ → Space U Z} {v : Space U Z}
    (der : HasDerivAt f v 0) (on : ∀ᶠ t in 𝓝 (0:ℝ), f t∈V) : v ∈ tangent V (f 0) := by
  let S := {t | f t∈V}
  have T : (1:ℝ)∈tangentConeAt ℝ S 0 := by rw [tangentConeAt_of_mem_nhds on]; trivial
  have img : f '' S ⊆ V := by rintro _ ⟨t,ht,rfl⟩; exact ht
  have mem := tangentConeAt_mono img (der.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone T)
  apply Submodule.subset_span
  simpa using mem

def Probe (V : Set (Space U Z)) (q v : Space U Z) : Prop :=
  ∃ f : ℝ→Space U Z, f 0=q ∧ HasDerivAt f v 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), f t∈V

theorem Probe.tangent {V : Set (Space U Z)} {q v : Space U Z} (probe : Probe V q v) :
    v∈RegularManifold.tangent V q := by
  obtain ⟨f,rfl,der,on⟩ := probe
  exact path_tangent der on

private theorem one_sheet (P : U →L[ℝ] Z) (v h : U) {k a b : ℝ} (f : ℝ→ℝ)
    (f0 : f 0=a) (df : HasDerivAt f b 0)
    (leaf : ∀ᶠ t in 𝓝 (0:ℝ), f t ^ 2=level k (‖v+t • h‖^2)) :
    Probe (surface k P) (site P a v) (velocity P a b v h) := by
  let z (t : ℝ) := v + t • h
  have hz : HasDerivAt z h 0 := by
    simpa [z] using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add v
  have z0 : z 0=v := by simp [z]
  have mid := (hasDerivAt_const (0:ℝ) (2:ℝ)).smul hz
  have tail := df.smul (P.hasFDerivAt.comp_hasDerivAt 0 hz)
  have d := block_deriv df mid tail
  have d' : HasDerivAt (fun t => site P (f t) (z t)) (velocity P a b v h) 0 := by
    simpa [site,velocity,f0,z0,add_comm] using d
  have on : ∀ᶠ t in 𝓝 (0:ℝ), site P (f t) (z t)∈surface k P :=
    leaf.mono fun t ht => ⟨f t,z t,ht,rfl⟩
  exact ⟨_,by simp [f0,z0],d',on⟩

theorem probes (P : U →L[ℝ] Z) (k : ℝ) (v h : U) (pos : 0<level k (‖v‖^2)) :
    let a := √(level k (‖v‖^2))
    ∃ b : ℝ, Probe (surface k P) (site P a v) (velocity P a b v h) ∧
      Probe (surface k P) (site P (-a) v) (velocity P (-a) (-b) v h) := by
  let a := √(level k (‖v‖^2))
  let p (t : ℝ) := level k (‖v+t • h‖^2)
  let f (t : ℝ) := √(p t)
  have p0 : p 0=level k (‖v‖^2) := by simp [p]
  have dv : DifferentiableAt ℝ (fun t : ℝ =>v+t • h) 0 := by fun_prop
  have hq := dv.norm_sq ℝ
  have d : DifferentiableAt ℝ p 0 := by dsimp [p,level]; fun_prop (disch := assumption)
  have df : DifferentiableAt ℝ f 0 := d.sqrt (p0 ▸ pos).ne'
  have leaf : ∀ᶠ t in 𝓝 (0:ℝ), f t ^2=p t :=
    (continuousAt_const.eventually_lt d.continuousAt (p0 ▸ pos)).mono fun t ht => sq_sqrt ht.le
  have f0 : f 0=a := by simp [f,p0,a]
  have up := one_sheet P v h f f0 df.hasDerivAt leaf
  have dn := one_sheet P v h (fun t => -f t) (congrArg Neg.neg f0) df.hasDerivAt.neg
    (by simpa only [neg_sq] using leaf)
  exact ⟨deriv f 0,up,dn⟩

theorem contact_span (P : U →L[ℝ] Z) (surj : Function.Surjective P) (k : ℝ) (v : U)
    (pos : 0<level k (‖v‖^2)) :
    let a := √(level k (‖v‖^2))
    let S := ({site P a v,site P (-a) v}:Set (Space U Z))
    contactSpan (tangent (surface k P)) S=⊤ := by
  let a := √(level k (‖v‖^2))
  let S := ({site P a v,site P (-a) v}:Set (Space U Z))
  let W := contactSpan (tangent (surface k P)) S
  apply span P surj (sqrt_pos.mpr pos) v W
  · exact Submodule.subset_span (Or.inl ⟨site P a v,Or.inl rfl,site P (-a) v,Or.inr rfl,rfl⟩)
  · intro h
    obtain ⟨b,up,dn⟩ := probes P k v h pos
    have inc (q : Space U Z) (hq : q∈S) {w : Space U Z} (hw : w∈tangent (surface k P) q) : w∈W :=
      Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,hw⟩⟩))
    exact ⟨b,inc _ (Or.inl rfl) up.tangent,inc _ (Or.inr rfl) dn.tangent⟩

end Crossings.MovingProfileTangents
