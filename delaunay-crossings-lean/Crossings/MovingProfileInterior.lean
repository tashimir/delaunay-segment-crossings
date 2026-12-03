-- Two-sided paths and the chord place the entire tested query in the usual interior.
import Crossings.MovingProfileExamples
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Crossings.MovingProfileInterior
open Real Set Metric Filter MovingProfilePower MovingProfileGeometry MovingProfileSpan
open MovingProfileTangents MovingProfileExamples
open scoped Topology
variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ (Space U Z)]

theorem probe_direction {V : Set (Space U Z)} {q w : Space U Z}
    (pr : Probe V q w) (hq : q∈V) : w∈vectorSpan ℝ V := by
  obtain ⟨f,rfl,der,on⟩ := pr
  apply (vectorSpan ℝ V).closed_of_finiteDimensional.mem_of_tendsto der.tendsto_slope
  filter_upwards [on.filter_mono nhdsWithin_le_nhds] with t ht
  exact (vectorSpan ℝ V).smul_mem _ (vsub_mem_vectorSpan ℝ ht hq)

omit [FiniteDimensional ℝ (Space U Z)] in
theorem probe_max {V : Set (Space U Z)} {q w : Space U Z} (pr : Probe V q w)
    (f : Space U Z →L[ℝ] ℝ) (above : ∀ z∈V, f z≤f q) : f w=0 := by
  obtain ⟨g,rfl,d,on⟩ := pr
  have max' : IsLocalMax (f ∘ g) 0 := on.mono fun t ht => above _ ht
  exact max'.hasDerivAt_eq_zero (f.hasFDerivAt.comp_hasDerivAt 0 d)

theorem inside (P : U →L[ℝ] Z) (surj : Function.Surjective P) (k : ℝ) (v : U)
    (pos : 0<level k (‖v‖^2)) : query v∈interior (convexHull ℝ (surface k P)) := by
  let a := √(level k (‖v‖^2))
  let V := surface k P
  let plus := site P a v
  let minus := site P (-a) v
  have hp : plus∈V := ⟨a,v,sq_sqrt pos.le,rfl⟩
  have hm : minus∈V := ⟨-a,v,by simpa only [neg_sq] using sq_sqrt pos.le,rfl⟩
  have dirs := span P surj (sqrt_pos.mpr pos) v (vectorSpan ℝ V) (vsub_mem_vectorSpan ℝ hp hm) (fun h => by
    obtain ⟨b,up,dn⟩ := probes P k v h pos
    exact ⟨b,probe_direction up hp,probe_direction dn hm⟩)
  have full := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty (k:=ℝ) (V:=Space U Z) (P:=Space U Z) (s:=V) ⟨plus,hp⟩).2 dirs
  have solid := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr full
  by_contra bad
  obtain ⟨F,ne,bound⟩ := geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ V) bad solid
  have m : F (query v)=1/2*F plus+1/2*F minus := by
    rw [←midpoint_eq P a v]; simp [plus,minus]
  have lp := bound _ (subset_convexHull ℝ V hp)
  have lm := bound _ (subset_convexHull ℝ V hm)
  have pe : F plus=F (query v) := by linarith
  have me : F minus=F (query v) := by linarith
  have kernel : F.ker=⊤ := span P surj (sqrt_pos.mpr pos) v F.ker (by
    change F (plus-minus)=0
    rw [map_sub,pe,me,sub_self]) (fun h => by
      obtain ⟨b,up,dn⟩ := probes P k v h pos
      exact ⟨b,probe_max up F (fun z hz => (bound _ (subset_convexHull ℝ V hz)).trans_eq pe.symm),
        probe_max dn F (fun z hz => (bound _ (subset_convexHull ℝ V hz)).trans_eq me.symm)⟩)
  apply ne
  ext z
  exact show z∈F.ker from kernel ▸ Submodule.mem_top

end Crossings.MovingProfileInterior
