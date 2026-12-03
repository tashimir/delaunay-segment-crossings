-- Regular queries follow from the ordinary Hessians on the two established contacts.
import Crossings.MovingProfileUniqueness
import Crossings.MovingProfileInterior

noncomputable section
namespace Crossings.MovingProfileRegular
open Set Metric Real MovingProfilePower MovingProfileGeometry MovingProfileSpan MovingProfileExamples
open MovingProfileTangents RegularManifold RegularContacts SupportFamily
variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ (Space U Z)]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ (Space U Z)] in
private theorem neq_end (P : U→L[ℝ]Z) (a : ℝ) (ha : a≠0) (v : U) : query v≠site P a v := by
  intro eqn
  exact ha (congrArg (fun z : Space U Z => z.ofLp.1) eqn).symm

private theorem pair {E : Type*} [AddCommGroup E] [Module ℝ E] {p s q : E} {T : Set E}
    (inc : T⊆{p,s}) (hit : q∈convexHull ℝ T) (hp : q≠p) (hs : q≠s) : T={p,s} := by
  apply Subset.antisymm inc
  have mem (x y : E) (h : T⊆{x,y}) (hy : q≠y) : x∈T := by
    by_contra no
    have single : T⊆{y} := by
      intro z hz
      rcases h hz with hx | hzy
      · exact (no (hx ▸ hz)).elim
      · exact hzy
    have qy := convexHull_mono single hit
    simp only [convexHull_singleton,mem_singleton_iff] at qy
    exact hy qy
  exact fun z hz => by
    rcases hz with rfl|hs'
    · exact mem _ _ inc hs
    · obtain rfl := mem_singleton_iff.mp hs'
      exact mem _ _ (by simpa only [Set.pair_comm z p] using inc) hp

omit [FiniteDimensional ℝ U] in
theorem of_ordinary (P : U →L[ℝ] Z) (surj : Function.Surjective P) (k : ℝ) (v : U)
    (pos : 0<level k (‖v‖^2)) {c : Space U Z} {r : ℝ} (nn : 0≤r)
    (empty : Disjoint (surface k P) (ball c r))
    (sites : let a := √(level k (‖v‖^2)); surface k P ∩ sphere c r = {site P a v,site P (-a) v})
    {ι : Type*} (A : EmbeddedAtlas U (surface k P) ι)
    (ord : ∀ z : surface k P, (z:Space U Z)∈sphere c r → OrdinaryLocus.Ordinary A.chart (c,r) z) :
    query v∈regular A := by
  let a := √(level k (‖v‖^2))
  have ap : 0<a := sqrt_pos.mpr pos
  have miss : query v∉surface k P := by
    rintro ⟨x,u,leaf,eqn⟩
    have fx : x=0 := congrArg (fun z : Space U Z => z.ofLp.1) eqn
    have mx : (2:ℝ) • u=(2:ℝ) • v := congrArg (fun z : Space U Z => z.ofLp.2.ofLp.1) eqn
    have uv : u=v := by
      have q := congrArg (fun t : U => (1/2:ℝ) • t) mx
      simpa [smul_smul] using q
    rw [fx,uv,zero_pow (by decide : 2≠0)] at leaf
    exact pos.ne' leaf.symm
  have old := in_family P a k v nn empty sites
  refine ⟨MovingProfileInterior.inside P surj k v pos,miss,?_⟩
  intro z R other
  obtain ⟨rfl,rfl⟩ := MovingProfileUniqueness.unique P surj k v pos old other sites
  refine ⟨ord,?_⟩
  intro F sub reps
  rw [sites] at sub
  rw [pair sub reps.1 (neq_end P a ap.ne' v) (neq_end P (-a) (neg_ne_zero.mpr ap.ne') v)]
  exact contact_span P surj k v pos

end Crossings.MovingProfileRegular
