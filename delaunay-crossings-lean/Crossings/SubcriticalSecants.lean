-- Hausdorff dimension and segment avoidance for secants through a compact manifold.
import Crossings.InterfaceProposition
import Crossings.SegmentAvoidance
import Mathlib.Topology.MetricSpace.HausdorffDimension

noncomputable section

namespace Crossings.SubcriticalSecants

open Set MeasureTheory MeasureTheory.Measure Crossings.Secant Crossings.RegularManifold
open Crossings.RegularContacts Crossings.InterfaceInitial Crossings.InterfaceProposition
open scoped BigOperators ENNReal NNReal

variable {δ d r : ℕ} {V : Set (Site d)} {I : Type*}

def value (r : ℕ) (V : Set (Site d)) (z : (Fin (r+1) → V) × (Fin r → ℝ)) : Site d :=
  (∑ i : Fin r, z.2 i • (z.1 i.castSucc : Site d)) +
    (1-∑ i : Fin r, z.2 i) • (z.1 (Fin.last r) : Site d)

def secants (r : ℕ) (V : Set (Site d)) := range (value r V)

theorem secants_sigmaCompact (hV : IsCompact V) (r : ℕ) : IsSigmaCompact (secants r V) := by
  let : CompactSpace V := isCompact_iff_compactSpace.mp hV
  apply isSigmaCompact_range
  unfold value
  fun_prop

private theorem finite_subatlas (atlas : EmbeddedAtlas (Site δ) V I) (hV : IsCompact V) :
    ∃ J : Finset I, ∀ x : V, ∃ i ∈ J, x ∈ (atlas.chart i).target := by
  classical
  let : CompactSpace V := isCompact_iff_compactSpace.mp hV
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun i => (atlas.chart i).target)
    (fun i => (atlas.chart i).open_target)
    (fun x _ => mem_iUnion.mpr (atlas.cover x))
  exact ⟨J,fun x => by simpa using (hJ (mem_univ x))⟩

private def subatlas (atlas : EmbeddedAtlas (Site δ) V I) (J : Finset I)
    (cov : ∀ x : V, ∃ i ∈ J, x ∈ (atlas.chart i).target) : EmbeddedAtlas (Site δ) V J where
  chart i := atlas.chart i
  cover x := by obtain ⟨i,hi,hx⟩ := cov x; exact ⟨⟨i,hi⟩,hx⟩
  smooth i := atlas.smooth i
  immersion i := atlas.immersion i

private def sourceTuples (atlas : EmbeddedAtlas (Site δ) V I) (a : Fin (r+1) → I) :
    Set (Parameters δ r) := {z | ∀ i, z.1 i ∈ (atlas.chart (a i)).source}

private def chartSites (atlas : EmbeddedAtlas (Site δ) V I) (a : Fin (r+1) → I)
    (i : Fin (r+1)) (u : Site δ) : Site d := atlas.chart (a i) u

private theorem chart_smooth (atlas : EmbeddedAtlas (Site δ) V I) (a : Fin (r+1) → I)
    (z : Parameters δ r) (hz : z ∈ sourceTuples atlas a) (i : Fin (r+1)) :
    ContDiffAt ℝ 1 (chartSites atlas a i) (z.1 i) :=
  ((atlas.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt
    ((atlas.chart (a i)).open_source.mem_nhds (hz i))

private theorem covered (atlas : EmbeddedAtlas (Site δ) V I) (r : ℕ) :
    secants r V ⊆ ⋃ a : Fin (r+1) → I, secantMap (chartSites atlas a) '' sourceTuples atlas a := by
  rintro q ⟨⟨p,w⟩,rfl⟩
  choose a ha using (fun i => atlas.cover (p i))
  let u i := (atlas.chart (a i)).symm (p i)
  have he i : chartSites atlas a i (u i) = p i :=
    congrArg Subtype.val ((atlas.chart (a i)).right_inv (ha i))
  refine mem_iUnion.mpr ⟨a, (u,w),fun i => (atlas.chart (a i)).map_target (ha i), ?_⟩
  simp only [secantMap,value,he]

theorem secants_dimH_le (atlas : EmbeddedAtlas (Site δ) V I) (hV : IsCompact V) (r : ℕ) :
    dimH (secants r V) ≤ ((r+1)*δ+r : ℕ) := by
  classical
  obtain ⟨J,hJ⟩ := finite_subatlas atlas hV
  let A := subatlas atlas J hJ
  apply (dimH_mono (covered A r)).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro a
  have hs : DifferentiableOn ℝ (secantMap (chartSites A a)) (sourceTuples A a) :=
    fun z hz => ((contDiffAt_secantMap (chart_smooth A a z hz)).differentiableAt
      (by norm_num)).differentiableWithinAt
  exact hs.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq
    (by rw [Real.dimH_univ_eq_finrank,finrank_parameters]))

theorem secants_null (atlas : EmbeddedAtlas (Site δ) V I) (hV : IsCompact V)
    (hd : (r+1)*(δ+1)<d) : μH[(↑(d-1):ℝ)] (secants r V) = 0 := by
  have h := secants_dimH_le atlas hV r
  have hnat : (r+1)*δ+r < d-1 := by rw [Nat.mul_add,Nat.mul_one] at hd; omega
  have hh : dimH (secants r V) < ((d-1:ℕ):ℝ≥0∞) := h.trans_lt (by exact_mod_cast hnat)
  exact hausdorffMeasure_of_dimH_lt (d := ((d-1:ℕ):ℝ≥0)) (by exact_mod_cast hh)

theorem mem_secants_of_minimal {F : Finset (Site d)} {q : Site d} (rep : MinimalRep q F)
    (card : F.card = r+1) (sub : (F : Set (Site d)) ⊆ V) : q ∈ secants r V := by
  obtain ⟨lab,w,_,hw,hq⟩ := minimal_weights rep card
  let p (i : Fin (r+1)) : V := ⟨lab i, sub (lab i).property⟩
  refine ⟨(p,fun i => w i.castSucc), ?_⟩
  change secantMap (fun (i : Fin (r+1)) (_ : Site 0) => (p i : Site d))
    ((fun _ => 0),fun i => w i.castSucc) = q
  rw [secantMap_of_sum_one _ _ w hw]
  exact hq

theorem badEndpoints_null_of_sigmaCompact {k : ℕ} {S : Set (Site (k+1))}
    (hS : IsSigmaCompact S) (h : μH[(k:ℝ)] S = 0) : (volume.prod volume) (badEndpoints S) = 0 := by
  obtain ⟨K,hK,hU⟩ := hS
  have sub : badEndpoints S ⊆ ⋃ n, badEndpoints (K n) := by
    rintro p ⟨t,ht⟩
    rw [← hU] at ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨n,t,hn⟩
  apply measure_mono_null sub (measure_iUnion_null_iff.mpr ?_)
  intro n
  apply badEndpoints_null_of_hausdorff_null (hK n).isClosed
  exact measure_mono_null (hU ▸ subset_iUnion K n) h

theorem ae_avoid_subcritical {k : ℕ} {V : Set (Site (k+1))}
    (atlas : EmbeddedAtlas (Site δ) V I) (hV : IsCompact V) :
    ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      ∀ r : ℕ, (r+1)*(δ+1)<k+1 → Disjoint (segment ℝ p.1 p.2) (secants r V) := by
  have avoid (r : ℕ) (hd : (r+1)*(δ+1)<k+1) :
      ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume), p ∉ badEndpoints (secants r V) := by
    apply ae_iff.mpr
    simp only [not_not,ofPred_mem_eq]
    exact badEndpoints_null_of_sigmaCompact (secants_sigmaCompact hV r)
      (by simpa using secants_null atlas hV hd)
  apply ae_all_iff.mpr
  intro r
  by_cases hd : (r+1)*(δ+1)<k+1
  · filter_upwards [avoid r hd] with p hp
    intro _; apply Set.disjoint_left.mpr
    intro q hq hsec
    rw [segment_eq_image'] at hq
    obtain ⟨t,ht,rfl⟩ := hq
    exact hp ⟨⟨t,ht⟩,hsec⟩
  · exact Filter.Eventually.of_forall (fun _ h => (hd h).elim)

def deficient (r : ℕ) (V : Set (Site d)) : Set (Site d) :=
  {q | ∃ F : Finset (Site d), MinimalRep q F ∧ F.card = r+1 ∧ (F : Set (Site d)) ⊆ V ∧
    Module.finrank ℝ (contactSpan (tangent V) (F : Set (Site d))) < d-1}

private theorem rank_lt_iff (L : Parameters δ r →L[ℝ] Site d) :
    Module.finrank ℝ L.range < Module.finrank ℝ (Parameters δ r) ↔ ¬Function.Injective L := by
  constructor
  · intro h hinj
    exact (ne_of_lt h) (LinearMap.finrank_range_of_inj (f := L.toLinearMap) hinj)
  · intro hn
    have hk : L.ker ≠ ⊥ := fun he => hn ((LinearMap.ker_eq_bot (f := L.toLinearMap)).mp he)
    have hk' : 1 ≤ Module.finrank ℝ L.ker := Submodule.one_le_finrank_iff.mpr hk
    have hr := L.toLinearMap.finrank_range_add_finrank_ker
    omega

private theorem rankDrop_sigmaCompact (atlas : EmbeddedAtlas (Site δ) V I) (a : Fin (r+1) → I) :
    IsSigmaCompact (secantMap (chartSites atlas a) '' rankDrop (chartSites atlas a) (sourceTuples atlas a)) := by
  let U := sourceTuples atlas a
  let f := secantMap (chartSites atlas a)
  have ho : IsOpen U := by
    change IsOpen {z : Parameters δ r | ∀ i, z.1 i ∈ (atlas.chart (a i)).source}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (atlas.chart (a i)).open_source.preimage (by fun_prop)
  let : LocallyCompactSpace U := ho.locallyCompactSpace
  have hs (z : U) : ContDiffAt ℝ 1 f z.val := contDiffAt_secantMap (chart_smooth atlas a z.val z.property)
  have hc : Continuous (fun z : U => fderiv ℝ f z.val) := continuous_iff_continuousAt.mpr
    fun z => ((hs z).continuousAt_fderiv (by norm_num)).comp continuous_subtype_val.continuousAt
  let T : Set U := {z | ¬Function.Injective (fderiv ℝ f z.val)}
  have hT : IsClosed T := (ContinuousLinearMap.isOpen_injective.preimage hc).isClosed_compl
  have hσ : IsSigmaCompact T := isSigmaCompact_univ.of_isClosed_subset hT (subset_univ _)
  have cont : Continuous (fun z : U => f z.val) := continuous_iff_continuousAt.mpr
    fun z => (hs z).continuousAt.comp continuous_subtype_val.continuousAt
  have eqn : secantMap (chartSites atlas a) '' rankDrop (chartSites atlas a) U =
      (fun z : U => f z.val) '' T := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,hr⟩,rfl⟩
      exact ⟨⟨z,hz⟩,(rank_lt_iff _).mp hr,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,⟨z.property,(rank_lt_iff _).mpr hz⟩,rfl⟩
  rw [show sourceTuples atlas a = U from rfl,eqn]
  exact hσ.image cont

private theorem resonant_covered (atlas : EmbeddedAtlas (Site δ) V I) (hd : d=(r+1)*(δ+1)) :
    deficient r V ⊆ ⋃ a : Fin (r+1) → I,
      secantMap (chartSites atlas a) '' rankDrop (chartSites atlas a) (sourceTuples atlas a) := by
  rintro q ⟨F,hmin,hcard,hV,hr⟩
  obtain ⟨a,z,src,_,_,image,hfirst,hlast,hq⟩ := charts_of_minimal atlas hmin hcard hV
  have hspan := tangent_chord_span atlas a z src
  dsimp only at hspan
  rw [image] at hspan
  have hrank := secant_fderiv_range (chartSites atlas a) z (chart_smooth atlas a z src)
    (fun i => (hfirst i).ne') hlast.ne'
  change chordTangents (chartSites atlas a) z = contactSpan (tangent V) (F : Set (Site d)) at hspan
  refine mem_iUnion.mpr ⟨a,z,⟨src,?_⟩,hq⟩
  rw [hrank,finrank_parameters]
  have halg : d-1 = (r+1)*δ+r := by rw [hd,Nat.mul_add,Nat.mul_one]; omega
  rw [hspan,← halg]
  exact hr

theorem deficient_carrier (atlas : EmbeddedAtlas (Site δ) V I) (hV : IsCompact V)
    (hδ : 0<δ) (hd : d=(r+1)*(δ+1)) :
    ∃ S : Set (Site d), deficient r V ⊆ S ∧ IsSigmaCompact S ∧ μH[(↑(d-1):ℝ)] S=0 := by
  classical
  obtain ⟨J,cov⟩ := finite_subatlas atlas hV
  let A := subatlas atlas J cov
  refine ⟨_,resonant_covered A hd,
    isSigmaCompact_iUnion _ (fun a => rankDrop_sigmaCompact A a),?_⟩
  exact measure_iUnion_null_iff.mpr fun a =>
    rankDrop_image_null hδ hd _ _ (fun z hz => chart_smooth A a z hz)

theorem ae_avoid_low_and_deficient {k : ℕ} {V : Set (Site (k+1))}
    (atlas : EmbeddedAtlas (Site δ) V I) (hV : IsCompact V) (hδ : 0<δ) :
    ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume), ∀ r : ℕ,
      ((r+1)*(δ+1)<k+1 → Disjoint (segment ℝ p.1 p.2) (secants r V)) ∧
      ((r+1)*(δ+1)=k+1 → Disjoint (segment ℝ p.1 p.2) (deficient r V)) := by
  have res (r : ℕ) : ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      (r+1)*(δ+1)=k+1 → Disjoint (segment ℝ p.1 p.2) (deficient r V) := by
    by_cases hd : (r+1)*(δ+1)=k+1
    · obtain ⟨S,hsub,hS,hn⟩ := deficient_carrier atlas hV hδ hd.symm
      have avoid : ∀ᵐ p ∂(volume.prod volume), p ∉ badEndpoints S := by
        apply ae_iff.mpr
        simp only [not_not,ofPred_mem_eq]
        exact badEndpoints_null_of_sigmaCompact hS (by simpa using hn)
      filter_upwards [avoid] with p hp
      intro _
      apply Set.disjoint_left.mpr
      intro q hq hbad
      rw [segment_eq_image'] at hq
      obtain ⟨t,ht,rfl⟩ := hq
      exact hp ⟨⟨t,ht⟩,hsub hbad⟩
    · exact Filter.Eventually.of_forall (fun _ h => (hd h).elim)
  filter_upwards [ae_avoid_subcritical atlas hV,ae_all_iff.mpr res] with p hl hr
  exact fun r => ⟨hl r,hr r⟩

end Crossings.SubcriticalSecants
