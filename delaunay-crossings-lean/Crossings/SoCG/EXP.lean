-- Geometry of the sampled ellipsoids and contact surfaces.
import Crossings.MovingProfileExperiment
import Crossings.SharedSupportWalk

noncomputable section

open Set Metric MeasureTheory Real
open scoped InnerProductSpace ContDiff

namespace Crossings.SoCG

namespace EXP

open Crossings.MovingProfilePower Crossings.MovingProfileGeometry Crossings.MovingProfileExamples
open Crossings.RegularManifold Crossings.RegularContacts Crossings.SupportFamily
open Crossings.Secant (Site)

section Profiles

variable {δ : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

def TestedQuery (k : ℝ) (k0 : 0 ≤ k) (P : Site δ →L[ℝ] Z) (b g : ℝ) (v : Site δ) : Prop :=
  let a := √(level k (‖v‖^2))
  let c := center (Z:=Z) b v
  let R := dist (site P a v) c
  0 < a ∧ (1/2:ℝ) • site P a v + (1/2:ℝ) • site P (-a) v = query (Z:=Z) v ∧
  Disjoint (surface k P) (ball c R) ∧
  surface k P ∩ sphere c R = {site P a v, site P (-a) v} ∧
  (∀ (x : ℝ) (u : Site δ), x^2 = level k (‖u‖^2) →
      g * ‖u - v‖^2 ≤ dist (site P x u) c ^ 2 - R ^ 2) ∧
  (∀ p : surface k P, (p : Space (Site δ) Z) ∈ sphere c R →
      OrdinaryLocus.Ordinary (MovingProfileAtlas.atlas k k0 P).chart (c, R) p) ∧
  (∀ (z : Space (Site δ) Z) (r : ℝ), (query v, z, r) ∈ family (surface k P) univ → z = c ∧ r = R) ∧
  contactSpan (tangent (surface k P)) {site P a v, site P (-a) v} = ⊤ ∧
  query (Z:=Z) v ∈ interior (convexHull ℝ (surface k P)) ∧
  query (Z:=Z) v ∉ surface k P ∧
  query (Z:=Z) v ∈ regular (MovingProfileAtlas.atlas k k0 P)

theorem tested_query_projected (k : ℝ) (k0 : 0 ≤ k) (k1 : k ≤ 1) (P : Site δ →L[ℝ] Z)
    (surj : Function.Surjective P) {v : Site δ} (vs : ‖v‖^2 ≤ 5/256)
    (ip : ∀ u, ⟪P u, P v⟫_ℝ = ⟪u, v⟫_ℝ) :
    TestedQuery k k0 P (slope k (‖v‖^2)) (3/10) v := by
  have pos := MovingProfileContacts.pole_pos k1 vs
  have nv : ‖P v‖^2 = ‖v‖^2 := by
    have h := ip v
    simp only [real_inner_self_eq_norm_sq] at h
    exact h
  obtain ⟨apos, empty, sites⟩ := MovingProfileContacts.projected P k0 k1 vs ip
  let A := MovingProfileAtlas.atlas k k0 P
  have ord : ∀ z : surface k P, (z : Space (Site δ) Z) ∈ sphere (center (Z:=Z) (slope k (‖v‖^2)) v)
      (dist (site P (√(level k (‖v‖^2))) v) (center (Z:=Z) (slope k (‖v‖^2)) v)) →
      OrdinaryLocus.Ordinary A.chart (center (Z:=Z) (slope k (‖v‖^2)) v,
        dist (site P (√(level k (‖v‖^2))) v) (center (Z:=Z) (slope k (‖v‖^2)) v)) z := by
    intro z hz
    rcases sites.subset ⟨z.property, hz⟩ with plus | minus
    · exact MovingProfileOrdinary.projected P (sign:=1) (by norm_num) k0 k1 vs ip A z
        (by simpa [MovingProfileHessian.sheet] using plus) _
    · exact MovingProfileOrdinary.projected P (sign:=-1) (by norm_num) k0 k1 vs ip A z
        (by simpa [MovingProfileHessian.sheet] using mem_singleton_iff.mp minus) _
  have reg := MovingProfileRegular.of_ordinary P surj k v pos dist_nonneg empty sites A ord
  have old := in_family P (√(level k (‖v‖^2))) k v dist_nonneg empty sites
  refine ⟨apos, midpoint_eq P _ v, empty, sites, ?_, ord, ?_,
    MovingProfileTangents.contact_span P surj k v pos, reg.1, reg.2.1, reg⟩
  · intro x u leaf
    by_cases same : u = v
    · subst same
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (leaf.trans (sq_sqrt pos.le).symm) with rfl | rfl
      · simp
      · rw [MovingProfileContacts.rear_dist]
        simp
    · have g := MovingProfileGeometry.power_lower P k0 k1 vs (sq_sqrt pos.le) leaf nv (ip u) same
      dsimp only at g
      linarith
  · intro z r other
    exact MovingProfileUniqueness.unique P surj k v pos old other sites

theorem tested_query_flat [Subsingleton Z] {v : Site δ} (vs : ‖v‖^2 ≤ 5/256) :
    TestedQuery 0 le_rfl (0 : Site δ →L[ℝ] Z) 3 3 v := by
  have pos := MovingProfileContacts.pole_pos (k:=0) (by norm_num) vs
  obtain ⟨apos, empty, sites⟩ := MovingProfileContacts.unprojected_flat (Z:=Z) v vs
  let A := MovingProfileAtlas.atlas 0 le_rfl (0 : Site δ →L[ℝ] Z)
  have ord : ∀ z : surface 0 (0 : Site δ →L[ℝ] Z), (z : Space (Site δ) Z) ∈
      sphere (center (Z:=Z) 3 v) (dist (site 0 (√(level 0 (‖v‖^2))) v) (center (Z:=Z) 3 v)) →
      OrdinaryLocus.Ordinary A.chart
        (center (Z:=Z) 3 v, dist (site 0 (√(level 0 (‖v‖^2))) v) (center (Z:=Z) 3 v)) z := by
    intro z hz
    rcases sites.subset ⟨z.property, hz⟩ with plus | minus
    · exact MovingProfileOrdinary.flat (sign:=1) (by norm_num) vs A z
        (by simpa [MovingProfileHessian.sheet] using plus) _
    · exact MovingProfileOrdinary.flat (sign:=-1) (by norm_num) vs A z
        (by simpa [MovingProfileHessian.sheet] using mem_singleton_iff.mp minus) _
  have reg := MovingProfileRegular.of_ordinary _ no_row 0 v pos dist_nonneg empty sites A ord
  have old := in_family (0 : Site δ →L[ℝ] Z) (√(level 0 (‖v‖^2))) 0 v dist_nonneg empty sites
  refine ⟨apos, midpoint_eq _ _ v, empty, sites, ?_, ord, ?_,
    MovingProfileTangents.contact_span _ no_row 0 v pos, reg.1, reg.2.1, reg⟩
  · intro x u leaf
    have g := flat_power (Z:=Z) (u:=u) (v:=v) (x:=x) (a:=√(level 0 (‖v‖^2)))
      (by simpa [level] using sq_sqrt pos.le) (by simpa [level] using leaf)
    dsimp only at g
    linarith
  · intro z r other
    exact MovingProfileUniqueness.unique _ no_row 0 v pos old other sites

omit [FiniteDimensional ℝ Z] in

theorem flat_exact_power {v u : Site δ} {x : ℝ} (vs : ‖v‖^2 ≤ 5/256)
    (leaf : x^2 = level 0 (‖u‖^2)) :
    dist (site (0 : Site δ →L[ℝ] Z) x u) (center (Z:=Z) 3 v) ^ 2 -
      dist (site (0 : Site δ →L[ℝ] Z) (√(level 0 (‖v‖^2))) v) (center (Z:=Z) 3 v) ^ 2 =
      3 * ‖u - v‖^2 := by
  have pos := MovingProfileContacts.pole_pos (k:=0) (by norm_num) vs
  have g := flat_power (Z:=Z) (u:=u) (v:=v) (x:=x) (a:=√(level 0 (‖v‖^2)))
    (by simpa [level] using sq_sqrt pos.le) (by simpa [level] using leaf)
  exact g

variable [MeasurableSpace Z] [BorelSpace Z]

def TestedProfile (k : ℝ) (k0 : 0 ≤ k) (P : Site δ →L[ℝ] Z) (w : Site δ)
    (b : Site δ → ℝ) (g : ℝ) : Prop :=
  (∀ t : ℝ, |t| ≤ √5/16 → TestedQuery k k0 P (b (t • w)) g (t • w)) ∧
    MovingProfileExperiment.Verified k k0 P w

theorem profile_projected (dim : 0 < δ) (k : ℝ) (k0 : 0 ≤ k) (k1 : k ≤ 1) (P : Site δ →L[ℝ] Z)
    (surj : Function.Surjective P) (w : Site δ) (hw : ‖w‖ = 1)
    (row : ∀ u, ⟪P u, P w⟫_ℝ = ⟪u, w⟫_ℝ) :
    TestedProfile k k0 P w (fun v => slope k (‖v‖^2)) (3/10) := by
  have match' : ∀ (t : ℝ) (u : Site δ), ⟪P u, P (t • w)⟫_ℝ = ⟪u, t • w⟫_ℝ := by
    intro t u
    rw [map_smul, real_inner_smul_right, real_inner_smul_right, row]
  exact ⟨fun t ht => tested_query_projected k k0 k1 P surj (level_range hw ht) (match' t),
    MovingProfileExperiment.projected_case dim k k0 k1 P surj w hw match'⟩

theorem profile_flat [Subsingleton Z] (dim : 0 < δ) (w : Site δ) (hw : ‖w‖ = 1) :
    TestedProfile 0 le_rfl (0 : Site δ →L[ℝ] Z) w (fun _ => 3) 3 :=
  ⟨fun _ ht => tested_query_flat (level_range hw ht), MovingProfileExperiment.flat_case dim w hw⟩

end Profiles

theorem finrank_space (δ : ℕ) (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] :
    Module.finrank ℝ (Space (Site δ) Z) = 1 + δ + Module.finrank ℝ Z := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
    (WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]
  simp [add_assoc]

section Segments

variable {δ : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem norm_query (w : Site δ) : ‖query (Z:=Z) w‖ = 2 * ‖w‖ := by
  have e : query (Z:=Z) w = site (0 : Site δ →L[ℝ] Z) 0 w := by simp [site, query]
  have h4 : ‖query (Z:=Z) w‖^2 = (2 * ‖w‖)^2 := by
    rw [e, site_sq]
    simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h4

theorem tested_segment (w : Site δ) (hw : ‖w‖ = 1) :
    MovingProfileSeries.Q (Z:=Z) w =
      segment ℝ (-(√5/16) • query (Z:=Z) w) ((√5/16) • query (Z:=Z) w) ∧
    dist (-(√5/16) • query (Z:=Z) w) ((√5/16) • query (Z:=Z) w) = √5/4 ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ √5/16 →
      segment ℝ (-s • query (Z:=Z) w) (s • query (Z:=Z) w) ⊆ MovingProfileSeries.Q (Z:=Z) w ∧
      dist (-s • query (Z:=Z) w) (s • query (Z:=Z) w) = 4 * s) ∧
    (query (Z:=Z) w).ofLp.1 = 0 := by
  have hq : ‖query (Z:=Z) w‖ = 2 := by rw [norm_query, hw]; norm_num
  have len (s : ℝ) (hs : 0 ≤ s) : dist (-s • query (Z:=Z) w) (s • query (Z:=Z) w) = 4 * s := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, hq, Real.norm_eq_abs,
      show -s - s = -(2*s) by ring, abs_neg, abs_of_nonneg (by linarith)]
    ring
  have mem (t : ℝ) (ht : |t| ≤ √5/16) : t • query (Z:=Z) w ∈ MovingProfileSeries.Q (Z:=Z) w :=
    ⟨t, abs_le.mp ht, rfl⟩
  refine ⟨MovingProfileSeries.Q_segment w, ?_, ?_, rfl⟩
  · rw [len _ (by positivity)]
    ring
  · intro s s0 s1
    refine ⟨?_, len s s0⟩
    have conv : Convex ℝ (MovingProfileSeries.Q (Z:=Z) w) := by
      rw [MovingProfileSeries.Q_segment]
      exact convex_segment _ _
    exact conv.segment_subset (mem _ (by rw [abs_neg, abs_of_nonneg s0]; exact s1))
      (mem _ (by rw [abs_of_nonneg s0]; exact s1))

theorem contacts_smooth (k : ℝ) (k1 : k ≤ 1) (P : Site δ →L[ℝ] Z) {w : Site δ} (hw : ‖w‖ = 1)
    {t : ℝ} (ht : |t| ≤ √5/16) (sign : ℝ) :
    ContDiffAt ℝ ∞ (fun t : ℝ => site P (sign * √(level k (‖t • w‖^2))) (t • w)) t ∧
    ContDiffAt ℝ ∞ (fun t : ℝ => center (Z:=Z) (slope k (‖t • w‖^2)) (t • w)) t := by
  have e (t : ℝ) : ‖t • w‖^2 = t^2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hw, one_pow, mul_one]
  simp only [e]
  have pos : 0 < level k (t^2) := by
    have h := MovingProfileContacts.pole_pos k1 (level_range hw ht)
    rwa [e] at h
  have ha : ContDiffAt ℝ ∞ (fun t : ℝ => sign * √(level k (t^2))) t :=
    contDiffAt_const.mul ((show ContDiffAt ℝ ∞ (fun t : ℝ => level k (t^2)) t by
      unfold level; fun_prop).sqrt pos.ne')
  have hv : ContDiff ℝ ∞ (fun t : ℝ => t • w) := contDiff_id.smul contDiff_const
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (Site δ) Z).symm
  let K := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (Site δ × Z))).symm
  constructor
  · exact K.contDiff.contDiffAt.comp t (ha.prodMk (L.contDiff.contDiffAt.comp t
      (((contDiffAt_const (c:=(2:ℝ))).smul hv.contDiffAt).prodMk
        (ha.smul (P.contDiff.contDiffAt.comp t hv.contDiffAt)))))
  · have hb : ContDiffAt ℝ ∞ (fun t : ℝ => slope k (t^2) / 2) t := by
      unfold MovingProfilePower.slope; fun_prop
    exact K.contDiff.contDiffAt.comp t ((contDiffAt_const (c := (0:ℝ))).prodMk
      (L.contDiff.contDiffAt.comp t ((hb.smul hv.contDiffAt).prodMk contDiffAt_const)))

theorem contacts_move (P : Site δ →L[ℝ] Z) (a a' : ℝ) {v v' : Site δ} (ne : v ≠ v') :
    Disjoint ({site P a v, site P (-a) v} : Set (Space (Site δ) Z))
      {site P a' v', site P (-a') v'} := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have mid (x : ℝ) (u : Site δ) : (site P x u).ofLp.2.ofLp.1 = (2:ℝ) • u := rfl
  have h1 : y.ofLp.2.ofLp.1 = (2:ℝ) • v := by
    rcases hy with rfl | rfl <;> exact mid _ _
  have h2 : y.ofLp.2.ofLp.1 = (2:ℝ) • v' := by
    rcases hy' with rfl | rfl <;> exact mid _ _
  exact ne (smul_right_injective (Site δ) (by norm_num : (2:ℝ) ≠ 0) (h1.symm.trans h2))

end Segments

section Pole

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

theorem pole_identity {x : ℝ} {u : U} (leaf : x^2 = level 0 (‖u‖^2)) :
    ‖site (ContinuousLinearMap.id ℝ U) x u‖^2 - 1 = (3 + x^2) * ‖u‖^2 := by
  rw [site_sq]
  simp only [ContinuousLinearMap.id_apply]
  unfold level at leaf
  linear_combination leaf

theorem pole_block (s : ℝ) : site (ContinuousLinearMap.id ℝ U) s 0 = block s (0:U) (0:U) := by
  simp [site]

theorem norm_pole_block (s : ℝ) : ‖block s (0:U) (0:U)‖ = |s| := by
  have h := site_sq (ContinuousLinearMap.id ℝ U) s 0
  rw [pole_block] at h
  simp only [norm_zero, map_zero] at h
  have h' : ‖block s (0:U) (0:U)‖^2 = |s|^2 := by rw [h, sq_abs]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp h'

theorem pole_comb (s : ℝ) :
    ((1+s)/2:ℝ) • block (1:ℝ) (0:U) (0:U) + ((1-s)/2:ℝ) • block (-1:ℝ) (0:U) (0:U) =
      block s (0:U) (0:U) := by
  apply WithLp.ofLp_injective 2
  ext1
  · change (1+s)/2*1 + (1-s)/2*(-1) = s
    ring
  · apply WithLp.ofLp_injective 2
    ext1
    · change ((1+s)/2:ℝ) • (0:U) + ((1-s)/2:ℝ) • (0:U) = 0
      simp
    · change ((1+s)/2:ℝ) • (0:U) + ((1-s)/2:ℝ) • (0:U) = 0
      simp

theorem pole_chord_support :
    Disjoint (surface 0 (ContinuousLinearMap.id ℝ U)) (ball 0 1) ∧
    surface 0 (ContinuousLinearMap.id ℝ U) ∩ sphere 0 1 =
      {block 1 (0:U) (0:U), block (-1) (0:U) (0:U)} ∧
    ∀ s : ℝ, |s| ≤ 1 → (block s (0:U) (0:U), (0 : Space U U), (1:ℝ)) ∈
      family (surface 0 (ContinuousLinearMap.id ℝ U)) univ := by
  have ge : ∀ y ∈ surface 0 (ContinuousLinearMap.id ℝ U), 1 ≤ ‖y‖^2 ∧
      (‖y‖^2 = 1 → y = block 1 (0:U) (0:U) ∨ y = block (-1) (0:U) (0:U)) := by
    rintro y ⟨x, u, leaf, rfl⟩
    have id := pole_identity leaf
    have hu : 0 ≤ ‖u‖^2 := sq_nonneg _
    have hx : 0 ≤ x^2 := sq_nonneg _
    refine ⟨by nlinarith, fun h1 => ?_⟩
    have hz : ‖u‖^2 = 0 := by nlinarith
    have u0 : u = 0 := by simpa using hz
    subst u0
    have hx1 : x^2 = 1^2 := by simpa [level] using leaf
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1 with rfl | rfl
    · exact Or.inl (pole_block 1)
    · exact Or.inr (pole_block (-1))
  have p1 : block (1:ℝ) (0:U) (0:U) ∈ surface 0 (ContinuousLinearMap.id ℝ U) :=
    ⟨1, 0, by simp [level], pole_block 1⟩
  have pm : block (-1:ℝ) (0:U) (0:U) ∈ surface 0 (ContinuousLinearMap.id ℝ U) :=
    ⟨-1, 0, by simp [level], pole_block (-1)⟩
  have empty : Disjoint (surface 0 (ContinuousLinearMap.id ℝ U)) (ball 0 1) := by
    refine Set.disjoint_left.mpr fun y hy hb => ?_
    have h1 := (ge y hy).1
    rw [mem_ball_zero_iff] at hb
    nlinarith [norm_nonneg y]
  have contacts : surface 0 (ContinuousLinearMap.id ℝ U) ∩ sphere 0 1 =
      {block 1 (0:U) (0:U), block (-1) (0:U) (0:U)} := by
    ext y
    constructor
    · rintro ⟨hy, hs⟩
      rw [mem_sphere_zero_iff_norm] at hs
      rcases (ge y hy).2 (by rw [hs]; norm_num) with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | hy)
      · exact ⟨p1, by rw [mem_sphere_zero_iff_norm, norm_pole_block]; norm_num⟩
      · rw [mem_singleton_iff] at hy
        subst hy
        exact ⟨pm, by rw [mem_sphere_zero_iff_norm, norm_pole_block]; norm_num⟩
  refine ⟨empty, contacts, fun s hs => ⟨mem_univ _, zero_le_one, empty, ?_⟩⟩
  rw [contacts]
  obtain ⟨lo, hi⟩ := abs_le.mp hs
  exact segment_subset_convexHull (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _))
    ⟨(1+s)/2, (1-s)/2, by linarith, by linarith, by ring, pole_comb s⟩

end Pole

section PoleRegular

variable {δ : ℕ}

theorem pair_of_subset {E : Type*} [AddCommGroup E] [Module ℝ E] {p s q : E} {T : Set E}
    (inc : T ⊆ {p, s}) (hit : q ∈ convexHull ℝ T) (hp : q ≠ p) (hs : q ≠ s) : T = {p, s} := by
  apply Subset.antisymm inc
  have mem (x y : E) (h : T ⊆ {x, y}) (hy : q ≠ y) : x ∈ T := by
    by_contra no
    have single : T ⊆ {y} := by
      intro z hz
      rcases h hz with hx | hzy
      · exact (no (hx ▸ hz)).elim
      · exact hzy
    have qy := convexHull_mono single hit
    simp only [convexHull_singleton, mem_singleton_iff] at qy
    exact hy qy
  exact fun z hz => by
    rcases hz with rfl | hs'
    · exact mem _ _ inc hs
    · obtain rfl := mem_singleton_iff.mp hs'
      exact mem _ _ (by simpa only [Set.pair_comm z p] using inc) hp

theorem shared_mix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V Q : Set E}
    {p s q c z : E} {r R l : ℝ} (l0 : 0 < l) (l1 : l < 1) (mix : q = l • p + (1 - l) • s)
    (old : (q, c, r) ∈ family V Q) (new' : (q, z, R) ∈ family V Q)
    (pOld : p ∈ V ∩ sphere c r) (sOld : s ∈ V ∩ sphere c r) :
    p ∈ sphere z R ∧ s ∈ sphere z R := by
  let A := SphereSupport.powerPlane c (r^2)
  let B := SphereSupport.powerPlane z (R^2)
  have a : SupportSlopes.IsSupport V SphereSupport.height A :=
    (SphereSupport.support_iff_empty_ball V c old.2.1).mpr old.2.2.1
  have b : SupportSlopes.IsSupport V SphereSupport.height B :=
    (SphereSupport.support_iff_empty_ball V z new'.2.1).mpr new'.2.2.1
  have cq : q ∈ SupportSlopes.cell V SphereSupport.height A := by
    simpa only [A, SupportSlopes.cell, SphereSupport.contacts_eq_sphere _ _ old.2.1] using old.2.2.2
  have cq' : q ∈ SupportSlopes.cell V SphereSupport.height B := by
    simpa only [B, SupportSlopes.cell, SphereSupport.contacts_eq_sphere _ _ new'.2.1]
      using new'.2.2.2
  have eqn := (SupportSlopes.lowerHeight_eq_on_cell a cq).symm.trans
    (SupportSlopes.lowerHeight_eq_on_cell b cq')
  rw [mix, SupportSlopes.eval_at_mix _ _ _ (by ring), SupportSlopes.eval_at_mix _ _ _ (by ring)]
    at eqn
  have cp : p ∈ SupportSlopes.contacts V SphereSupport.height A := by
    simpa only [A, SphereSupport.contacts_eq_sphere _ _ old.2.1] using pOld
  have cs : s ∈ SupportSlopes.contacts V SphereSupport.height A := by
    simpa only [A, SphereSupport.contacts_eq_sphere _ _ old.2.1] using sOld
  have bp := b p pOld.1
  have bs := b s sOld.1
  have e1 : 0 ≤ l * (SphereSupport.height p - B.eval p) := mul_nonneg l0.le (sub_nonneg.mpr bp)
  have e2 : 0 ≤ (1 - l) * (SphereSupport.height s - B.eval s) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr bs)
  have sum0 : l * (SphereSupport.height p - B.eval p) +
      (1 - l) * (SphereSupport.height s - B.eval s) = 0 := by
    linear_combination eqn - l * cp.2 - (1 - l) * cs.2
  have t1 : l * (SphereSupport.height p - B.eval p) = 0 := by linarith
  have t2 : (1 - l) * (SphereSupport.height s - B.eval s) = 0 := by linarith
  have hp : B.eval p = SphereSupport.height p := by
    rcases mul_eq_zero.mp t1 with h | h
    · exact absurd h l0.ne'
    · linarith
  have hs : B.eval s = SphereSupport.height s := by
    rcases mul_eq_zero.mp t2 with h | h
    · exact absurd h (by linarith)
    · linarith
  have pp : p ∈ SupportSlopes.contacts V SphereSupport.height B := ⟨pOld.1, hp⟩
  have ss : s ∈ SupportSlopes.contacts V SphereSupport.height B := ⟨sOld.1, hs⟩
  rw [show SupportSlopes.contacts V SphereSupport.height B = V ∩ sphere z R from
    SphereSupport.contacts_eq_sphere _ _ new'.2.1] at pp ss
  exact ⟨pp.2, ss.2⟩

theorem pole_level : level 0 (‖(0:Site δ)‖^2) = 1 := by simp [level]

theorem pole_a : √(level 0 (‖(0:Site δ)‖^2)) = 1 := by rw [pole_level, Real.sqrt_one]

theorem pole_mix {s : ℝ} : block s (0:Site δ) (0:Site δ) =
    ((1+s)/2) • site (ContinuousLinearMap.id ℝ (Site δ)) (√(level 0 (‖(0:Site δ)‖^2))) 0 +
    (1 - (1+s)/2) • site (ContinuousLinearMap.id ℝ (Site δ)) (-√(level 0 (‖(0:Site δ)‖^2))) 0 := by
  rw [pole_a, pole_block, pole_block, show (1 - (1+s)/2 : ℝ) = (1-s)/2 by ring, pole_comb]

theorem pole_unique {s : ℝ} (hs : |s| < 1) {z : Space (Site δ) (Site δ)} {R : ℝ}
    (other : (block s (0:Site δ) (0:Site δ), z, R) ∈
      family (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) univ) : z = 0 ∧ R = 1 := by
  obtain ⟨_, sites, supp⟩ := pole_chord_support (U := Site δ)
  have old := supp s hs.le
  have pos : 0 < level 0 (‖(0:Site δ)‖^2) := by rw [pole_level]; norm_num
  obtain ⟨lo, hi⟩ := abs_lt.mp hs
  have ha : √(level 0 (‖(0:Site δ)‖^2)) = 1 := pole_a
  let plus := site (ContinuousLinearMap.id ℝ (Site δ)) (√(level 0 (‖(0:Site δ)‖^2))) 0
  let minus := site (ContinuousLinearMap.id ℝ (Site δ)) (-√(level 0 (‖(0:Site δ)‖^2))) 0
  have hp : plus ∈ surface 0 (ContinuousLinearMap.id ℝ (Site δ)) ∩ sphere 0 1 := by
    rw [sites]
    simp only [plus, ha, pole_block]
    exact mem_insert _ _
  have hm : minus ∈ surface 0 (ContinuousLinearMap.id ℝ (Site δ)) ∩ sphere 0 1 := by
    rw [sites]
    simp only [minus, ha, pole_block]
    exact mem_insert_of_mem _ (mem_singleton _)
  obtain ⟨hp', hm'⟩ := shared_mix (l := (1+s)/2) (by linarith) (by linarith) pole_mix old other hp hm
  have normal {p w : Space (Site δ) (Site δ)}
      (pr : MovingProfileTangents.Probe (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) p w)
      (hc : p ∈ sphere 0 1) (hz : p ∈ sphere z R) : ⟪z - 0, w⟫_ℝ = 0 := by
    have l := MovingProfileUniqueness.probe_normal pr old.2.2.1 hc
    have r' := MovingProfileUniqueness.probe_normal pr other.2.2.1 hz
    rw [inner_sub_left] at l r' ⊢
    linarith
  let W := (innerSL ℝ (z - 0)).ker
  have ch : plus - minus ∈ W := by
    have e (q : Space (Site δ) (Site δ)) (hr : plus ∈ sphere q (dist minus q)) :
        ‖plus‖^2 - 2*⟪q, plus⟫_ℝ = ‖minus‖^2 - 2*⟪q, minus⟫_ℝ := by
      have h := congrArg (fun t : ℝ => t^2) (mem_sphere.mp hr)
      simp only [dist_eq_norm, norm_sub_sq_real] at h
      rw [real_inner_comm plus q, real_inner_comm minus q]
      linarith
    have ec := e 0 ((mem_sphere.mp hm.2).symm ▸ hp.2)
    have ez := e z ((mem_sphere.mp hm').symm ▸ hp')
    change ⟪z - 0, plus - minus⟫_ℝ = 0
    simp only [inner_sub_left, inner_sub_right]
    simp only [inner_zero_left] at ec ⊢
    linarith
  have allW := MovingProfileSpan.span (ContinuousLinearMap.id ℝ (Site δ)) Function.surjective_id
    (sqrt_pos.mpr pos) 0 W ch (fun h => by
      obtain ⟨b, up, dn⟩ :=
        MovingProfileTangents.probes (ContinuousLinearMap.id ℝ (Site δ)) 0 0 h pos
      exact ⟨b, normal up hp.2 hp', normal dn hm.2 hm'⟩)
  have self : z - 0 ∈ W := allW ▸ Submodule.mem_top
  have self' : ⟪z - 0, z - 0⟫_ℝ = 0 := self
  have ce : z = 0 := by simpa using inner_self_eq_zero.mp self'
  subst ce
  exact ⟨rfl, (mem_sphere.mp hp').symm.trans (mem_sphere.mp hp.2)⟩

theorem pole_inside {s : ℝ} (hs : |s| < 1) :
    block s (0:Site δ) (0:Site δ) ∈
      interior (convexHull ℝ (surface 0 (ContinuousLinearMap.id ℝ (Site δ)))) := by
  have pos : 0 < level 0 (‖(0:Site δ)‖^2) := by rw [pole_level]; norm_num
  obtain ⟨lo, hi⟩ := abs_lt.mp hs
  let V := surface 0 (ContinuousLinearMap.id ℝ (Site δ))
  let plus := site (ContinuousLinearMap.id ℝ (Site δ)) (√(level 0 (‖(0:Site δ)‖^2))) 0
  let minus := site (ContinuousLinearMap.id ℝ (Site δ)) (-√(level 0 (‖(0:Site δ)‖^2))) 0
  have hp : plus ∈ V := ⟨_, 0, sq_sqrt pos.le, rfl⟩
  have hm : minus ∈ V := ⟨_, 0, by simpa only [neg_sq] using sq_sqrt pos.le, rfl⟩
  have dirs := MovingProfileSpan.span (ContinuousLinearMap.id ℝ (Site δ)) Function.surjective_id
    (sqrt_pos.mpr pos) 0 (vectorSpan ℝ V) (vsub_mem_vectorSpan ℝ hp hm) (fun h => by
      obtain ⟨b, up, dn⟩ :=
        MovingProfileTangents.probes (ContinuousLinearMap.id ℝ (Site δ)) 0 0 h pos
      exact ⟨b, MovingProfileInterior.probe_direction up hp,
        MovingProfileInterior.probe_direction dn hm⟩)
  have full := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty (k:=ℝ)
    (V:=Space (Site δ) (Site δ)) (P:=Space (Site δ) (Site δ)) (s:=V) ⟨plus, hp⟩).2 dirs
  have solid := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr full
  by_contra bad
  obtain ⟨F, ne, bound⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ V) bad solid
  have m : F (block s 0 0) = (1+s)/2 * F plus + (1 - (1+s)/2) * F minus := by
    rw [pole_mix]
    simp [plus, minus]
  have lp := bound _ (subset_convexHull ℝ V hp)
  have lm := bound _ (subset_convexHull ℝ V hm)
  have e1 : 0 ≤ (1+s)/2 * (F (block s 0 0) - F plus) := mul_nonneg (by linarith) (by linarith)
  have e2 : 0 ≤ (1 - (1+s)/2) * (F (block s 0 0) - F minus) :=
    mul_nonneg (by linarith) (by linarith)
  have t1 : (1+s)/2 * (F (block s 0 0) - F plus) = 0 := by nlinarith
  have t2 : (1 - (1+s)/2) * (F (block s 0 0) - F minus) = 0 := by nlinarith
  have pe : F plus = F (block s 0 0) := by
    rcases mul_eq_zero.mp t1 with h | h
    · exact absurd h (by linarith)
    · linarith
  have me : F minus = F (block s 0 0) := by
    rcases mul_eq_zero.mp t2 with h | h
    · exact absurd h (by linarith)
    · linarith
  have kernel : F.ker = ⊤ := MovingProfileSpan.span (ContinuousLinearMap.id ℝ (Site δ))
    Function.surjective_id (sqrt_pos.mpr pos) 0 F.ker (by
      change F (plus - minus) = 0
      rw [map_sub, pe, me, sub_self]) (fun h => by
      obtain ⟨b, up, dn⟩ :=
        MovingProfileTangents.probes (ContinuousLinearMap.id ℝ (Site δ)) 0 0 h pos
      exact ⟨b, MovingProfileInterior.probe_max up F
          (fun z hz => (bound _ (subset_convexHull ℝ V hz)).trans_eq pe.symm),
        MovingProfileInterior.probe_max dn F
          (fun z hz => (bound _ (subset_convexHull ℝ V hz)).trans_eq me.symm)⟩)
  apply ne
  ext z
  exact show z ∈ F.ker from kernel ▸ Submodule.mem_top

theorem pole_regular {s : ℝ} (hs : |s| < 1) :
    block s (0:Site δ) (0:Site δ) ∈
      regular (MovingProfileAtlas.atlas 0 le_rfl (ContinuousLinearMap.id ℝ (Site δ))) := by
  obtain ⟨lo, hi⟩ := abs_lt.mp hs
  have pos : 0 < level 0 (‖(0:Site δ)‖^2) := by rw [pole_level]; norm_num
  obtain ⟨_, sites, _⟩ := pole_chord_support (U := Site δ)
  refine ⟨pole_inside hs, ?_, ?_⟩
  · rintro ⟨x, u, leaf, eqn⟩
    have fx : x = s := congrArg (fun z : Space (Site δ) (Site δ) => z.ofLp.1) eqn
    have mx : (2:ℝ) • u = 0 := congrArg (fun z : Space (Site δ) (Site δ) => z.ofLp.2.ofLp.1) eqn
    have u0 : u = 0 := by
      rcases smul_eq_zero.mp mx with h | h
      · norm_num at h
      · exact h
    subst u0
    have hx : x^2 = 1 := by simpa [level] using leaf
    rw [fx] at hx
    nlinarith
  · intro z R other
    obtain ⟨rfl, rfl⟩ := pole_unique hs other
    have hc : MovingProfileGeometry.center (Z := Site δ) (slope 0 (‖(0:Site δ)‖^2)) (0:Site δ) = 0 := by
      simp [MovingProfileGeometry.center, block]
    refine ⟨fun p hp => ?_, fun F sub reps => ?_⟩
    · rcases sites.subset ⟨p.property, hp⟩ with plus | minus
      · have key := MovingProfileOrdinary.projected (ContinuousLinearMap.id ℝ (Site δ)) (sign:=1)
          (v := (0:Site δ)) (by norm_num) le_rfl zero_le_one (by norm_num) (fun _ => rfl)
          (MovingProfileAtlas.atlas 0 le_rfl (ContinuousLinearMap.id ℝ (Site δ))) p
          (by rw [plus]; simp [MovingProfileHessian.sheet, pole_block, level]) 1
        rwa [hc] at key
      · have key := MovingProfileOrdinary.projected (ContinuousLinearMap.id ℝ (Site δ)) (sign:=-1)
          (v := (0:Site δ)) (by norm_num) le_rfl zero_le_one (by norm_num) (fun _ => rfl)
          (MovingProfileAtlas.atlas 0 le_rfl (ContinuousLinearMap.id ℝ (Site δ))) p
          (by rw [mem_singleton_iff.mp minus]; simp [MovingProfileHessian.sheet, pole_block, level])
          1
        rwa [hc] at key
    · rw [sites] at sub
      have nq1 : block s (0:Site δ) (0:Site δ) ≠ block 1 0 0 := fun e => by
        have := congrArg (fun z : Space (Site δ) (Site δ) => z.ofLp.1) e
        change s = 1 at this
        linarith
      have nq2 : block s (0:Site δ) (0:Site δ) ≠ block (-1) 0 0 := fun e => by
        have := congrArg (fun z : Space (Site δ) (Site δ) => z.ofLp.1) e
        change s = -1 at this
        linarith
      rw [pair_of_subset sub reps.1 nq1 nq2]
      have cs := MovingProfileTangents.contact_span (ContinuousLinearMap.id ℝ (Site δ))
        Function.surjective_id 0 0 pos
      simp only [pole_a, pole_block] at cs
      exact cs

theorem pole_smul (t : ℝ) : t • block (1:ℝ) (0:Site δ) (0:Site δ) = block t 0 0 := by
  apply WithLp.ofLp_injective 2
  ext1
  · change t * 1 = t
    ring
  · apply WithLp.ofLp_injective 2
    ext1
    · change t • (0:Site δ) = 0
      simp
    · change t • (0:Site δ) = 0
      simp

theorem pole_segment_regular {ℓ : ℝ} (h1 : ℓ < 1) :
    (fun t : ℝ => t • block (1:ℝ) (0:Site δ) (0:Site δ)) '' Icc (-ℓ) ℓ ⊆
      regular (MovingProfileAtlas.atlas 0 le_rfl (ContinuousLinearMap.id ℝ (Site δ))) := by
  rintro _ ⟨t, ⟨lo, hi⟩, rfl⟩
  simp only [pole_smul]
  exact pole_regular (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem pole_axis_bound (dim : 0 < δ) {ℓ : ℝ} (h1 : ℓ < 1) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ (μ : Measure (surface 0 (ContinuousLinearMap.id ℝ (Site δ))))
      [IsProbabilityMeasure μ], ChartMass.BoundedDensity (Module.finrank ℝ (Site δ)) μ m M →
      ∀ s t : ℝ, |s| ≤ ℓ → |t| ≤ ℓ →
      ∀ n : ℕ, 0 < n → ∀ cells : (Fin n → Space (Site δ) (Site δ)) →
          Finset (Finset (Space (Site δ) (Site δ))),
        RegularPatches.EmptySpheres (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) cells →
        (∀ x ∈ WindowWalk.samplesIn (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) n,
          ∀ c ∈ cells x, c.card = Module.finrank ℝ (Space (Site δ) (Site δ)) + 1) →
        Measurable (fun x : WindowWalk.samplesIn (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) n =>
          ((SegmentCount.hits (cells x.1) (fun c => interior (WindowWalk.simplex c))
            (segment ℝ (block s (0:Site δ) 0) (block t 0 0))).card : ℝ)) →
        (∫ x, ((SegmentCount.hits (cells x) (fun c => interior (WindowWalk.simplex c))
            (segment ℝ (block s (0:Site δ) 0) (block t 0 0))).card : ℝ)
          ∂Occupancy.sampleLaw (IntrinsicWindows.ambientLaw μ) n) ≤ C := by
  obtain ⟨empty, sites, supp⟩ := pole_chord_support (U := Site δ)
  have p1 : block (1:ℝ) (0:Site δ) (0:Site δ) ∈ surface 0 (ContinuousLinearMap.id ℝ (Site δ)) := by
    have h : block (1:ℝ) (0:Site δ) (0:Site δ) ∈
        surface 0 (ContinuousLinearMap.id ℝ (Site δ)) ∩ sphere 0 1 := by
      rw [sites]
      exact mem_insert _ _
    exact h.1
  have : Nonempty (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) := ⟨⟨_, p1⟩⟩
  let Q := (fun t : ℝ => t • block (1:ℝ) (0:Site δ) (0:Site δ)) '' Icc (-ℓ) ℓ
  have hQ : IsCompact Q := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hδ : 0 < Module.finrank ℝ (Site δ) := by simpa using dim
  obtain ⟨C, hC, hb⟩ := SharedSupportWalk.common_ball_bound
    (MovingProfileAtlas.atlas 0 le_rfl (ContinuousLinearMap.id ℝ (Site δ)))
    (MovingProfileAtlas.compact 0 le_rfl _) hQ (pole_segment_regular h1) hδ hm hM
  have fam (s : ℝ) (hs : |s| ≤ ℓ) : (block s (0:Site δ) (0:Site δ), (0 : Space (Site δ) (Site δ)),
      (1:ℝ)) ∈ family (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) Q := by
    have hl : ℓ < 1 := h1
    obtain ⟨_, _, _, hull⟩ := supp s (by linarith [abs_le.mp hs])
    exact ⟨⟨s, abs_le.mp hs, pole_smul s⟩, zero_le_one, empty, hull⟩
  exact ⟨C, hC, fun μ _ hμ s t hs ht n hn cells he hc hmeas =>
    hb μ hμ _ _ 0 1 (fam s hs) (fam t ht) n hn cells he hc hmeas⟩

end PoleRegular

end EXP

open Crossings.MovingProfilePower Crossings.MovingProfileGeometry Crossings.MovingProfileExamples
open Crossings.Secant (Site)

theorem passage_moving_contacts :
    (EXP.TestedProfile 0 le_rfl (innerSL ℝ (direction 0)) (direction 0)
        (fun v => slope 0 (‖v‖^2)) (3/10) ∧ Module.finrank ℝ (Space (Site 2) ℝ) = 4) ∧
    (EXP.TestedProfile 0 le_rfl (ContinuousLinearMap.id ℝ (Site 2)) (direction 0)
        (fun v => slope 0 (‖v‖^2)) (3/10) ∧ Module.finrank ℝ (Space (Site 2) (Site 2)) = 5) ∧
    (EXP.TestedProfile 0 le_rfl (0 : Site 3 →L[ℝ] Site 0) (direction 1) (fun _ => 3) 3 ∧
        Module.finrank ℝ (Space (Site 3) (Site 0)) = 4) ∧
    (EXP.TestedProfile 0 le_rfl (innerSL ℝ (direction 1)) (direction 1)
        (fun v => slope 0 (‖v‖^2)) (3/10) ∧ Module.finrank ℝ (Space (Site 3) ℝ) = 5) ∧
    (EXP.TestedProfile 1 zero_le_one (innerSL ℝ (direction 0)) (direction 0)
        (fun v => slope 1 (‖v‖^2)) (3/10) ∧ Module.finrank ℝ (Space (Site 2) ℝ) = 4) ∧
    (EXP.TestedProfile 1 zero_le_one (ContinuousLinearMap.id ℝ (Site 2)) (direction 0)
        (fun v => slope 1 (‖v‖^2)) (3/10) ∧ Module.finrank ℝ (Space (Site 2) (Site 2)) = 5) := by
  have r2 (n : ℕ) : ∀ u, ⟪innerSL ℝ (direction n) u, innerSL ℝ (direction n) (direction n)⟫_ℝ =
      ⟪u, direction n⟫_ℝ := fun u => by simpa using (row (direction_unit n) 1).2 u
  have s2 (n : ℕ) := (row (direction_unit n) 0).1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact EXP.profile_projected (by norm_num) 0 le_rfl (by norm_num) _ (s2 0) _ (direction_unit 0) (r2 0)
  · rw [EXP.finrank_space]; simp
  · exact EXP.profile_projected (by norm_num) 0 le_rfl (by norm_num) _ Function.surjective_id _
      (direction_unit 0) (fun _ => rfl)
  · rw [EXP.finrank_space]; simp
  · exact EXP.profile_flat (Z := Site 0) (by norm_num) _ (direction_unit 1)
  · rw [EXP.finrank_space]; simp
  · exact EXP.profile_projected (by norm_num) 0 le_rfl (by norm_num) _ (s2 1) _ (direction_unit 1) (r2 1)
  · rw [EXP.finrank_space]; simp
  · exact EXP.profile_projected (by norm_num) 1 zero_le_one le_rfl _ (s2 0) _ (direction_unit 0) (r2 0)
  · rw [EXP.finrank_space]; simp
  · exact EXP.profile_projected (by norm_num) 1 zero_le_one le_rfl _ Function.surjective_id _
      (direction_unit 0) (fun _ => rfl)
  · rw [EXP.finrank_space]; simp

theorem experiments_tested_segments {δ : ℕ} {Z : Type} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (w : Site δ) (hw : ‖w‖ = 1) :
    MovingProfileSeries.Q (Z:=Z) w =
      segment ℝ (-(√5/16) • query (Z:=Z) w) ((√5/16) • query (Z:=Z) w) ∧
    dist (-(√5/16) • query (Z:=Z) w) ((√5/16) • query (Z:=Z) w) = √5/4 ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ √5/16 →
      segment ℝ (-s • query (Z:=Z) w) (s • query (Z:=Z) w) ⊆ MovingProfileSeries.Q (Z:=Z) w ∧
      dist (-s • query (Z:=Z) w) (s • query (Z:=Z) w) = 4 * s) ∧
    (query (Z:=Z) w).ofLp.1 = 0 ∧ (√5/4)/4 = √5/16 :=
  ⟨(EXP.tested_segment w hw).1, (EXP.tested_segment w hw).2.1, (EXP.tested_segment w hw).2.2.1,
    (EXP.tested_segment w hw).2.2.2, by ring⟩

theorem experiments_contacts_move {δ : ℕ} {Z : Type} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (P : Site δ →L[ℝ] Z) (k : ℝ) (w : Site δ) (hw : w ≠ 0)
    {t t' : ℝ} (ne : t ≠ t') :
    Disjoint ({site P (√(level k (‖t • w‖^2))) (t • w), site P (-√(level k (‖t • w‖^2))) (t • w)} :
        Set (Space (Site δ) Z))
      {site P (√(level k (‖t' • w‖^2))) (t' • w), site P (-√(level k (‖t' • w‖^2))) (t' • w)} :=
  EXP.contacts_move P _ _ (fun h => ne (smul_left_injective ℝ hw h))

theorem experiments_contacts_smooth {δ : ℕ} {Z : Type} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (k : ℝ) (k1 : k ≤ 1) (P : Site δ →L[ℝ] Z) {w : Site δ} (hw : ‖w‖ = 1)
    {t : ℝ} (ht : |t| ≤ √5/16) :
    ContDiffAt ℝ ∞ (fun t : ℝ => site P (√(level k (‖t • w‖^2))) (t • w)) t ∧
    ContDiffAt ℝ ∞ (fun t : ℝ => site P (-√(level k (‖t • w‖^2))) (t • w)) t ∧
    ContDiffAt ℝ ∞ (fun t : ℝ => center (Z:=Z) (slope k (‖t • w‖^2)) (t • w)) t := by
  refine ⟨?_, ?_, (EXP.contacts_smooth k k1 P hw ht 1).2⟩
  · simpa using (EXP.contacts_smooth k k1 P hw ht 1).1
  · simpa using (EXP.contacts_smooth k k1 P hw ht (-1)).1

theorem experiments_pole_chord {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    (∀ (x : ℝ) (u : U), x^2 = level 0 (‖u‖^2) →
      ‖site (ContinuousLinearMap.id ℝ U) x u‖^2 - 1 = (3 + x^2) * ‖u‖^2) ∧
    Disjoint (surface 0 (ContinuousLinearMap.id ℝ U)) (ball 0 1) ∧
    surface 0 (ContinuousLinearMap.id ℝ U) ∩ sphere 0 1 =
      {block 1 (0:U) (0:U), block (-1) (0:U) (0:U)} ∧
    ∀ s : ℝ, |s| ≤ 1 → (block s (0:U) (0:U), (0 : Space U U), (1:ℝ)) ∈
      SupportFamily.family (surface 0 (ContinuousLinearMap.id ℝ U)) univ :=
  ⟨fun _ _ leaf => EXP.pole_identity leaf, EXP.pole_chord_support⟩

theorem experiments_pole_axis_regular {δ : ℕ} {s : ℝ} (hs : |s| < 1) :
    block s (0:Site δ) (0:Site δ) ∈
      RegularManifold.regular (MovingProfileAtlas.atlas 0 le_rfl (ContinuousLinearMap.id ℝ (Site δ))) :=
  EXP.pole_regular hs

theorem experiments_pole_axis_bound {δ : ℕ} (dim : 0 < δ) {ℓ : ℝ} (h1 : ℓ < 1) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ (μ : Measure (surface 0 (ContinuousLinearMap.id ℝ (Site δ))))
      [IsProbabilityMeasure μ], ChartMass.BoundedDensity (Module.finrank ℝ (Site δ)) μ m M →
      ∀ s t : ℝ, |s| ≤ ℓ → |t| ≤ ℓ →
      ∀ n : ℕ, 0 < n → ∀ cells : (Fin n → Space (Site δ) (Site δ)) →
          Finset (Finset (Space (Site δ) (Site δ))),
        RegularPatches.EmptySpheres (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) cells →
        (∀ x ∈ WindowWalk.samplesIn (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) n,
          ∀ c ∈ cells x, c.card = Module.finrank ℝ (Space (Site δ) (Site δ)) + 1) →
        Measurable (fun x : WindowWalk.samplesIn (surface 0 (ContinuousLinearMap.id ℝ (Site δ))) n =>
          ((SegmentCount.hits (cells x.1) (fun c => interior (WindowWalk.simplex c))
            (segment ℝ (block s (0:Site δ) 0) (block t 0 0))).card : ℝ)) →
        (∫ x, ((SegmentCount.hits (cells x) (fun c => interior (WindowWalk.simplex c))
            (segment ℝ (block s (0:Site δ) 0) (block t 0 0))).card : ℝ)
          ∂Occupancy.sampleLaw (IntrinsicWindows.ambientLaw μ) n) ≤ C :=
  EXP.pole_axis_bound dim h1 hm hM

theorem experiments_scale_factors :
    (1024:ℝ) = 2^10 ∧ (65536:ℝ) = 2^16 ∧ (65536:ℝ) / 1024 = 64 ∧
    (65536:ℝ)^((1:ℝ)/2) / (1024:ℝ)^((1:ℝ)/2) = 8 ∧
    (65536:ℝ)^((1:ℝ)/3) / (1024:ℝ)^((1:ℝ)/3) = 4 ∧
    |(1:ℝ)/2 - 1/3 - 167/1000| < 1/1000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [← Real.div_rpow (by norm_num) (by norm_num), show (65536:ℝ)/1024 = 8^(2:ℕ) by norm_num,
      show ((1:ℝ)/2) = ((2:ℕ):ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  · rw [← Real.div_rpow (by norm_num) (by norm_num), show (65536:ℝ)/1024 = 4^(3:ℕ) by norm_num,
      show ((1:ℝ)/3) = ((3:ℕ):ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  · rw [abs_lt]
    constructor <;> norm_num

end Crossings.SoCG

end
