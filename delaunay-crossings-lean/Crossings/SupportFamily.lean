-- Supporting balls above compact subsets of the interior of the convex hull.
import Crossings.SphereSupport
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

namespace Crossings.SupportFamily

open Set Metric Crossings.SupportSlopes Crossings.SphereSupport
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def family (V Q : Set E) : Set (E × E × ℝ) :=
  {z | z.1 ∈ Q ∧ 0 ≤ z.2.2 ∧ Disjoint V (ball z.2.1 z.2.2) ∧
    z.1 ∈ convexHull ℝ (V ∩ sphere z.2.1 z.2.2)}

omit [FiniteDimensional ℝ E] in
theorem mem_family_graph {V Q : Set E} {z : E × E × ℝ} :
    z ∈ family V Q ↔ z.1 ∈ Q ∧ 0 ≤ z.2.2 ∧ (∀ p ∈ V, z.2.2 ≤ dist p z.2.1) ∧
      (z.1, (powerPlane z.2.1 (z.2.2 ^ 2)).eval z.1) ∈ liftedHull V height := by
  have he : Disjoint V (ball z.2.1 z.2.2) ↔ ∀ p ∈ V, z.2.2 ≤ dist p z.2.1 := by
    simp only [Set.disjoint_left, mem_ball, not_lt]
  constructor
  · rintro ⟨hq, hr, hem, hc⟩
    refine ⟨hq, hr, he.mp hem, (mem_cell_iff_graph_mem ((support_iff_empty_ball _ _ hr).mpr hem) _).mp ?_⟩
    simpa only [cell, contacts_eq_sphere _ _ hr] using hc
  · rintro ⟨hq, hr, hp, hg⟩
    have hem := he.mpr hp
    have hc := (mem_cell_iff_graph_mem ((support_iff_empty_ball _ _ hr).mpr hem) _).mpr hg
    exact ⟨hq, hr, hem, by simpa only [cell, contacts_eq_sphere _ _ hr] using hc⟩

theorem isClosed_family {V Q : Set E} (hV : IsCompact V) (hQ : IsClosed Q) :
    IsClosed (family V Q) := by
  let ten : E × E × ℝ → E × ℝ := fun z => (z.1, (powerPlane z.2.1 (z.2.2 ^ 2)).eval z.1)
  have ht : Continuous ten := by dsimp [ten, powerPlane, Plane.eval]; fun_prop
  have ha : IsClosed {z : E × E × ℝ | ∀ p ∈ V, z.2.2 ≤ dist p z.2.1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  have hid : family V Q = (Prod.fst ⁻¹' Q) ∩ ({z : E × E × ℝ | 0 ≤ z.2.2} ∩
      ({z | ∀ p ∈ V, z.2.2 ≤ dist p z.2.1} ∩ (ten ⁻¹' liftedHull V height))) :=
    Set.ext fun _ => mem_family_graph
  rw [hid]
  exact (hQ.preimage continuous_fst).inter ((isClosed_le continuous_const (by fun_prop)).inter
    (ha.inter ((compact_liftedHull_closed hV).preimage ht)))

theorem lowerHeight_le_cap {V : Set E} (hV : IsCompact V) {M : ℝ}
    (hM : ∀ x ∈ V, height x ≤ M) {q : E} (hq : q ∈ convexHull ℝ V) :
    lowerHeight V height q ≤ M := by
  obtain ⟨z, hz⟩ := fiber_nonempty (H := height) hq
  apply ((lowerHeight_is_min_of_compact hV hq).2 hz).trans
  apply convexHull_min (t := {p : E × ℝ | p.2 ≤ M}) _ _ hz
  · rintro _ ⟨x, hx, rfl⟩
    exact hM x hx
  · intro x hx y hy a b ha hb hab
    change a * x.2 + b * y.2 ≤ M
    change x.2 ≤ M at hx
    change y.2 ≤ M at hy
    calc
      _ ≤ a*M+b*M := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = M := by rw [← add_mul, hab, one_mul]

theorem exists_bound {V Q : Set E} (hV : IsCompact V) (hQ : IsCompact Q)
    (hi : Q ⊆ interior (convexHull ℝ V)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ family V Q, ‖z.2.1‖ ≤ C ∧ z.2.2 ≤ C := by
  obtain ⟨B, hB⟩ := hV.isBounded.exists_norm_le
  let R := max 1 B
  have hR : 0 ≤ R := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hxR : ∀ x ∈ V, ‖x‖ ≤ R := fun x hx => (hB x hx).trans (le_max_right _ _)
  obtain ⟨ε, hε, hth⟩ := hQ.exists_cthickening_subset_open isOpen_interior hi
  let C := R^2 / ε
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) hε.le
  refine ⟨R+C, add_nonneg hR hC, ?_⟩
  rintro ⟨q,c,r⟩ ⟨hq,hr,hem,hqcell⟩
  have hb : closedBall q ε ⊆ convexHull ℝ V :=
    ((closedBall_subset_cthickening hq ε).trans hth).trans interior_subset
  let zeroP : Plane E := ⟨0,0⟩
  have hz : IsSupport V height zeroP := by intro x _; simp [zeroP, Plane.eval, height]
  have hs := (support_iff_empty_ball V c hr).mpr hem
  have hc : q ∈ cell V height (powerPlane c (r^2)) := by
    simpa only [cell, contacts_eq_sphere _ _ hr] using hqcell
  have hbound := (one_support hs hz hc hε (sq_nonneg R) hb (fun x hx => by
    simpa [zeroP, Plane.eval] using lowerHeight_le_cap hV (fun y hy => by
      exact pow_le_pow_left₀ (norm_nonneg y) (hxR y hy) 2) (hb hx))).1
  change ‖(2:ℝ) • c - 0‖ ≤ C at hbound
  norm_num [norm_smul, Real.norm_eq_abs] at hbound
  have hcn : ‖c‖ ≤ C := by linarith [norm_nonneg c]
  obtain ⟨p,hp⟩ := convexHull_nonempty_iff.mp (show (convexHull ℝ (V ∩ sphere c r)).Nonempty from ⟨q,hqcell⟩)
  have hpD : dist p c = r := hp.2
  exact ⟨by dsimp; linarith, by
    change r ≤ R+C
    rw [← hpD, dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hxR p hp.1) hcn)⟩

theorem isCompact_family {V Q : Set E} (hV : IsCompact V) (hQ : IsCompact Q)
    (hi : Q ⊆ interior (convexHull ℝ V)) : IsCompact (family V Q) := by
  obtain ⟨C, _, hC⟩ := exists_bound hV hQ hi
  apply (hQ.prod ((isCompact_closedBall (0:E) C).prod (isCompact_Icc (a:=0) (b:=C)))).of_isClosed_subset
    (isClosed_family hV hQ.isClosed)
  intro z hz
  exact ⟨hz.1, by simpa using (hC z hz).1, hz.2.1, (hC z hz).2⟩

theorem exists_ball_at {V : Set E} (hV : IsCompact V) {q : E}
    (hq : q ∈ interior (convexHull ℝ V)) :
    ∃ c r, (q,c,r) ∈ family V {q} := by
  let K := convexHull ℝ V
  let L := lowerHeight V height
  let T := {p : E × ℝ | p.1 ∈ K ∧ L p.1 ≤ p.2}
  let zeroP : Plane E := ⟨0,0⟩
  have hz : IsSupport V height zeroP := by intro x _; simp [zeroP, Plane.eval, height]
  have hcv : Convex ℝ T := (lowerHeight_convexOn hz (compact_liftedHull_closed hV)).convex_epigraph
  obtain ⟨M,hM⟩ := (hV.image (f:=height) (by unfold height; fun_prop)).bddAbove
  have hcap (x : E) (hx : x ∈ K) : L x ≤ M :=
    lowerHeight_le_cap hV (fun y hy => hM ⟨y,hy,rfl⟩) hx
  have htop : (q,M+1) ∈ interior T := by
    have hin : interior K ×ˢ Ioi M ⊆ T := fun p hp =>
      ⟨interior_subset hp.1, (hcap _ (interior_subset hp.1)).trans (le_of_lt hp.2)⟩
    exact interior_maximal hin (isOpen_interior.prod isOpen_Ioi) ⟨hq, by simp⟩
  have hbot : (q,L q) ∉ interior T := by
    intro h
    have hc : Continuous (fun t : ℝ => (q,t)) := continuous_const.prodMk continuous_id
    have hin : (fun t : ℝ => (q,t)) ⁻¹' interior T ⊆ Ici (L q) := fun _ ht => (interior_subset ht).2
    have hi := interior_maximal hin (isOpen_interior.preimage hc) (a:=L q) h
    simp at hi
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hbot
  have wall (p : E × ℝ) (hp : p ∈ T) : f p ≤ f (q,L q) := by
    apply closure_minimal (s:=interior T) (t:=f ⁻¹' Iic (f (q,L q)))
      (fun x hx => (hf x hx).le) (isClosed_Iic.preimage f.continuous)
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior ⟨_,htop⟩]
    exact subset_closure hp
  let u := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let a := f (0,1)
  have split (x : E) (y : ℝ) : f (x,y) = u x + y*a := by
    change f (x,y) = f (x,0) + y * f (0,1)
    have he : (x,y) = (x,0) + y • ((0:E), (1:ℝ)) := by simp
    conv_lhs => rw [he, map_add, map_smul]
    rfl
  have ha : a < 0 := by
    have hb := hf (q,M+1) htop
    rw [split, split] at hb
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr (hcap q (interior_subset hq))) h]
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let g := (InnerProductSpace.toDual ℝ E).symm u
  let P : Plane E := ⟨(-a)⁻¹ • g, L q - (-a)⁻¹ * u q⟩
  have ev (x : E) : P.eval x = (-a)⁻¹ * u x + (L q - (-a)⁻¹ * u q) := by
    simp [P, Plane.eval, g, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have hP : IsSupport V height P := by
    intro x hx
    have bound := wall (x,height x) ⟨subset_convexHull ℝ V hx, lowerHeight_le_site hz hx⟩
    rw [split, split] at bound
    rw [ev]
    apply (mul_le_mul_iff_of_pos_left (neg_pos.mpr ha)).mp
    have hid : -a * (-a)⁻¹ = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr ha.ne)
    calc
      -a * ((-a)⁻¹ * u x + (L q - (-a)⁻¹ * u q)) = u x - a * L q - u q := by
        linear_combination (u x - u q) * hid
      _ ≤ -a * height x := by linarith
  have hcell := (mem_cell_iff_support_attains hP (compact_liftedHull_closed hV) (interior_subset hq)).mpr
    (show P.eval q = L q by rw [ev]; ring)
  let c := center P
  let r := Real.sqrt (radiusSq P)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have heq : powerPlane c (r^2) = P := by
    rw [show r^2 = radiusSq P from Real.sq_sqrt (radiusSq_nonneg_of_cell hcell)]
    exact recover_plane P
  refine ⟨c,r, mem_singleton q, hr, (support_iff_empty_ball _ _ hr).mp ?_, ?_⟩
  · rwa [heq]
  · rw [← contacts_eq_sphere V c hr]
    change q ∈ cell V height (powerPlane c (r^2))
    rwa [heq]

theorem positive_power_off_contacts {V Q : Set E} (hV : IsCompact V) (hQ : IsCompact Q)
    (hi : Q ⊆ interior (convexHull ℝ V)) {U : Set ((E × E × ℝ) × E)} (hU : IsOpen U)
    (hc : ∀ z ∈ family V Q, ∀ x ∈ V, x ∈ sphere z.2.1 z.2.2 → (z,x) ∈ U) :
    ∃ η > (0:ℝ), ∀ z ∈ family V Q, ∀ x ∈ V, (z,x) ∉ U →
      η ≤ dist x z.2.1 ^ 2 - z.2.2 ^ 2 := by
  let S := (family V Q ×ˢ V) ∩ Uᶜ
  let g : ((E × E × ℝ) × E) → ℝ := fun p => dist p.2 p.1.2.1 ^ 2 - p.1.2.2 ^ 2
  have hK : IsCompact S := ((isCompact_family hV hQ hi).prod hV).inter_right hU.isClosed_compl
  by_cases hs : S.Nonempty
  · obtain ⟨⟨z,x⟩, hp, hm⟩ := hK.exists_isMinOn hs (show Continuous g by dsimp [g]; fun_prop).continuousOn
    have hf := (mem_family_graph.mp hp.1.1).2.2.1 x hp.1.2
    have hn : dist x z.2.1 ≠ z.2.2 := fun he => hp.2 (hc _ hp.1.1 _ hp.1.2 he)
    have hr := hp.1.1.2.1
    have hlt := lt_of_le_of_ne hf (Ne.symm hn)
    refine ⟨g (z,x), ?_, fun z' hz' y hy hout => hm ⟨⟨hz',hy⟩,hout⟩⟩
    change 0 < dist x z.2.1 ^ 2 - z.2.2 ^ 2
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < dist x z.2.1 + z.2.2 by linarith)]
  · exact ⟨1, one_pos, fun z hz x hx hu => (hs ⟨(z,x),⟨hz,hx⟩,hu⟩).elim⟩

end Crossings.SupportFamily
