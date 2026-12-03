-- Finiteness of ordinary contacts and stability of the gap away from their charts.
import Crossings.OrdinaryPower
import Crossings.SphereSupport
import Mathlib.Topology.DiscreteSubset

open Set Filter
open scoped Topology

noncomputable section

namespace Crossings.FiniteContacts

open OrdinaryPower SphereSupport SupportSlopes

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev ballContacts (V : Set F) (b : F × ℝ) : Set F :=
  contacts V height (powerPlane b.1 (b.2 ^ 2))

theorem mem_ballContacts {V : Set F} {b : F × ℝ} {p : F} :
    p ∈ ballContacts V b ↔ p ∈ V ∧ chartPower id (b,p) = 0 := by
  have e : gap height (powerPlane b.1 (b.2 ^ 2)) p = chartPower id (b,p) :=
    gap_eq_power b.1 p (b.2 ^ 2)
  rw [← e]
  change (_ ∧ _ = _) ↔ _ ∧ _ - _ = 0
  rw [sub_eq_zero]
  exact and_congr_right fun _ => eq_comm

private theorem power_nonneg_of_support {V : Set F} {b : F × ℝ}
    (hb : IsSupport V height (powerPlane b.1 (b.2^2))) {p : F} (hp : p ∈ V) :
    0 ≤ chartPower id (b,p) := by
  change 0 ≤ ‖p-b.1‖^2 - b.2^2
  rw [← gap_eq_power]
  exact sub_nonneg.mpr (hb p hp)

omit [InnerProductSpace ℝ F] in
private theorem continuous_power : Continuous (chartPower (id : F → F)) := by
  unfold chartPower
  fun_prop

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure OrdinaryContactChart (V : Set F) (b : F × ℝ) (p : F) where
  map : E → F
  origin : E
  at_origin : map origin = p
  smooth : ContDiffAt ℝ 2 map origin
  maps_into : ∀ᶠ x in 𝓝 origin, map x ∈ V
  neighbourhoods : ∀ W ∈ 𝓝 origin, map '' W ∈ 𝓝[V] p
  ordinary : ∀ u : E, ‖u‖ = 1 → 0 < curvature (chartPower map) (b,origin) (0,u)

variable {E} [ProperSpace E]

theorem finite_ordinary_contacts {V : Set F} (hV : IsCompact V) (b : F × ℝ)
    (hempty : IsSupport V height (powerPlane b.1 (b.2^2)))
    (charts : ∀ p ∈ ballContacts V b, Nonempty (OrdinaryContactChart E V b p)) :
    (ballContacts V b).Finite := by
  have hset : ballContacts V b = V ∩ {p | chartPower id (b,p) = 0} :=
    Set.ext fun _ => mem_ballContacts
  have hcompact : IsCompact (ballContacts V b) := by
    rw [hset]
    exact hV.inter_right (isClosed_eq (continuous_power.comp (continuous_const.prodMk continuous_id))
      continuous_const)
  apply hcompact.finite
  apply IsDiscrete.of_nhdsWithin
  intro p hp
  obtain ⟨ch⟩ := charts p hp
  have h0 : chartPower ch.map (b,ch.origin) = 0 := by
    simpa [chartPower, ch.at_origin] using (mem_ballContacts.mp hp).2
  have hmin : IsLocalMin (fun x => chartPower ch.map (b,x)) ch.origin := by
    change ∀ᶠ x in 𝓝 ch.origin, chartPower ch.map (b,ch.origin) ≤ chartPower ch.map (b,x)
    rw [h0]
    exact ch.maps_into.mono fun x hx => power_nonneg_of_support hempty hx
  obtain ⟨r,hr,c,hc,_,_,hq⟩ := compact_chart_minima (chartPower ch.map) (fun _ : Unit => b)
    (fun _ => ch.origin) continuous_const continuous_const
    (fun _ => chartPower_contDiffAt b ch.origin ch.smooth) (fun _ => hmin) (fun _ => ch.ordinary)
  have hpic := ch.neighbourhoods (Metric.ball ch.origin r) (Metric.ball_mem_nhds _ hr)
  have hsub : ballContacts V b ⊆ V := fun _ hx => (mem_ballContacts.mp hx).1
  apply le_pure_iff.mpr
  filter_upwards [nhdsWithin_mono p hsub hpic, self_mem_nhdsWithin] with y hy hcont
  obtain ⟨x,hx,rfl⟩ := hy
  have hzero : chartPower ch.map (b,x) = 0 := (mem_ballContacts.mp hcont).2
  have hlow := (hq () x (by simpa [Metric.mem_ball, dist_eq_norm] using hx)).1
  rw [h0,hzero,zero_add] at hlow
  have he : x = ch.origin := by
    by_contra hne
    exact (not_lt.mpr hlow) (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))
  simpa only [he, mem_singleton_iff] using ch.at_origin

theorem exterior_gap_compact_family {V : Set F} (hV : IsCompact V)
    {K : Set (F × ℝ)} (hK : IsCompact K) {U : Set F} (hu : IsOpen U)
    (hs : ∀ b ∈ K, IsSupport V height (powerPlane b.1 (b.2^2)))
    (hc : ∀ b ∈ K, ballContacts V b ⊆ U) :
    ∃ η > (0 : ℝ), ∃ W : Set (F × ℝ), IsOpen W ∧ K ⊆ W ∧
      ∀ b ∈ W, ∀ p ∈ V \ U, η < chartPower id (b,p) := by
  let D := K ×ˢ (V \ U)
  have hD : IsCompact D := hK.prod (hV.diff hu)
  have pos (w : (F × ℝ) × F) (hw : w ∈ D) : 0 < chartPower id w := by
    have hnn := power_nonneg_of_support (hs w.1 hw.1) hw.2.1
    exact lt_of_le_of_ne hnn fun he => hw.2.2 (hc w.1 hw.1 (mem_ballContacts.mpr ⟨hw.2.1,he.symm⟩))
  have exists_gap : ∃ η > (0 : ℝ), ∀ w ∈ D, η < chartPower id w := by
    rcases D.eq_empty_or_nonempty with he | hn
    · exact ⟨1,one_pos,by simp [he]⟩
    obtain ⟨w,hw,hm⟩ := hD.exists_isMinOn hn continuous_power.continuousOn
    exact ⟨_,half_pos (pos w hw),fun _ hy => (half_lt_self (pos w hw)).trans_le (hm hy)⟩
  obtain ⟨η,hη,hl⟩ := exists_gap
  obtain ⟨W,T,hW,_,hKW,hT,hprod⟩ := generalized_tube_lemma hK (hV.diff hu)
    (isOpen_Ioi.preimage continuous_power) (show D ⊆ chartPower id ⁻¹' Ioi η from fun w hw => hl w hw)
  exact ⟨η,hη,W,hW,hKW,fun b hb p hp => hprod (mk_mem_prod hb (hT hp))⟩

theorem exterior_gap_near_ball {V : Set F} (hV : IsCompact V) (b₀ : F × ℝ)
    {U : Set F} (hu : IsOpen U) (hs : IsSupport V height (powerPlane b₀.1 (b₀.2^2)))
    (hc : ballContacts V b₀ ⊆ U) :
    ∃ η > (0 : ℝ), ∀ᶠ b in 𝓝 b₀, ∀ p ∈ V \ U, η < chartPower id (b,p) := by
  obtain ⟨η,hη,W,hW,hb,hw⟩ := exterior_gap_compact_family hV (isCompact_singleton (x := b₀))
    hu (by simpa using hs) (by simpa using hc)
  exact ⟨η,hη,eventually_of_mem (hW.mem_nhds (hb (mem_singleton b₀))) hw⟩

theorem finite_chart_neighbourhoods {V : Set F} (hV : IsCompact V)
    {K : Set (F × ℝ)} (hK : IsCompact K)
    (hs : ∀ b ∈ K, IsSupport V height (powerPlane b.1 (b.2^2)))
    (charts : ∀ b ∈ K, ∀ p ∈ ballContacts V b, Nonempty (OrdinaryContactChart E V b p))
    (U : K → F → Set F) (hopen : ∀ b, ∀ p ∈ ballContacts V b.val, IsOpen (U b p))
    (hcover : ∀ b, ∀ p ∈ ballContacts V b.val, p ∈ U b p) :
    ∃ centres : Finset K, ∃ N : ℕ, ∃ η > (0 : ℝ), ∀ b ∈ K,
      ∃ i ∈ centres, ∃ T : Finset F, (T : Set F) = ballContacts V i.val ∧ T.card ≤ N ∧
        ∀ x ∈ V \ ⋃ p ∈ T, U i p, η < chartPower id (b,x) := by
  classical
  let T (i : K) := (finite_ordinary_contacts hV i.val (hs i i.2) (charts i i.2)).toFinset
  have hT (i : K) : (T i : Set F) = ballContacts V i.val := Set.Finite.coe_toFinset _
  let O (i : K) := ⋃ p ∈ T i, U i p
  have ho (i : K) : IsOpen (O i) := isOpen_biUnion fun p hp =>
    hopen i p (hT i ▸ (show p ∈ (T i : Set F) from hp))
  have hc (i : K) : ballContacts V i.val ⊆ O i := by
    intro p hp
    exact mem_iUnion₂.mpr ⟨p, (hT i ▸ hp : p ∈ (T i : Set F)), hcover i p hp⟩
  have local_cover (i : K) : ∃ η > (0 : ℝ), ∃ W : Set (F × ℝ), IsOpen W ∧ i.val ∈ W ∧
      ∀ b ∈ W, ∀ x ∈ V \ O i, η < chartPower id (b,x) := by
    obtain ⟨η,hη,W,hW,hi,hx⟩ := exterior_gap_compact_family hV (isCompact_singleton (x := i.val))
      (ho i) (by simpa using hs i i.2) (by simpa using hc i)
    exact ⟨η,hη,W,hW,hi (mem_singleton _),hx⟩
  choose η hη W hW hcW hgap using local_cover
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover W hW
    (fun b hb => mem_iUnion.mpr ⟨⟨b,hb⟩,hcW ⟨b,hb⟩⟩)
  let gaps := insert (1 : ℝ) (S.image η)
  have hne : gaps.Nonempty := Finset.insert_nonempty _ _
  have hpos : 0 < gaps.min' hne := by
    have hm := gaps.min'_mem hne
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]
      exact one_pos
    · obtain ⟨i,_,heq⟩ := Finset.mem_image.mp he
      exact heq ▸ hη i
  refine ⟨S,S.sup (fun i => (T i).card),gaps.min' hne,hpos, ?_⟩
  intro b hb
  obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp (hS hb)
  refine ⟨i,hi,T i,hT i,Finset.le_sup (f := fun j => (T j).card) hi, ?_⟩
  intro x hx
  exact (gaps.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem η hi))).trans_lt
    (hgap i b hw x hx)

end Crossings.FiniteContacts
