-- Empty supporting spheres for the three helical germs in a compact embedded curve.
import Crossings.HelixGlobalFactors
import Crossings.ExactFamilyManifold

noncomputable section
namespace Crossings.HelixGlobal
open Set Filter Metric CircleGeometry HelicalAngularCharts HelicalContact ExactFamilyCharts
open scoped Topology ContDiff

def charts (Γ : Set Space) (T η : ℝ) : Charts where
  T₀ := T
  η := η
  Γ := Γ
  front := helix 0
  rear p := helix (rearIndex p)
  c := center
  radius _ := 2
  aB q := frontCoeff (q.1-q.2)
  aR p q := rearCoeff p (q.1-q.2)

@[simp] theorem charts_power (Γ : Set Space) (T η t : ℝ) (x : Space) :
    (charts Γ T η).P t x = power t x := by
  rw [Charts.poweq]
  change ‖x-center t‖^2-(2:ℝ)^2 = ‖x-center t‖^2-4
  norm_num

private theorem helix_distinct (t : ℝ) :
    helix (rearIndex true) t ≠ helix 0 t ∧ helix (rearIndex false) t ≠ helix 0 t ∧
    helix (rearIndex true) t ≠ helix (rearIndex false) t := by
  have root : 0<Real.sqrt 2 := by positivity
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> have h := congrArg (fun x : Space => x 2) eq
  · change Real.sqrt 2 + t = 0+t at h
    linarith
  · change -Real.sqrt 2 + t = 0+t at h
    linarith
  · change Real.sqrt 2 + t = -Real.sqrt 2+t at h
    linarith

private def neighborhood (r : ℝ) : Set Space := ⋃ i : Fin 3, helix i '' Ioo (-r) r

private theorem compact_remainder {Γ : Set Space} [ChartedSpace ℝ Γ] (compact : IsCompact Γ)
    {r : ℝ} (sites : ∀ i, MapsTo (helix i) (Ioo (-r) r) Γ) :
    IsCompact (Γ \ neighborhood r) := by
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp compact
  have ho : IsOpen ((↑) ⁻¹' (neighborhood r) : Set Γ) := by
    simp only [neighborhood,preimage_iUnion]
    apply isOpen_iUnion
    intro i
    exact ExactFamilyArcOpenness.relative_open isOpen_Ioo
      (helix_smooth i).continuous.continuousOn (helix_injective i).injOn (sites i)
  have eq : Γ \ neighborhood r =
      (Subtype.val : Γ→Space) '' (((↑) ⁻¹' (neighborhood r) : Set Γ)ᶜ) := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      exact ⟨⟨x,hx⟩,hn,rfl⟩
    · rintro ⟨x,hn,rfl⟩
      exact ⟨x.property,hn⟩
  rw [eq]
  exact ho.isClosed_compl.isCompact.image continuous_subtype_val

set_option maxHeartbeats 1000000 in
private theorem strict_on_remainder {E : Set Space} (hc : IsCompact E)
    (strict : ∀ x∈E, 2<‖x-center 0‖) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x∈E, 0<power t x := by
  let f (q : ℝ×Space) := power q.1 q.2
  have ct : Continuous f :=
    ((continuous_snd.sub (center_smooth.continuous.comp continuous_fst)).norm.pow 2).sub continuous_const
  have sub : ({0} : Set ℝ) ×ˢ E ⊆ f ⁻¹' Ioi 0 := by
    rintro ⟨t,x⟩ ⟨(rfl : t=0),hx⟩
    change 0 < ‖x-center 0‖^2-4
    nlinarith [strict x hx]
  obtain ⟨U,V,uo,_,zu,ev,inc⟩ :=
    generalized_tube_lemma isCompact_singleton hc (isOpen_Ioi.preimage ct) sub
  filter_upwards [uo.mem_nhds (singleton_subset_iff.mp zu)] with t ht
  intro x hx
  exact inc (a:=(t,x)) ⟨ht,ev hx⟩

theorem exists_charts {Γ : Set Space} [ChartedSpace ℝ Γ] (compact : IsCompact Γ)
    (germs : ∀ i : Fin 3, ∀ᶠ u in 𝓝 0, helix i u∈Γ)
    (outside : ∀ x∈Γ, (∀ i : Fin 3, x ≠ helix i 0) → 2 < ‖x-center 0‖)
    (bound : ℝ) (boundpos : 0<bound) :
    ∃ T : ℝ, T<bound ∧ Nonempty (Hyp (charts Γ T T)) := by
  have global_germ : ∀ᶠ u in 𝓝 0, ∀ i : Fin 3, helix i u∈Γ := Filter.eventually_all.mpr germs
  obtain ⟨G,Gpos,Gsite⟩ := Metric.mem_nhds_iff.mp global_germ
  obtain ⟨A,Apos,Acoef⟩ := Metric.mem_nhds_iff.mp coefficients_positive
  let r := min G A / 4
  have rpos : 0<r := by dsimp [r]; positivity
  have rG : r≤G := by dsimp [r]; linarith [min_le_left G A]
  have rA : 2*r<A := by dsimp [r]; linarith [min_le_right G A]
  have sites (i : Fin 3) : MapsTo (helix i) (Ioo (-r) r) Γ := by
    intro u hu
    apply Gsite (a:=u) _ i
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [hu.1,hu.2]
  have outer := strict_on_remainder (compact_remainder compact sites) (by
    intro x hx
    apply outside x hx.1
    intro i eq
    apply hx.2
    exact mem_iUnion.mpr ⟨i,0,⟨by linarith, rpos⟩,eq.symm⟩)
  obtain ⟨B,Bpos,Bout⟩ := Metric.mem_nhds_iff.mp outer
  let T := min (min r B) bound / 4
  have Tpos : 0<T := by dsimp [T]; positivity
  have Tr : 2*T<r := by dsimp [T]; linarith [(min_le_left (min r B) bound).trans (min_le_left r B)]
  have TB : T<B := by dsimp [T]; linarith [(min_le_left (min r B) bound).trans (min_le_right r B)]
  have Tb : T<bound := by dsimp [T]; linarith [min_le_right (min r B) bound]
  let g := charts Γ T T
  let : ChartedSpace ℝ g.Γ := ‹ChartedSpace ℝ Γ›
  have ji : g.J ⊆ Ioo (-r) r := by
    intro u hu
    change -T≤u ∧ u≤T+T at hu
    constructor <;> linarith [hu.1,hu.2]
  have cf {u t : ℝ} (hu : u∈Ioo (-r) r) (ht : t∈g.T) :
      0<frontCoeff (u-t) ∧ ∀ p, 0<rearCoeff p (u-t) := by
    apply Acoef
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    change 0≤t ∧ t≤T at ht
    constructor <;> linarith [hu.1,hu.2,ht.1,ht.2]
  refine ⟨T,Tb,⟨ExactFamilyManifold.from_embedded_arcs g (helix_injective 0).injOn
    (fun p => (helix_injective (rearIndex p)).injOn) Tpos Tpos compact univ isOpen_univ
    convex_univ (subset_univ _) (fun _ _ => (helix_smooth 0).contDiffAt)
    (fun p _ _ => (helix_smooth (rearIndex p)).contDiffAt) (fun _ _ => center_smooth.contDiffAt)
    (fun _ _ => contDiffAt_const) (fun t _ => helix_regular 0 t) (fun t _ => helix_distinct t)
    ((sites 0).mono_left ji) (fun p => (sites (rearIndex p)).mono_left ji)
    ((frontCoeff_continuous.comp (continuous_fst.sub continuous_snd)).continuousOn)
    (fun p => ((rearCoeff_continuous p).comp (continuous_fst.sub continuous_snd)).continuousOn)
    (fun _ hq => (cf (ji hq.1) hq.2).1) (fun p _ hq => (cf (ji hq.1) hq.2).2 p)
    ?_ ?_ ?_⟩⟩
  · intro t _ u _
    exact (charts_power Γ T T t _).trans ((helix_power_front t u).trans (front_factor _))
  · intro p t _ u _
    exact (charts_power Γ T T t _).trans ((helix_power_rear p t u).trans (rear_factor p _))
  · intro t ht x hx nf nx ny
    rw [charts_power]
    by_cases near : x∈neighborhood r
    · obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp near
      have unit : u ≠ t := by
        rintro rfl
        fin_cases i
        · exact nf rfl
        · exact nx rfl
        · exact ny rfl
      have ne := sub_ne_zero.mpr unit
      fin_cases i
      · change 0<power t (helix 0 u)
        rw [helix_power_front,front_factor]
        exact mul_pos (cf hu ht).1 (by positivity)
      · change 0<power t (helix (rearIndex true) u)
        rw [helix_power_rear,rear_factor]
        exact mul_pos ((cf hu ht).2 true) (sq_pos_of_ne_zero ne)
      · change 0<power t (helix (rearIndex false) u)
        rw [helix_power_rear,rear_factor]
        exact mul_pos ((cf hu ht).2 false) (sq_pos_of_ne_zero ne)
    · apply Bout (a:=t) _ x ⟨hx,near⟩
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      change 0≤t ∧ t≤T at ht
      constructor <;> linarith [ht.1,ht.2]

end Crossings.HelixGlobal
