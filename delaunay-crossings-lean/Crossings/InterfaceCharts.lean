-- Uniform quadratic bounds on the two endpoint spheres in the named contact charts.
import Crossings.InterfaceLocalization
import Crossings.EmbeddedMinima

noncomputable section

namespace Crossings.InterfaceCharts

open Set Filter Metric Crossings.InterfaceLocalization Crossings.OrdinaryPower
open Crossings.OrdinaryLocus Crossings.FiniteContacts Crossings.SphereSupport Crossings.SupportSlopes
open scoped Topology

variable {X D E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {V : Set E} {x₀ : X}

theorem named_contact_bounds (B : X → E × ℝ) (z : X → V) (e : OpenPartialHomeomorph D V)
    (hB : ContinuousAt B x₀) (hz : ContinuousAt z x₀)
    (supp : ∀ᶠ x in 𝓝 x₀, IsSupport V height (powerPlane (B x).1 ((B x).2^2)))
    (zero : ∀ᶠ x in 𝓝 x₀, chartPower id (B x,(z x:E)) = 0)
    (ho : ChartOrdinary e (B x₀) (z x₀))
    (hd : ContDiffAt ℝ 2 (fun w => (e w:E)) (e.symm (z x₀)))
    (hi : Function.Injective (fderiv ℝ (fun w => (e w:E)) (e.symm (z x₀)))) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ w : X × V in 𝓝 (x₀,z x₀),
      c*(dist w.2 (z w.1))^2 ≤ chartPower id (B w.1,(w.2:E)) ∧
      chartPower id (B w.1,(w.2:E)) ≤ C*(dist w.2 (z w.1))^2 := by
  obtain ⟨r,hr,c,hc,C,hC,hlocal⟩ := EmbeddedMinima.ambient_branch e _ (z x₀)
    supp.self_of_nhds zero.self_of_nhds ho hd hi
  have hfst : ContinuousAt (Prod.fst : X × V → X) (x₀,z x₀) := continuous_fst.continuousAt
  have hsnd : ContinuousAt (Prod.snd : X × V → V) (x₀,z x₀) := continuous_snd.continuousAt
  have hzn := hz.tendsto.eventually (ball_mem_nhds (z x₀) (show 0 < 2*r by positivity))
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hfst.tendsto.eventually (hB.tendsto.eventually hlocal),
    hfst.tendsto.eventually supp,hfst.tendsto.eventually zero,hfst.tendsto.eventually hzn,
    hsnd.tendsto.eventually (ball_mem_nhds (z x₀) (show 0 < 2*r by positivity))] with w hw hsup hzero hzw hy
  obtain ⟨p,_,hquad⟩ := hw
  have hp : 0 ≤ chartPower id (B w.1,(p:E)) := by
    change 0 ≤ ‖(p:E)-(B w.1).1‖^2-(B w.1).2^2
    rw [← gap_eq_power]
    exact sub_nonneg.mpr (hsup _ p.property)
  have hd₀ := (hquad _ (mem_ball.mp hzw)).1
  rw [hzero] at hd₀
  have heq : z w.1 = p := by
    by_contra h
    linarith [mul_pos hc (sq_pos_of_pos (dist_pos.mpr h))]
  simpa only [← heq,hzero,zero_add] using hquad w.2 (mem_ball.mp hy)

def pointGap (B : E × ℝ) (p : V) : ℝ := chartPower id (B,(p:E))

def InChart (kind : Kind) (g h v c C β : ℝ) : Prop :=
  BothOrOwn kind (c*v^2 ≤ g ∧ g ≤ C*v^2) (c*v^2 ≤ h ∧ h ≤ C*v^2) ∧
    (kind = .extraLeft → β ≤ h-g) ∧ (kind = .extraRight → β ≤ g-h)

private theorem mono {kind : Kind} {g h v c c' C C' β β' : ℝ}
    (hc : c' ≤ c) (hC : C ≤ C') (hb : β' ≤ β) (hp : InChart kind g h v c C β) :
    InChart kind g h v c' C' β' := by
  have lo := mul_le_mul_of_nonneg_right hc (sq_nonneg v)
  have hi := mul_le_mul_of_nonneg_right hC (sq_nonneg v)
  refine ⟨?_,fun k => hb.trans (hp.2.1 k),fun k => hb.trans (hp.2.2 k)⟩
  obtain ⟨ha,_⟩ := hp
  cases kind with
  | persistent => exact ⟨⟨lo.trans ha.1.1,ha.1.2.trans hi⟩,⟨lo.trans ha.2.1,ha.2.2.trans hi⟩⟩
  | extraLeft => exact ⟨lo.trans ha.1,ha.2.trans hi⟩
  | extraRight => exact ⟨lo.trans ha.1,ha.2.trans hi⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem gap_cont (B : X → E × ℝ) (hB : ContinuousAt B x₀) (p : V) :
    ContinuousAt (fun w : X × V => pointGap (B w.1) w.2) (x₀,p) := by
  have hb := hB.comp (continuous_fst.continuousAt (x:=(x₀,p)))
  have hy := continuous_subtype_val.continuousAt.comp (continuous_snd.continuousAt (x:=(x₀,p)))
  exact ((hy.sub hb.fst).norm.pow 2).sub (hb.snd.pow 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in

theorem paired_chart (B F : X → E × ℝ) (z : X → V) (k : Kind)
    (hB : ContinuousAt B x₀) (hF : ContinuousAt F x₀)
    (ql : BothOrOwn k
      (∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ w : X × V in 𝓝 (x₀,z x₀),
        c*(dist w.2 (z w.1))^2 ≤ pointGap (B w.1) w.2 ∧ pointGap (B w.1) w.2 ≤ C*(dist w.2 (z w.1))^2)
      (∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ w : X × V in 𝓝 (x₀,z x₀),
        c*(dist w.2 (z w.1))^2 ≤ pointGap (F w.1) w.2 ∧ pointGap (F w.1) w.2 ≤ C*(dist w.2 (z w.1))^2))
    (left : k = .extraLeft → pointGap (B x₀) (z x₀) < pointGap (F x₀) (z x₀))
    (right : k = .extraRight → pointGap (F x₀) (z x₀) < pointGap (B x₀) (z x₀)) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ β > (0:ℝ), ∀ᶠ w : X × V in 𝓝 (x₀,z x₀),
      InChart k (pointGap (B w.1) w.2) (pointGap (F w.1) w.2) (dist w.2 (z w.1)) c C β := by
  cases k with
  | persistent =>
    obtain ⟨⟨c,hc,C,hC,h⟩,d,hd,D,hD,h'⟩ := ql
    refine ⟨min c d,lt_min hc hd,max C D,hC.trans_le (le_max_left ..),1,one_pos,?_⟩
    filter_upwards [h,h'] with w hw hw'
    exact ⟨⟨⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans hw.1,
      hw.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))⟩,
      ⟨(mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans hw'.1,
      hw'.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))⟩⟩,by simp,by simp⟩
  | extraLeft =>
    obtain ⟨c,hc,C,hC,h⟩ := ql
    have d := sub_pos.mpr (left rfl)
    have hn := ((gap_cont F hF (z x₀)).sub (gap_cont B hB _))
    refine ⟨c,hc,C,hC,_,half_pos d,?_⟩
    filter_upwards [h,continuousAt_const.eventually_lt hn (half_lt_self d)] with w hw hw'
    exact ⟨hw,fun _ => hw'.le,by simp⟩
  | extraRight =>
    obtain ⟨c,hc,C,hC,h⟩ := ql
    have d := sub_pos.mpr (right rfl)
    have hn := ((gap_cont B hB (z x₀)).sub (gap_cont F hF _))
    refine ⟨c,hc,C,hC,_,half_pos d,?_⟩
    filter_upwards [h,continuousAt_const.eventually_lt hn (half_lt_self d)] with w hw hw'
    exact ⟨hw,by simp,fun _ => hw'.le⟩

omit [FiniteDimensional ℝ E] in

theorem uniform_named_charts {ι : Type*} [Fintype ι] (V : Set E) (hV : IsCompact V)
    (B F : X → E × ℝ) (z : ι → X → V) (k : ι → Kind)
    (hB : ContinuousAt B x₀) (hF : ContinuousAt F x₀) (hz : ∀ i, ContinuousAt (z i) x₀)
    (supB : IsSupport V height (powerPlane (B x₀).1 ((B x₀).2^2)))
    (supF : IsSupport V height (powerPlane (F x₀).1 ((F x₀).2^2)))
    (cover : ballContacts V (B x₀) ∪ ballContacts V (F x₀) ⊆ range (fun i => (z i x₀:E)))
    (localCharts : ∀ i, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ β > (0:ℝ),
      ∀ᶠ w : X × V in 𝓝 (x₀,z i x₀),
        InChart (k i) (pointGap (B w.1) w.2) (pointGap (F w.1) w.2) (dist w.2 (z i w.1)) c C β) :
    ∃ a > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 x₀,
      (∀ y : V, min (pointGap (B x) y) (pointGap (F x) y) < a → ∃ i,
        InChart (k i) (pointGap (B x) y) (pointGap (F x) y) (dist y (z i x)) a C a) ∧
      (∀ i (y : V), dist y (z i x) < a →
        InChart (k i) (pointGap (B x) y) (pointGap (F x) y) (dist y (z i x)) a C a) := by
  classical
  choose c hc C hC β hβ hcharts using localCharts
  have neighbourhood (i : ι) : ∃ r > (0:ℝ), ∀ᶠ x in 𝓝 x₀,
      dist (z i x) (z i x₀) < r ∧ ∀ y : V, dist y (z i x₀) < 2*r →
        InChart (k i) (pointGap (B x) y) (pointGap (F x) y) (dist y (z i x)) (c i) (C i) (β i) := by
    have h := hcharts i
    rw [nhds_prod_eq] at h
    obtain ⟨U,hU,W,hW,hUW⟩ := mem_prod_iff.mp h
    obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨s/2,half_pos hs,?_⟩
    filter_upwards [hU,(hz i).tendsto.eventually (ball_mem_nhds _ (half_pos hs))] with x hx hxi
    refine ⟨hxi, fun y hy => hUW (a:=(x,y)) ⟨hx,hball (mem_ball.mpr (by linarith))⟩⟩
  choose r hr hri using neighbourhood
  let U := ⋃ i, ball (z i x₀:E) (r i)
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have covers : ballContacts V (B x₀) ∪ ballContacts V (F x₀) ⊆ U := by
    intro y hy
    obtain ⟨i,rfl⟩ := cover hy
    exact mem_iUnion.mpr ⟨i,mem_ball_self (hr i)⟩
  obtain ⟨e,he,hout⟩ := exterior_gap_near_ball hV (B x₀) hU supB (subset_union_left.trans covers)
  obtain ⟨f,hf,hout'⟩ := exterior_gap_near_ball hV (F x₀) hU supF (subset_union_right.trans covers)
  obtain ⟨s,hs,T,hT,hall⟩ := EmbeddedMinima.finite_bounds
    (fun i => min (min (r i) (c i)) (β i)) C (fun i => lt_min (lt_min (hr i) (hc i)) (hβ i))
  let a := min s (min e f)
  have ha : 0 < a := lt_min hs (lt_min he hf)
  refine ⟨a,ha,T,hT,?_⟩
  filter_upwards [hB.tendsto.eventually hout,hF.tendsto.eventually hout',Filter.eventually_all.mpr hri]
    with x hb hf' hw
  have ha' (i : ι) := (min_le_left s (min e f)).trans (hall i).1
  have good (i : ι) (y : V) (hy : dist y (z i x₀) < 2*r i) :
      InChart (k i) (pointGap (B x) y) (pointGap (F x) y) (dist y (z i x)) a T a :=
    mono ((ha' i).trans ((min_le_left ..).trans (min_le_right ..))) (hall i).2
      ((ha' i).trans (min_le_right ..)) ((hw i).2 y hy)
  constructor
  · intro y hy
    have hin : (y:E) ∈ U := by
      by_contra h
      have m₁ := hb (y:E) ⟨y.property,h⟩
      have m₂ := hf' (y:E) ⟨y.property,h⟩
      exact (not_le.mpr hy) (le_min
        ((min_le_right s (min e f)).trans ((min_le_left ..).trans m₁.le))
        ((min_le_right s (min e f)).trans ((min_le_right ..).trans m₂.le)))
    obtain ⟨i,hi⟩ := mem_iUnion.mp hin
    have hyi : dist y (z i x₀) < r i := mem_ball.mp hi
    exact ⟨i,good i y (by linarith [hr i])⟩
  · intro i y hy
    have har : a ≤ r i := (ha' i).trans ((min_le_left ..).trans (min_le_left ..))
    exact good i y ((dist_triangle y (z i x) (z i x₀)).trans_lt (by linarith [(hw i).1]))

end Crossings.InterfaceCharts
