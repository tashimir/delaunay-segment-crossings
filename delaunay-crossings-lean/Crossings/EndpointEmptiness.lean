-- Persistence of empty endpoint spheres under continuation of ordinary contacts.
import Crossings.EndpointPower
import Crossings.FiniteContacts

noncomputable section

namespace Crossings.EndpointEmptiness

open Set Filter Crossings.OrdinaryPower Crossings.ContactContinuation
open Crossings.SphereSupport Crossings.SupportSlopes Crossings.FiniteContacts
open scoped Topology

variable {X D F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Set F} {B : X → F × ℝ} {x₀ : X}

structure OrdinaryBranch (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (V : Set F) (B : X → F × ℝ) (x₀ : X) where
  chart : OpenPartialHomeomorph D V
  coord : X → D
  source_mem : coord x₀ ∈ chart.source
  coord_cont : ContinuousAt coord x₀
  smooth : ContDiffAt ℝ 2 (fun u => (chart u : F)) (coord x₀)
  initial_zero : chartPower id (B x₀,(chart (coord x₀) : F)) = 0
  hessian : ∀ u : D, ‖u‖ = 1 →
    0 < curvature (chartPower (fun v => (chart v : F))) (B x₀,coord x₀) (0,u)
  critical : ∀ᶠ x in 𝓝 x₀,
    fderiv ℝ (fun u => chartPower id (B x,(chart u : F))) (coord x) = 0

def OrdinaryBranch.site (b : OrdinaryBranch D V B x₀) (x : X) : V := b.chart (b.coord x)

omit [FiniteDimensional ℝ F] in
private theorem power_nonneg {b : F × ℝ} (hs : IsSupport V height (powerPlane b.1 (b.2^2)))
    (p : V) : 0 ≤ chartPower id (b,(p:F)) := by
  change 0 ≤ ‖(p:F)-b.1‖^2-b.2^2
  rw [← gap_eq_power]
  exact sub_nonneg.mpr (hs _ p.property)

theorem OrdinaryBranch.quadratic (b : OrdinaryBranch D V B x₀) (hB : ContinuousAt B x₀)
    (hs : IsSupport V height (powerPlane (B x₀).1 ((B x₀).2^2))) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ w : X × V in 𝓝 (x₀,b.site x₀),
      w.2 ∈ b.chart.target ∧
      (chartPower id (B w.1,(b.site w.1:F)) + c*‖b.chart.symm w.2-b.coord w.1‖^2 ≤
        chartPower id (B w.1,(w.2:F))) ∧
      (chartPower id (B w.1,(w.2:F)) ≤
        chartPower id (B w.1,(b.site w.1:F)) + C*‖b.chart.symm w.2-b.coord w.1‖^2) := by
  let f := chartPower (fun u => (b.chart u : F))
  have hf : ContDiffAt ℝ 2 f (B x₀,b.coord x₀) := chartPower_contDiffAt _ _ b.smooth
  have hm : IsLocalMin (fun u => f (B x₀,u)) (b.coord x₀) := by
    apply Filter.Eventually.of_forall
    intro u
    change chartPower id (B x₀,(b.chart (b.coord x₀):F)) ≤ _
    rw [b.initial_zero]
    exact power_nonneg hs (b.chart u)
  obtain ⟨z,hz,hzs,hunique,R,hR,c,hc,C,hC,hquad⟩ :=
    continue_ordinary_minimum f (B x₀) (b.coord x₀) hf hm b.hessian
  have hpair := hB.prodMk b.coord_cont
  have heq : ∀ᶠ x in 𝓝 x₀, z (B x) = b.coord x := by
    filter_upwards [hpair.tendsto.eventually hunique,
      hpair.tendsto.eventually (hf.eventually (by norm_num)),b.critical] with x hu hd hcrit
    apply hu.mp
    rw [fibreDifferential_eq_fderiv (hd.differentiableAt (by norm_num))]
    exact hcrit
  have hq : ∀ᶠ x in 𝓝 x₀, ∀ u, ‖u-b.coord x‖ < R →
      f (B x,b.coord x) + c*‖u-b.coord x‖^2 ≤ f (B x,u) ∧
      f (B x,u) ≤ f (B x,b.coord x) + C*‖u-b.coord x‖^2 := by
    filter_upwards [hB.tendsto.eventually hquad,heq] with x hx he
    simpa only [he] using hx.2
  have htarget : b.site x₀ ∈ b.chart.target := b.chart.map_source b.source_mem
  have hinv : b.chart.symm (b.site x₀) = b.coord x₀ := b.chart.left_inv b.source_mem
  have hfst : ContinuousAt (Prod.fst : X × V → X) (x₀,b.site x₀) := continuous_fst.continuousAt
  have hsnd : ContinuousAt (Prod.snd : X × V → V) (x₀,b.site x₀) := continuous_snd.continuousAt
  have hdist : ContinuousAt (fun w : X × V => ‖b.chart.symm w.2-b.coord w.1‖) (x₀,b.site x₀) :=
    (((b.chart.symm.continuousAt htarget).comp (f := Prod.snd) hsnd).sub (b.coord_cont.comp (f := Prod.fst) hfst)).norm
  have hsmall : ∀ᶠ w : X × V in 𝓝 (x₀,b.site x₀), ‖b.chart.symm w.2-b.coord w.1‖ < R :=
    hdist.eventually_lt continuousAt_const (by simpa only [hinv,sub_self,norm_zero] using hR)
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hfst.tendsto.eventually hq,hsmall,
    hsnd.tendsto.eventually (b.chart.open_target.mem_nhds htarget)] with w hw hwr hwt
  have H := hw (b.chart.symm w.2) hwr
  change _ ≤ chartPower id (B w.1,(b.chart (b.chart.symm w.2):F)) ∧
    chartPower id (B w.1,(b.chart (b.chart.symm w.2):F)) ≤ _ at H
  rw [b.chart.right_inv hwt] at H
  exact ⟨hwt,H⟩

theorem support_criterion_near_ordinary_branches {ι : Type*}
    (hV : IsCompact V) (hB : ContinuousAt B x₀)
    (hs : IsSupport V height (powerPlane (B x₀).1 ((B x₀).2^2)))
    (b : ι → OrdinaryBranch D V B x₀)
    (cover : ∀ y : V, chartPower id (B x₀,(y:F)) = 0 → ∃ i, (b i).site x₀ = y) :
    ∀ᶠ x in 𝓝 x₀,
      (IsSupport V height (powerPlane (B x).1 ((B x).2^2)) ↔
        ∀ i, 0 ≤ chartPower id (B x,((b i).site x:F))) ∧
      ((∀ i, 0 ≤ chartPower id (B x,((b i).site x:F))) →
        ∀ y : V, chartPower id (B x,(y:F)) = 0 → ∃ i, (b i).site x = y) := by
  let good (x : X) (y : V) := (∀ i, 0 ≤ chartPower id (B x,((b i).site x:F))) →
    0 ≤ chartPower id (B x,(y:F)) ∧ (chartPower id (B x,(y:F)) = 0 → ∃ i, (b i).site x = y)
  have localGood (y : V) : ∀ᶠ w : X × V in 𝓝 (x₀,y), good w.1 w.2 := by
    by_cases hy : chartPower id (B x₀,(y:F)) = 0
    · obtain ⟨i,rfl⟩ := cover y hy
      obtain ⟨c,hc,C,hC,hq⟩ := (b i).quadratic hB hs
      filter_upwards [hq] with w hw
      intro hall
      have hn := hall i
      have ht := hw.2.1
      constructor
      · linarith [mul_nonneg hc.le (sq_nonneg ‖(b i).chart.symm w.2-(b i).coord w.1‖)]
      · intro hz
        have he : (b i).chart.symm w.2 = (b i).coord w.1 := by
          by_contra h
          have hpos := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)))
          linarith
        exact ⟨i,by rw [OrdinaryBranch.site,← he,(b i).chart.right_inv hw.1]⟩
    · have ht := lt_of_le_of_ne (power_nonneg hs y) (Ne.symm hy)
      have hfst : ContinuousAt (Prod.fst : X × V → X) (x₀,y) := continuous_fst.continuousAt
      have hsnd : ContinuousAt (fun w : X × V => (w.2:F)) (x₀,y) :=
        continuous_subtype_val.continuousAt.comp continuous_snd.continuousAt
      have hpow : ContinuousAt (fun w : X × V => chartPower id (B w.1,(w.2:F))) (x₀,y) := by
        exact (((hsnd.sub ((hB.comp hfst).fst)).norm.pow 2).sub (((hB.comp hfst).snd).pow 2))
      filter_upwards [continuousAt_const.eventually_lt hpow ht] with w hw
      exact fun _ => ⟨hw.le,fun h => (ne_of_gt hw h).elim⟩
  let : CompactSpace V := isCompact_iff_compactSpace.mp hV
  have hglobal := isCompact_univ.eventually_forall_of_forall_eventually
    (P := good) (fun y _ => localGood y)
  filter_upwards [hglobal] with x hx
  constructor
  · refine ⟨fun h i => power_nonneg h ((b i).site x),?_⟩
    intro h y hy
    apply sub_nonneg.mp
    change 0 ≤ gap height (powerPlane (B x).1 ((B x).2^2)) y
    rw [gap_eq_power]
    exact (hx ⟨y,hy⟩ (mem_univ _) h).1
  · exact fun h y hy => (hx y (mem_univ _) h).2 hy

theorem support_near_ordinary_branches {ι : Type*}
    (hV : IsCompact V) (hB : ContinuousAt B x₀)
    (hs : IsSupport V height (powerPlane (B x₀).1 ((B x₀).2^2)))
    (b : ι → OrdinaryBranch D V B x₀)
    (cover : ∀ y : V, chartPower id (B x₀,(y:F)) = 0 → ∃ i, (b i).site x₀ = y)
    (zeros : ∀ᶠ x in 𝓝 x₀, ∀ i, chartPower id (B x,((b i).site x:F)) = 0)
    (radius : ∀ᶠ x in 𝓝 x₀, 0 ≤ (B x).2) :
    ∀ᶠ x in 𝓝 x₀, IsSupport V height (powerPlane (B x).1 ((B x).2^2)) ∧
      Disjoint V (Metric.ball (B x).1 (B x).2) ∧
      ballContacts V (B x) = range (fun i => ((b i).site x:F)) := by
  filter_upwards [support_criterion_near_ordinary_branches hV hB hs b cover,zeros,radius] with x h hz hr
  have hn i := le_of_eq (hz i).symm
  have hempty := h.1.mpr hn
  refine ⟨hempty,(support_iff_empty_ball _ _ hr).mp hempty,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨hy,hzero⟩ := mem_ballContacts.mp hy
    obtain ⟨i,hi⟩ := h.2 hn ⟨y,hy⟩ hzero
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact mem_ballContacts.mpr ⟨((b i).site x).property,hz i⟩

open Crossings.EndpointPower
open scoped InnerProductSpace

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ F] in

theorem critical_of_tangent_orthogonal {φ : D → F} {u : D} {b : F × ℝ}
    (hφ : DifferentiableAt ℝ φ u) (hn : ∀ v, ⟪φ u-b.1,fderiv ℝ φ u v⟫_ℝ = 0) :
    fderiv ℝ (fun y => chartPower id (b,φ y)) u = 0 := by
  have H := ((hφ.hasFDerivAt.sub_const b.1).norm_sq.sub_const (b.2^2)).fderiv
  change fderiv ℝ (fun y => ‖φ y-b.1‖^2-b.2^2) u = 0
  rw [H]
  ext v
  simp [two_smul]
  simpa only [inner_sub_left] using hn v

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

theorem ordinary_endpoint_spheres {ι : Type*} (hV : IsCompact V)
    (c₀ p₁ ν : T → F) (w₀ : T × ℝ)
    (hc : ContDiffAt ℝ 1 c₀ w₀.1) (hp : ContDiffAt ℝ 1 p₁ w₀.1)
    (hn : ContDiffAt ℝ 1 ν w₀.1)
    (base : ι → OrdinaryBranch D V (ballData c₀ p₁ ν) w₀)
    (baseZero : ∀ᶠ w in 𝓝 w₀, ∀ i,
      chartPower id (ballData c₀ p₁ ν w,((base i).site w:F)) = 0)
    (e : OpenPartialHomeomorph D V) (u₀ : D) (hu : u₀ ∈ e.source)
    (hs : IsSupport V height (powerPlane (ballData c₀ p₁ ν w₀).1 ((ballData c₀ p₁ ν w₀).2^2)))
    (hsmooth : ContDiffAt ℝ 2 (fun y => (e y:F)) u₀)
    (hzero : chartPower id (ballData c₀ p₁ ν w₀,(e u₀:F)) = 0)
    (hord : ∀ v : D, ‖v‖ = 1 →
      0 < curvature (chartPower (fun y => (e y:F))) (ballData c₀ p₁ ν w₀,u₀) (0,v))
    (htrans : ⟪ν w₀.1,(e u₀:F)-p₁ w₀.1⟫_ℝ ≠ 0)
    (cover : ∀ y : V, chartPower id (ballData c₀ p₁ ν w₀,(y:F)) = 0 →
      y = e u₀ ∨ ∃ i, (base i).site w₀ = y) :
    ∃ (z : T × ℝ → D) (a : T → ℝ),
      z w₀ = u₀ ∧ ContDiffAt ℝ 1 z w₀ ∧ a w₀.1 = w₀.2 ∧ ContDiffAt ℝ 1 a w₀.1 ∧
      (∀ᶠ w in 𝓝 w₀,
        (Disjoint V (Metric.ball (ballData c₀ p₁ ν w).1 (ballData c₀ p₁ ν w).2) ↔
          0 ≤ branchValue c₀ p₁ ν (fun y => (e y:F)) z w) ∧
        HasDerivAt (fun t => branchValue c₀ p₁ ν (fun y => (e y:F)) z (w.1,t))
          (-normalHeight p₁ ν (fun y => (e y:F)) z w) w.2) ∧
      ∀ᶠ x in 𝓝 w₀.1, let w := (x,a x)
        IsSupport V height (powerPlane (ballData c₀ p₁ ν w).1 ((ballData c₀ p₁ ν w).2^2)) ∧
        Disjoint V (Metric.ball (ballData c₀ p₁ ν w).1 (ballData c₀ p₁ ν w).2) ∧
        ballContacts V (ballData c₀ p₁ ν w) =
          insert (e (z w):F) (range fun i => ((base i).site w:F)) := by
  let B := ballData c₀ p₁ ν
  let φ := fun y => (e y:F)
  have hmin : IsLocalMin (fun u => power (c₀ w₀.1) (p₁ w₀.1) (ν w₀.1) w₀.2 (φ u)) u₀ := by
    apply Filter.Eventually.of_forall
    intro y
    change chartPower id (B w₀,(e u₀:F)) ≤ chartPower id (B w₀,(e y:F))
    rw [hzero]
    exact power_nonneg hs (e y)
  obtain ⟨z,a,hz,hzC,ha,haC,hzgraph,_,hminima⟩ :=
    ordinary_transverse_endpoint c₀ p₁ ν φ w₀ u₀ hc hp hn hsmooth hzero hmin hord htrans
  let extra : OrdinaryBranch D V B w₀ := {
    chart := e, coord := z, source_mem := hz ▸ hu, coord_cont := hzC.continuousAt
    smooth := hz ▸ hsmooth, initial_zero := hz ▸ hzero, hessian := hz ▸ hord
    critical := hminima.mono fun _ h => h.1.fderiv_eq_zero }
  let family : Option ι → OrdinaryBranch D V B w₀ := fun i => i.elim extra base
  have hextra : extra.site w₀ = e u₀ := congrArg e hz
  have covers (y : V) (hy : chartPower id (B w₀,(y:F)) = 0) : ∃ i, (family i).site w₀ = y := by
    obtain h | ⟨i,hi⟩ := cover y hy
    · exact ⟨none,hextra.trans h.symm⟩
    · exact ⟨some i,hi⟩
  have hB : ContinuousAt B w₀ := by
    let c (w : T × ℝ) := c₀ w.1 + (w.2/2) • ν w.1
    have cc : ContDiffAt ℝ 1 c w₀ := by unfold c; fun_prop
    exact cc.continuousAt.prodMk (((hp.comp w₀ contDiffAt_fst).continuousAt.sub cc.continuousAt).norm)
  have H := support_criterion_near_ordinary_branches hV hB hs family covers
  have hgraph : Tendsto (fun x => (x,a x)) (𝓝 w₀.1) (𝓝 w₀) := by
    simpa only [id_eq,ha,Prod.mk.eta] using
      (continuousAt_id.prodMk haC.continuousAt).tendsto
  refine ⟨z,a,hz,hzC,ha,haC,?_,?_⟩
  · filter_upwards [H,baseZero,hminima] with w hw hb hm
    refine ⟨?_,hm.2.1⟩
    have hr : 0 ≤ (B w).2 := norm_nonneg _
    refine ((support_iff_empty_ball V (B w).1 hr).symm.trans hw.1).trans ?_
    constructor
    · exact fun hall => hall none
    · intro he i
      cases i with
      | none => exact he
      | some i => exact le_of_eq (hb i).symm
  · filter_upwards [hgraph.eventually H,hgraph.eventually baseZero,hzgraph] with x hw hb he
    let w := (x,a x)
    have Z (i) : chartPower id (B w,((family i).site w:F)) = 0 := by
      cases i with
      | none => exact he
      | some i => exact hb i
    have nn i := le_of_eq (Z i).symm
    have supp := hw.1.mpr nn
    refine ⟨supp,(support_iff_empty_ball V _ (norm_nonneg _)).mp supp,?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hz'⟩ := mem_ballContacts.mp hy
      obtain ⟨i,hi⟩ := hw.2 nn ⟨y,hy⟩ hz'
      cases i with
      | none => exact Or.inl (congrArg Subtype.val hi).symm
      | some i => exact Or.inr ⟨i,congrArg Subtype.val hi⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact mem_ballContacts.mpr ⟨(extra.site w).property,Z none⟩
      · exact mem_ballContacts.mpr ⟨((base i).site w).property,Z (some i)⟩

end Crossings.EndpointEmptiness
