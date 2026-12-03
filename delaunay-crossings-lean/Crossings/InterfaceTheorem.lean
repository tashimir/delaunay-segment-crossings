-- The uniform counting estimate at an ordinary two-sided secant interface.
import Crossings.InterfaceCount
import Crossings.InterfaceNamedPencil
import Crossings.InterfaceSecantFrames
import Crossings.InterfaceNormalFrame

noncomputable section

namespace Crossings.InterfaceTheorem

open Set Metric Filter MeasureTheory Crossings.Secant Crossings.BasePencil Crossings.BaseEndpoints
open Crossings.InterfaceSecants Crossings.InterfaceCharts Crossings.InterfaceLocalization
open Crossings.InterfaceNamedPencil Crossings.InterfaceCount Crossings.InterfaceSecantFrames
open Crossings.OrdinaryLocus Crossings.SamplingLaw Crossings.FiniteContacts Crossings.RegularManifold
open Crossings.SegmentCount Crossings.WindowWalk Crossings.Occupancy Crossings.SupportSlopes Crossings.SphereSupport
open scoped Topology InnerProductSpace

variable {δ r d : ℕ} {V : Set (Site d)}

abbrev Slot (δ r : ℕ) := Fin (r+1) × (Fin δ × Bool)

def numeric (B : InterfaceNormalFrame.Bounds) (R M a C : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (ha : 0 < a) (hC : 0 < C) (hle : B.mulLower ≤ B.mulUpper) : Constants :=
  ⟨R,B.normBound,B.mulLower,B.mulUpper,M,a,C,B.gradBound,
    hR,B.norm_nonneg,B.mul_pos,hle,hM,ha,hC,B.grad_nonneg⟩

private theorem assemble {e : Charts δ r V} {x₀ : Tuple δ r} {c ν : Tuple δ r → Site d}
    {a b : ℝ} {pL pR : Site d} (L : Continued e x₀ c ν a pL) (R : Continued e x₀ c ν b pR)
    (z : Parameters δ r) (B : InterfaceNormalFrame.Bounds)
    (h : InterfaceNormalFrame.NormalAt e z (c z.1) (ν z.1) (L.site z.1) (R.site z.1)
      (L.param z.1) (R.param z.1) B)
    {R₀ M η C : ℝ} (hR : 0 < R₀) (hM : 0 ≤ M) (ha : 0 < η) (hC : 0 < C)
    (extent : ∀ p ∈ V, ‖p-query e z‖ ≤ M)
    (own : ∀ i k, signedDir e z.1 i k ∈ tangent V (sites e z.1 i))
    (unit : ∀ i k, ‖signedDir e z.1 i k‖ = 1)
    (hp : ∀ i, InterfaceNormalFrame.axis (ν z.1) B.scale (relative e z i) = 0)
    (ht : ∀ i k, InterfaceNormalFrame.axis (ν z.1) B.scale (signedDir e z.1 i k) = 0)
    (enc : ∀ t ∈ Ioc (0:ℝ) 1, closedBall 0 (R₀*t) ⊆ convexHull ℝ (range
      (InterfaceFrame.ideal (InterfaceNormalFrame.axis (ν z.1) B.scale) (relative e z) (signedDir e z.1) hp ht t)))
    (localCharts :
      (∀ w : V, min (gap height (plane (extreme R z.1)) w) (gap height (plane (extreme L z.1)) w) < η →
        ∃ i : Node r, InChart (kind i) (gap height (plane (extreme R z.1)) w)
          (gap height (plane (extreme L z.1)) w) (dist w (centre L R i z.1)) η C η) ∧
      ∀ i (w : V), dist w (centre L R i z.1) < η → InChart (kind i)
        (gap height (plane (extreme R z.1)) w) (gap height (plane (extreme L z.1)) w)
        (dist w (centre L R i z.1)) η C η)
    {μ μ₀ : ℝ} {y : Site d} (hμ : μ ∈ Icc 0 μ₀) (hy : y = (1-μ) • query e z + μ • R.site z.1 ∨
      y = (1-μ) • query e z + μ • L.site z.1) (hδ : 0 < δ) :
    Nonempty (Configuration V (tangent V) y (numeric B R₀ M η C hR hM ha hC (h.lower.trans h.upper))
      μ₀ (Fintype.card (Slot δ r)) (Fintype.card (Node r))) := by
  classical
  let ek := Fintype.equivFin (Node r)
  let ej := Fintype.equivFin (Slot δ r)
  let f := InterfaceFrame.ideal (InterfaceNormalFrame.axis (ν z.1) B.scale) (relative e z) (signedDir e z.1) hp ht
  let pos := ek (Sum.inr true)
  let neg := ek (Sum.inr false)
  let base (i : Fin (Fintype.card (Slot δ r))) := ek (Sum.inl (ej.symm i).1)
  let centres (i) := centre L R (ek.symm i) z.1
  have ip : centres pos = centre L R (.inr true) z.1 := by simp [centres,pos]
  have im : centres neg = centre L R (.inr false) z.1 := by simp [centres,neg]
  have ib (i) : centres (base i) = centre L R (.inl (ej.symm i).1) z.1 := by simp [centres,base]
  refine ⟨{
    q := query e z, z := InterfaceNormalFrame.axis (ν z.1) B.scale, u := plane (extreme R z.1), v := plane (extreme L z.1),
    supportU := h.supportUpper, supportV := h.supportLower, lip := h.lip,
    m := (R.param z.1-L.param z.1)*B.scale, mul_lower := h.lower, mul_upper := h.upper,
    diff := h.diff, grad := h.grad, bounded := extent, pos := pos, neg := neg,
    centre := centres, kind := fun i => kind (ek.symm i),
    pos_kind := by simp [pos,kind], neg_kind := by simp [neg,kind],
    pos_height := ip ▸ h.pos_height, neg_height := im ▸ h.neg_height,
    μ := μ, weight := hμ, query := by simpa only [ip,im,centre] using hy,
    base := base, base_kind := by intro i; simp [base,kind],
    oneBase := ⟨ej (0,⟨0,hδ⟩,false)⟩,
    direction := fun i => signedDir e z.1 (ej.symm i).1 (ej.symm i).2,
    tangent := fun i => by rw [ib]; exact own _ _,
    unit := fun i => unit _ _,
    ideal := fun t i => f t (ej.symm i),
    ideal_eq := by
      intro t i
      rw [ib]
      change query e z + ((sites e z.1 (ej.symm i).1 - query e z) + _) = sites e z.1 (ej.symm i).1 + _
      abel,
    frame := by
      intro t ht'
      have eqn : range (fun i => f t (ej.symm i)) = range (f t) :=
        ej.symm.surjective.range_comp (f t)
      rw [eqn]; exact enc t ht',
    low := by
      intro w hw
      obtain ⟨i,hi⟩ := localCharts.1 w hw
      exact ⟨ek i,by simpa only [centres,Equiv.symm_apply_apply,numeric] using hi⟩,
    near := fun i w hw => localCharts.2 (ek.symm i) w hw }⟩

def WindowEstimate (V U : Set (Site d)) (δ : ℕ) (m M : ℝ) : Prop :=
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ (rule : RegularTheorem.Selection V d)
      (ν : Measure (Site d)) [IsProbabilityMeasure ν], OnSupport V δ ν m M →
      ∀ n : ℕ, 0 < n → ∀ y ∈ U,
      let count := fun ω => ((hits (rule.cells n ω) simplex (ball y (b/(n:ℝ)^(1/(δ:ℝ))))).card : ℝ)
      Integrable count (sampleLaw ν n) ∧ (∫ ω, count ω ∂sampleLaw ν n) ≤ C

def LocalWindow (V : Set (Site d)) (q₀ : Site d) (δ : ℕ) (m M : ℝ) : Prop :=
  ∃ U : Set (Site d), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
    WindowEstimate V U δ m M

def CommonLocalWindow (V : Set (Site d)) (q₀ : Site d) (δ : ℕ) : Prop :=
  ∃ U : Set (Site d), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
    ∀ m M : ℝ, 0 < m → 0 < M → WindowEstimate V U δ m M

theorem CommonLocalWindow.specialize {q : Site d} (h : CommonLocalWindow V q δ)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) : LocalWindow V q δ m M := by
  obtain ⟨U,ho,hq,hi,H⟩ := h
  exact ⟨U,ho,hq,hi,H m M hm hM⟩

private theorem recast {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {V : Set E} {d d' : ℕ} (h : d = d') (rule : RegularTheorem.Selection V d) :
    ∃ rule' : RegularTheorem.Selection V d', rule'.cells = rule.cells := by
  subst d'; exact ⟨rule,rfl⟩

theorem configurations_at_endpoints {ι : Type*} (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (e : Charts δ r V) (z₀ : Parameters δ r) (C N : Site d)
    (hδ : 0 < δ) (hd : d = (r+1)*(δ+1))
    (rank : Module.finrank ℝ (chordTangents (fun i u => (e i u : Site d)) z₀) = d-1)
    (hnorm : N ∈ (chordTangents (fun i u => (e i u : Site d)) z₀)ᗮ)
    (hs : ∀ i, ContDiffAt ℝ 2 (fun u => (e i u:Site d)) (z₀.1 i))
    (hi : ∀ i, Function.Injective (fderiv ℝ (fun u => (e i u:Site d)) (z₀.1 i)))
    (hsrc : ∀ i, z₀.1 i ∈ (e i).source)
    (first : ∀ i, 0 < z₀.2 i) (last : 0 < 1-∑ i, z₀.2 i)
    (a b : ℝ) (hab : a < b)
    (EL : Endpoint e z₀.1 (BaseEndpoints.sphere C (anchor e z₀.1) N a))
    (ER : Endpoint e z₀.1 (BaseEndpoints.sphere C (anchor e z₀.1) N b))
    (neg : ⟪N,(EL.extra EL.u:Site d)-anchor e z₀.1⟫_ℝ < 0)
    (pos : 0 < ⟪N,(ER.extra ER.u:Site d)-anchor e z₀.1⟫_ℝ)
    (ordL : ∀ p : V, (p:Site d) ∈ ballContacts V (BaseEndpoints.sphere C (anchor e z₀.1) N a) →
      Ordinary atlas.chart (BaseEndpoints.sphere C (anchor e z₀.1) N a) p)
    (ordR : ∀ p : V, (p:Site d) ∈ ballContacts V (BaseEndpoints.sphere C (anchor e z₀.1) N b) →
      Ordinary atlas.chart (BaseEndpoints.sphere C (anchor e z₀.1) N b) p)
    : ∃ J > 0, ∃ c : Constants, ∀ μ₀ > (0:ℝ), ∃ U : Set (Site d),
      IsOpen U ∧ query e z₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
      ∀ y ∈ U, ∃ j k, j+k ≤ J ∧ Nonempty (Configuration V (tangent V) y c μ₀ j k) := by
  classical
  have : Nonempty V := ⟨e (Fin.last r) (z₀.1 (Fin.last r))⟩
  obtain ⟨c,ν,hc₀,hn₀,hcs,hns,L,R,_,openSides⟩ :=
    ordinary_secant_open_sides e z₀ C N hV hd rank hnorm hs hsrc first last hab EL ER neg pos
  have hinitL : extreme L z₀.1 = BaseEndpoints.sphere C (anchor e z₀.1) N a := by
    simp [extreme,hc₀,hn₀,L.param_at]
  have hinitR : extreme R z₀.1 = BaseEndpoints.sphere C (anchor e z₀.1) N b := by
    simp [extreme,hc₀,hn₀,R.param_at]
  have hsepL : (EL.extra EL.u:Site d) ∉ ballContacts V (extreme R z₀.1) := by
    rw [hinitR]
    intro h
    have h₀ : EndpointPower.power C (anchor e z₀.1) N a (EL.extra EL.u) = 0 := EL.power_zero
    have h₁ : EndpointPower.power C (anchor e z₀.1) N b (EL.extra EL.u) = 0 := (mem_ballContacts.mp h).2
    rw [EndpointPower.power_increment _ _ _ _ a b,h₀] at h₁
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hab) neg]
  have hsepR : (ER.extra ER.u:Site d) ∉ ballContacts V (extreme L z₀.1) := by
    rw [hinitL]
    intro h
    have h₀ : EndpointPower.power C (anchor e z₀.1) N b (ER.extra ER.u) = 0 := ER.power_zero
    have h₁ : EndpointPower.power C (anchor e z₀.1) N a (ER.extra ER.u) = 0 := (mem_ballContacts.mp h).2
    rw [EndpointPower.power_increment _ _ _ _ b a,h₀] at h₁
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hab) pos]
  obtain ⟨η,hη,C',hC',charts⟩ := named_pencil_charts atlas hV e z₀.1 c ν L R
    hcs.continuousAt hns.continuousAt (fun i => (hs i).continuousAt)
    (by rwa [hinitL]) (by rwa [hinitR]) hsepL hsepR
  have anchorC : ContinuousAt (anchor e) z₀.1 :=
    (hs (Fin.last r)).continuousAt.comp (f:=fun x : Tuple δ r => x (Fin.last r)) (continuous_apply _).continuousAt
  obtain ⟨B,ρ,hρ,hnormal⟩ := InterfaceNormalFrame.uniform_normal_frame e z₀ c ν hns.continuousAt
    anchorC L R hab (by rwa [hn₀]) (by rwa [hn₀])
  have hnz : ν z₀.1 ≠ 0 := by rw [hn₀]; rintro rfl; simp at pos
  obtain ⟨W,hW,R₀,hR₀,frames⟩ := uniform_secant_frame e z₀ c ν B.scale B.scale_pos hδ hd
    rank hs hns hnz first last hab L R
  have contq : ContinuousAt (query e) z₀ := (contDiffAt_secantMap
    (φ:=fun i y => (e i y:Site d)) (z:=z₀) (fun i => (hs i).of_le (by norm_num))).continuousAt
  obtain ⟨M₀,hvb⟩ := hV.isBounded.subset_ball (0:Site d)
  let extent := max 0 M₀+(‖query e z₀‖+1)
  have hext : 0 ≤ extent := add_nonneg (le_max_left ..) (by positivity)
  have hbound := contq.norm.eventually_lt continuousAt_const (lt_add_one ‖query e z₀‖)
  have htang (i : Fin (r+1)) : ∀ᶠ z : Parameters δ r in 𝓝 z₀,
      ∀ j, signedDir e z.1 i j ∈ tangent V (sites e z.1 i) := by
    have ev : ContinuousAt (fun z : Parameters δ r => z.1 i) z₀ :=
      ((continuous_apply i).comp continuous_fst).continuousAt
    have hdif := (hs i).eventually (by norm_num)
    have hcder := ((hs i).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).continuousAt_fderiv (by norm_num)
    have hinj := ContinuousLinearMap.isOpen_injective.mem_nhds (hi i)
    filter_upwards [ev.tendsto.eventually hdif,ev.tendsto.eventually ((e i).open_source.mem_nhds (hsrc i)),
      ev.tendsto.eventually (hcder.tendsto.eventually hinj)] with z hz hsrc' hi'
    intro j
    have htarget := (e i).map_source hsrc'
    have hid := (e i).left_inv hsrc'
    have htan := TangentIncidence.tangentConeAt_eq_range_of_injective (e i) ((e i) (z.1 i)) htarget
      (by rw [hid]; exact hz.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)) (by rwa [hid])
    change signedDir e z.1 i j ∈ Submodule.span ℝ (tangentConeAt ℝ V (sites e z.1 i))
    rw [show sites e z.1 i = (e i (z.1 i):Site d) by rfl,htan,Submodule.span_eq,hid]
    exact signed_in_tangent e z.1 i j
  let H (z : Parameters δ r) := z ∈ W ∧ z ∈ closedBall z₀ ρ ∧
    ‖query e z‖ < ‖query e z₀‖+1 ∧ (∀ i j, signedDir e z.1 i j ∈ tangent V (sites e z.1 i)) ∧
    ((∀ w : V, min (gap height (plane (extreme R z.1)) w) (gap height (plane (extreme L z.1)) w) < η →
        ∃ i : Node r, InChart (kind i) (gap height (plane (extreme R z.1)) w)
          (gap height (plane (extreme L z.1)) w) (dist w (centre L R i z.1)) η C' η) ∧
      ∀ i (w : V), dist w (centre L R i z.1) < η → InChart (kind i)
        (gap height (plane (extreme R z.1)) w) (gap height (plane (extreme L z.1)) w)
        (dist w (centre L R i z.1)) η C' η)
  have hH : {z | H z} ∈ 𝓝 z₀ := by
    filter_upwards [hW,closedBall_mem_nhds z₀ hρ,hbound,eventually_all.mpr htang,
      continuous_fst.continuousAt.tendsto.eventually charts] with z hw hn hq htan hch
    exact ⟨hw,hn,hq,htan,hch⟩
  have n₀ := hnormal z₀ (mem_closedBall_self hρ.le)
  let constants := numeric B R₀ extent η C' hR₀ hext hη hC' (n₀.lower.trans n₀.upper)
  let J := Fintype.card (Slot δ r)+Fintype.card (Node r)
  have hj : 0 < J := Nat.add_pos_right _ (Fintype.card_pos)
  refine ⟨J,hj,constants,?_⟩
  intro μ₀ hμ₀
  obtain ⟨U,hU,hq,hin,rep⟩ := openSides {z | H z} hH μ₀ hμ₀
  refine ⟨U,hU,hq,hin,?_⟩
  intro y hy
  have make (z : Parameters δ r) (hz : H z) (μ : ℝ) (w : μ ∈ Icc 0 μ₀)
      (hh : y = (1-μ) • query e z + μ • R.site z.1 ∨ y = (1-μ) • query e z + μ • L.site z.1) :
      Nonempty (Configuration V (tangent V) y constants μ₀ (Fintype.card (Slot δ r)) (Fintype.card (Node r))) := by
    obtain ⟨hw,hn,hq,ht,hch⟩ := hz
    obtain ⟨norms,hbase,htan,frame⟩ := frames z hw
    have ex (p : Site d) (hp : p ∈ V) : ‖p-query e z‖ ≤ extent := by
      have hP := (mem_ball.mp (hvb hp)).le
      rw [dist_zero_right] at hP
      exact (norm_sub_le _ _).trans (add_le_add (hP.trans (le_max_right ..)) hq.le)
    exact assemble L R z B (hnormal z hn) hR₀ hext hη hC' ex ht norms hbase htan frame hch w hh hδ
  refine ⟨Fintype.card (Slot δ r),Fintype.card (Node r),le_rfl,?_⟩
  rcases rep y hy with hr | hl
  · obtain ⟨z,hz,μ,hμ,hμ',_,_,_,he,_⟩ := hr
    exact make z hz μ ⟨hμ,hμ'.le⟩ (Or.inl he)
  · obtain ⟨z,hz,μ,hμ,hμ',_,_,_,he,_⟩ := hl
    exact make z hz μ ⟨hμ,hμ'.le⟩ (Or.inr he)

theorem count_at_endpoints_uniform {ι : Type*} (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (e : Charts δ r V) (z₀ : Parameters δ r) (C N : Site d)
    (hδ : 0 < δ) (hd : d = (r+1)*(δ+1))
    (rank : Module.finrank ℝ (chordTangents (fun i u => (e i u : Site d)) z₀) = d-1)
    (hnorm : N ∈ (chordTangents (fun i u => (e i u : Site d)) z₀)ᗮ)
    (hs : ∀ i, ContDiffAt ℝ 2 (fun u => (e i u:Site d)) (z₀.1 i))
    (hi : ∀ i, Function.Injective (fderiv ℝ (fun u => (e i u:Site d)) (z₀.1 i)))
    (hsrc : ∀ i, z₀.1 i ∈ (e i).source)
    (first : ∀ i, 0 < z₀.2 i) (last : 0 < 1-∑ i, z₀.2 i)
    (a b : ℝ) (hab : a < b)
    (EL : Endpoint e z₀.1 (BaseEndpoints.sphere C (anchor e z₀.1) N a))
    (ER : Endpoint e z₀.1 (BaseEndpoints.sphere C (anchor e z₀.1) N b))
    (neg : ⟪N,(EL.extra EL.u:Site d)-anchor e z₀.1⟫_ℝ < 0)
    (pos : 0 < ⟪N,(ER.extra ER.u:Site d)-anchor e z₀.1⟫_ℝ)
    (ordL : ∀ p : V, (p:Site d) ∈ ballContacts V (BaseEndpoints.sphere C (anchor e z₀.1) N a) →
      Ordinary atlas.chart (BaseEndpoints.sphere C (anchor e z₀.1) N a) p)
    (ordR : ∀ p : V, (p:Site d) ∈ ballContacts V (BaseEndpoints.sphere C (anchor e z₀.1) N b) →
      Ordinary atlas.chart (BaseEndpoints.sphere C (anchor e z₀.1) N b) p)
    : CommonLocalWindow V (query e z₀) δ := by
  have : Nonempty V := ⟨e (Fin.last r) (z₀.1 (Fin.last r))⟩
  obtain ⟨J,hJ,c,available⟩ := configurations_at_endpoints atlas hV e z₀ C N hδ hd rank hnorm
    hs hi hsrc first last a b hab EL ER neg pos ordL ordR
  obtain ⟨U,hU,hq,hin,estimate⟩ := expected_of_configurations_uniform hV (tangent V)
    (canonical_atlas atlas) (by simpa using hδ) (query e z₀) J hJ c available
  refine ⟨U,hU,hq,hin,?_⟩
  intro m M hm hM
  obtain ⟨b',hb,C₁,hC₁,hcount⟩ := estimate m M hm hM
  refine ⟨b',hb,C₁,hC₁,?_⟩
  intro rule μ prob law n hn y hy
  obtain ⟨rule',heq⟩ := recast (show d = Module.finrank ℝ (Site d) by simp [Site]) rule
  have count := hcount rule' μ (by simpa [Site] using law) n hn y hy
  simpa only [heq,Site,finrank_euclideanSpace_fin] using count

theorem count_at_endpoints {ι : Type*} (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (e : Charts δ r V) (z₀ : Parameters δ r) (C N : Site d)
    (hδ : 0 < δ) (hd : d = (r+1)*(δ+1))
    (rank : Module.finrank ℝ (chordTangents (fun i u => (e i u : Site d)) z₀) = d-1)
    (hnorm : N ∈ (chordTangents (fun i u => (e i u : Site d)) z₀)ᗮ)
    (hs : ∀ i, ContDiffAt ℝ 2 (fun u => (e i u:Site d)) (z₀.1 i))
    (hi : ∀ i, Function.Injective (fderiv ℝ (fun u => (e i u:Site d)) (z₀.1 i)))
    (hsrc : ∀ i, z₀.1 i ∈ (e i).source)
    (first : ∀ i, 0 < z₀.2 i) (last : 0 < 1-∑ i, z₀.2 i)
    (a b : ℝ) (hab : a < b)
    (EL : Endpoint e z₀.1 (BaseEndpoints.sphere C (anchor e z₀.1) N a))
    (ER : Endpoint e z₀.1 (BaseEndpoints.sphere C (anchor e z₀.1) N b))
    (neg : ⟪N,(EL.extra EL.u:Site d)-anchor e z₀.1⟫_ℝ < 0)
    (pos : 0 < ⟪N,(ER.extra ER.u:Site d)-anchor e z₀.1⟫_ℝ)
    (ordL : ∀ p : V, (p:Site d) ∈ ballContacts V (BaseEndpoints.sphere C (anchor e z₀.1) N a) →
      Ordinary atlas.chart (BaseEndpoints.sphere C (anchor e z₀.1) N a) p)
    (ordR : ∀ p : V, (p:Site d) ∈ ballContacts V (BaseEndpoints.sphere C (anchor e z₀.1) N b) →
      Ordinary atlas.chart (BaseEndpoints.sphere C (anchor e z₀.1) N b) p)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) : LocalWindow V (query e z₀) δ m M := by
  exact (count_at_endpoints_uniform atlas hV e z₀ C N hδ hd rank hnorm hs hi hsrc first last
    a b hab EL ER neg pos ordL ordR).specialize hm hM

end Crossings.InterfaceTheorem
