-- Smooth sphere and chart hypotheses for the uniform quartic-contact construction.
import Crossings.ExactFamilyEnclosure

noncomputable section
namespace Crossings.ExactFamilyCharts
open Set Filter Metric CircleGeometry CurveQuarticTaylor CurveSimultaneousTilt
open CurveSimultaneousTiltScale CurveSimultaneousTiltRoot SupportSlopes SphereSupport ExactFamilyEnclosure
open scoped Topology InnerProductSpace ContDiff

structure Charts where
  T₀ : ℝ
  η : ℝ
  Γ : Set Space
  front : ℝ→Space
  rear : Bool→ℝ→Space
  c : ℝ→Space
  radius : ℝ→ℝ
  aB : ℝ×ℝ→ℝ
  aR : Bool→ℝ×ℝ→ℝ

section
variable (g : Charts)
def Charts.T := Icc (0:ℝ) g.T₀
def Charts.J := Icc (-g.η) (g.T₀+g.η)
def Charts.Jopen := Ioo (-g.η) (g.T₀+g.η)
def Charts.Φ (t : ℝ) := powerPlane (g.c t) (g.radius t ^ 2)
def Charts.P (t : ℝ) (x : Space) := physical g.Φ t x
def Charts.F (q : ℝ×ℝ) := g.P q.1 (g.front q.2)
def Charts.A (q : ℝ×ℝ) := g.aB q.swap
def Charts.marks (J : Set ℝ) := g.front '' J ∪ (g.rear true '' J ∪ g.rear false '' J)
def Charts.H (p : Bool) : Family where
  front := g.front
  velocity := deriv g.front
  plus := g.rear p
  minus := g.rear (!p)
  af := g.aB
  ap := g.aR p
  am := g.aR (!p)
  sf q := CurveQuarticTaylor.normalized 1 g.F g.A q.swap

theorem Charts.poweq (t : ℝ) (x : Space) : g.P t x=‖x-g.c t‖^2-g.radius t^2 := gap_eq_power ..
end

structure Hyp (g : Charts) where
  Tpos : 0<g.T₀
  ηpos : 0<g.η
  compact : IsCompact g.Γ
  U : Set ℝ
  op : IsOpen U
  convex : Convex ℝ U
  chart_ext : g.J⊆U
  front_smooth : ∀ u∈U, ContDiffAt ℝ ∞ g.front u
  rear_smooth : ∀ p u, u∈g.J → ContDiffAt ℝ ∞ (g.rear p) u
  center_smooth : ∀ t∈g.T, ContDiffAt ℝ ∞ g.c t
  radius_smooth : ∀ t∈g.T, ContDiffAt ℝ ∞ g.radius t
  velocity : ∀ t∈g.T, deriv g.front t≠0
  distinct : ∀ t∈g.T, g.rear true t≠g.front t ∧ g.rear false t≠g.front t ∧ g.rear true t≠g.rear false t
  front_sites : MapsTo g.front g.J g.Γ
  rear_sites : ∀ p, MapsTo (g.rear p) g.J g.Γ
  chart_open : IsOpen ((↑) ⁻¹' (g.marks g.Jopen) : Set g.Γ)
  coeffF : ContinuousOn g.aB (g.J ×ˢ g.T)
  coeffR : ∀ p, ContinuousOn (g.aR p) (g.J ×ˢ g.T)
  positiveF : ∀ q∈g.J ×ˢ g.T, 0<g.aB q
  positiveR : ∀ p q, q∈g.J ×ˢ g.T → 0<g.aR p q
  factorF : ∀ t∈g.T, ∀ u∈g.J, g.P t (g.front u)=g.aB (u,t)*(u-t)^4
  factorR : ∀ p t, t∈g.T → ∀ u∈g.J, g.P t (g.rear p u)=g.aR p (u,t)*(u-t)^2
  strict : ∀ t∈g.T, ∀ x∈g.Γ, x≠g.front t → x≠g.rear true t → x≠g.rear false t → 0<g.P t x

section
variable {g : Charts} (h : Hyp g)
include h

theorem Hyp.time_open : g.T⊆g.Jopen := fun _ ht => ⟨by linarith [ht.1,h.ηpos],by linarith [ht.2,h.ηpos]⟩
theorem Hyp.time_chart : g.T⊆g.J := h.time_open.trans Ioo_subset_Icc_self
private theorem Hyp.nearJ {t : ℝ} (ht : t∈g.T) : g.J∈𝓝 t :=
  mem_of_superset (isOpen_Ioo.mem_nhds (h.time_open ht)) Ioo_subset_Icc_self

private theorem Hyp.at_coeff {t : ℝ} (ht : t∈g.T) (a : ℝ×ℝ→ℝ) (c : ContinuousOn a (g.J ×ˢ g.T)) :
    ContinuousAt (fun u => a (u,t)) t := by
  have within : ContinuousOn (fun u => a (u,t)) g.J :=
    c.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu,ht⟩)
  exact (within _ (h.time_chart ht)).continuousAt (h.nearJ ht)

private theorem Hyp.power_smooth {t : ℝ} (ht : t∈g.T) (x : Space) :
    ContDiffAt ℝ ∞ (fun q : ℝ×Space => g.P q.1 q.2) (t,x) := by
  let v (q : ℝ×Space) := q.2-g.c q.1
  have hc : ContDiffAt ℝ ∞ v (t,x) := contDiffAt_snd.sub ((h.center_smooth t ht).comp (t,x) contDiffAt_fst)
  have eq : (fun q : ℝ×Space => g.P q.1 q.2)=(fun q : ℝ×Space => ⟪v q,v q⟫_ℝ-(g.radius q.1)^2) := by
    funext q
    rw [g.poweq,real_inner_self_eq_norm_sq]
  rw [eq]
  exact (hc.inner ℝ hc).sub (((h.radius_smooth _ ht).comp (t,x) contDiffAt_fst).pow 2)

theorem Hyp.taylor : Contact g.F g.A g.T h.U := by
  refine ⟨h.op,h.convex,h.time_chart.trans h.chart_ext,?_,?_,?_⟩
  · intro t ht u hu
    let f (q : ℝ×ℝ) := (q.1,g.front q.2)
    have cf : ContDiffAt ℝ ∞ f (t,u) := contDiffAt_fst.prodMk ((h.front_smooth _ hu).comp (t,u) contDiffAt_snd)
    exact (h.power_smooth ht (g.front u)).comp (t,u) cf
  · intro t ht
    exact h.at_coeff ht _ h.coeffF
  · intro t ht
    filter_upwards [h.nearJ ht] with u hu using h.factorF _ ht _ hu

theorem Hyp.power (p : Bool) : PowerOn (g.H p) (physical g.Φ) g.T := by
  constructor
  · intro z t ht
    exact ((h.power_smooth ht z).continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
  · intro u hu t ht
    exact h.factorR p t ht u (h.time_chart hu)
  · intro u hu t ht
    exact h.factorR (!p) t ht u (h.time_chart hu)
  · intro u hu t ht
    exact h.factorF t ht u (h.time_chart hu)
  · intro u hu t ht
    have df : DifferentiableAt ℝ (fun v => g.F (t,v)) u :=
      ((h.taylor.smooth t ht u (h.chart_ext (h.time_chart hu))).comp u
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    exact (first_factor h.taylor ht (u:=u)) ▸ df.hasDerivAt
  · intro u hu
    exact ((h.front_smooth u (h.chart_ext (h.time_chart hu))).differentiableAt (by simp)).hasDerivAt

theorem Hyp.regular (p : Bool) {t : ℝ} (ht : t∈interior g.T) : Regular (g.H p) t := by
  have tt := interior_subset ht
  have uj := h.time_chart tt
  have coef (a : ℝ×ℝ→ℝ) (c : ContinuousOn a (g.J ×ˢ g.T)) : ContinuousAt a (t,t) :=
    c.continuousAt (prod_mem_nhds (h.nearJ tt) (mem_interior_iff_mem_nhds.mp ht))
  have dv : ContinuousAt (deriv g.front) t := by
    exact ((h.front_smooth t (h.chart_ext uj)).derivWithin (by simp : ∞+1≤(∞:ℕ∞ω))).continuousAt
  have trace := first_swapped h.taylor ht
  exact ⟨(h.rear_smooth p _ uj).continuousAt,(h.rear_smooth (!p) _ uj).continuousAt,
    (h.front_smooth _ (h.chart_ext uj)).continuousAt,dv,coef _ (h.coeffR p),coef _ (h.coeffR (!p)),
    coef _ h.coeffF,trace.1,trace.2⟩

theorem Hyp.uniform_margin : ∃ a>0, ∀ t∈g.T, ∀ x∈g.Γ \ g.marks g.Jopen, a≤g.P t x := by
  let E := g.Γ \ g.marks g.Jopen
  have cmp : IsCompact E := by
    let : CompactSpace g.Γ := isCompact_iff_compactSpace.mp h.compact
    have id : E = (Subtype.val : g.Γ→Space) '' (((↑) ⁻¹' (g.marks g.Jopen) : Set g.Γ)ᶜ) := by
      ext x
      constructor
      · rintro ⟨hx,ne⟩; exact ⟨⟨x,hx⟩,ne,rfl⟩
      · rintro ⟨x,ne,rfl⟩; exact ⟨x.property,ne⟩
    rw [id]
    exact h.chart_open.isClosed_compl.isCompact.image continuous_subtype_val
  let K := g.T ×ˢ E
  have c : IsCompact K := isCompact_Icc.prod cmp
  let power : ℝ×Space→ℝ := fun q => g.P q.1 q.2
  have ct : ContinuousOn power K := fun q hq => (h.power_smooth hq.1 q.2).continuousAt.continuousWithinAt
  by_cases n : K.Nonempty
  · obtain ⟨q,hq,minimal⟩ := c.exists_isMinOn n ct
    have openP := h.time_open hq.1
    have pos := h.strict _ hq.1 _ hq.2.1
      (fun eq => hq.2.2 (Or.inl ⟨q.1,openP,eq.symm⟩))
      (fun eq => hq.2.2 (Or.inr (Or.inl ⟨q.1,openP,eq.symm⟩)))
      (fun eq => hq.2.2 (Or.inr (Or.inr ⟨q.1,openP,eq.symm⟩)))
    refine ⟨power q,pos,?_⟩
    intro t ht x hx
    change power q≤power (t,x)
    exact minimal (show (t,x)∈K from ⟨ht,hx⟩)
  · refine ⟨1,zero_lt_one,?_⟩
    intro t ht x hx
    exact (n ⟨(t,x),show (t,x)∈K from ⟨ht,hx⟩⟩).elim

end
end Crossings.ExactFamilyCharts
