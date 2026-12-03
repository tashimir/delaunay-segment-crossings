-- Derivation of the uniform closed-ball theorem from the three contact identities, allowing one simultaneous exchange of the two rear labels.
import Crossings.ExactFamilyCharts
import Crossings.CurveSimultaneousContactBalls

noncomputable section
namespace Crossings.ExactFamilyCharts.Hyp
open Set Filter Metric CircleGeometry CurveSimultaneousTilt CurveSimultaneousTiltScale ExactFamilyEnclosure
open scoped Topology ContDiff
variable {g : Charts} (h : Hyp g)
include h

private theorem exact_arc (f : ℝ→Space) (a : ℝ×ℝ→ℝ) (k : ℕ)
    (sm : ∀ u∈g.J, ContDiffAt ℝ ∞ f u) (c : ContinuousOn a (g.J ×ˢ g.T))
    (p : ∀ q∈g.J ×ˢ g.T, 0<a q)
    (fac : ∀ t∈g.T, ∀ u∈g.J, g.P t (f u)=a (u,t)*(u-t)^k) :
    ExactArc g.Jopen g.T g.c (sphereOffset g.c g.radius) f k := by
  refine ⟨fun u hu => ((sm u (Ioo_subset_Icc_self hu)).of_le (by simp)).contDiffWithinAt,?_⟩
  intro t ht
  have ct : ContinuousOn (fun u => a (u,t)) g.J := c.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hu => ⟨hu,ht⟩)
  have near : g.J ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds (h.time_open ht)) Ioo_subset_Icc_self
  refine ⟨fun u => a (u,t),(ct _ (h.time_chart ht)).continuousAt near,p _ ⟨h.time_chart ht,ht⟩,?_⟩
  filter_upwards [near] with u hu
  rw [arcPower_eq_sphere_power,←g.poweq,fac _ ht _ hu]

theorem directions :
    (∃ p : Bool, ∀ t∈g.T, ∃ α>(0:ℝ), ∃ β<(0:ℝ), α • (g.rear p t-g.front t)+β • (g.rear (!p) t-g.front t)=deriv g.front t) ∧
      ∀ t∈g.T, intrinsicInterior ℝ (convexHull ℝ ({g.front t,g.rear true t,g.rear false t}:Set Space))⊆
        interior (convexHull ℝ g.Γ) := by
  have B := h.exact_arc g.front g.aB 4 (fun u hu => h.front_smooth u (h.chart_ext hu)) h.coeffF h.positiveF h.factorF
  have R (p : Bool) := h.exact_arc (g.rear p) (g.aR p) 2 (h.rear_smooth p) (h.coeffR p) (h.positiveR p) (h.factorR p)
  obtain ⟨α,β,_,_,orient,split⟩ := lemma_D1 isOpen_Ioo (convex_Ioo ..) h.Tpos h.time_open
    (fun t ht => ((h.center_smooth _ ht).differentiableAt (by simp)).differentiableWithinAt)
    (fun t ht => ((h.radius_smooth _ ht).differentiableAt (by simp)).differentiableWithinAt)
    B (R true) (R false) (Γ:=g.Γ) (fun _ hu => h.front_sites (Ioo_subset_Icc_self hu))
    (fun _ ht => h.rear_sites true (h.time_chart ht)) (fun _ ht => h.rear_sites false (h.time_chart ht))
    (fun t ht => ⟨(h.distinct _ ht).1,(h.distinct _ ht).2.1,(h.distinct _ ht).2.2,by simpa using h.velocity t ht⟩)
  refine ⟨?_,fun t ht => (split t ht).2.2⟩
  have eq (t : ℝ) (ht : t∈g.T) := ((split t ht).1 (α t) (β t)).2 ⟨rfl,rfl⟩
  rcases orient with yes|no
  · exact ⟨true,fun t ht => ⟨α t,(yes t ht).1,β t,(yes t ht).2,by simpa using eq t ht⟩⟩
  · exact ⟨false,fun t ht => ⟨β t,(no t ht).2,α t,(no t ht).1,by simpa [add_comm] using eq t ht⟩⟩

private theorem independent (p : Bool) {t : ℝ} (ht : t∈g.T) :
    LinearIndependent ℝ ![g.rear p t-g.front t,g.rear (!p) t-g.front t] := by
  let c := g.c t-g.front t
  have powerF : g.P t (g.front t)=0 := by rw [h.factorF t ht t (h.time_chart ht)]; simp
  have dist (i : Bool) : ‖(g.rear i t-g.front t)-c‖=‖c‖ := by
    have z : g.P t (g.rear i t)=0 := by rw [h.factorR i t ht t (h.time_chart ht)]; simp
    rw [g.poweq] at z powerF
    have norm : ‖g.rear i t-g.c t‖=‖g.front t-g.c t‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    dsimp [c]
    rw [show g.rear i t-g.front t-(g.c t-g.front t)=g.rear i t-g.c t by abel,norm,norm_sub_rev]
  have dd := h.distinct t ht
  have st (i : Bool) : g.rear i t≠g.front t := by cases i <;> first | exact dd.1 | exact dd.2.1
  have ne : g.rear p t≠g.rear (!p) t := by cases p <;> first | exact dd.2.2 | exact dd.2.2.symm
  exact chord_independence (sub_ne_zero.mpr (st _)) (sub_ne_zero.mpr (st _))
    (fun e => ne (sub_left_inj.mp e)) (dist _) (dist _)

private theorem bounds : ∃ m>0, ∀ q∈g.J ×ˢ g.T, m≤g.aB q ∧ ∀ p, m≤g.aR p q := by
  let M := g.J ×ˢ g.T
  have compact : IsCompact M := isCompact_Icc.prod isCompact_Icc
  have neT : (0:ℝ)∈g.T := ⟨le_rfl,h.Tpos.le⟩
  have ne : M.Nonempty := ⟨(0,0),h.time_chart neT,neT⟩
  obtain ⟨b,hb,mb⟩ := compact.exists_isMinOn ne h.coeffF
  obtain ⟨x,hx,mx⟩ := compact.exists_isMinOn ne (h.coeffR true)
  obtain ⟨y,hy,my⟩ := compact.exists_isMinOn ne (h.coeffR false)
  let m := min (g.aB b) (min (g.aR true x) (g.aR false y))
  refine ⟨m,lt_min (h.positiveF b hb) (lt_min (h.positiveR true x hx) (h.positiveR false y hy)),?_⟩
  intro q hq
  refine ⟨(min_le_left ..).trans (mb hq),?_⟩
  intro p
  cases p
  · exact ((min_le_right ..).trans (min_le_right ..)).trans (my hq)
  · exact ((min_le_right ..).trans (min_le_left ..)).trans (mx hq)

theorem chart_family :
    ∃ p : Bool, ∀ {K : Set ℝ}, IsCompact K → K.Nonempty → K⊆interior g.T →
      Nonempty (Data (g.H p) g.Φ g.Γ K g.T g.J h.U) := by
  obtain ⟨⟨p,hp⟩,_⟩ := h.directions
  refine ⟨p,?_⟩
  intro K hk ne sub
  obtain ⟨m,hm,bds⟩ := h.bounds
  obtain ⟨a,ha,margin⟩ := h.uniform_margin
  have sm (u : ℝ) (hu : u∈g.J) : ContDiffAt ℝ ∞ (deriv g.front) u :=
    (h.front_smooth u (h.chart_ext hu)).derivWithin (by simp)
  let acc := deriv (deriv g.front)
  have ct : ContinuousOn (fun u => ‖acc u‖) g.J := fun u hu =>
    (((sm u hu).derivWithin (by simp : ∞+1≤(∞:ℕ∞ω))).continuousAt.norm).continuousWithinAt
  have neT : (0:ℝ)∈g.T := ⟨le_rfl,h.Tpos.le⟩
  obtain ⟨z,_,upper⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h.time_chart neT⟩ ct
  have sign (t : ℝ) (ht : t∈g.T) : 0<Dplus (reference (g.H p) t) ∧ Dminus (reference (g.H p) t)<0 ∧ 0≤(g.H p).af (t,t) := by
    obtain ⟨α,ap,β,bn,eq⟩ := hp t ht
    have co := coefficients_unique (h.independent p ht) eq
    exact ⟨mul_pos (h.positiveR p _ ⟨h.time_chart ht,ht⟩) (co.1.symm ▸ ap),
      mul_neg_of_pos_of_neg (h.positiveR (!p) _ ⟨h.time_chart ht,ht⟩) (co.2.symm ▸ bn),
      (h.positiveF _ ⟨h.time_chart ht,ht⟩).le⟩
  have marks : g.marks g.Jopen ⊆ Marked (g.H p) g.J := by
    intro x hx
    rcases hx with ⟨u,hu,eq⟩|⟨u,hu,eq⟩|⟨u,hu,eq⟩
    · exact Or.inl ⟨u,Ioo_subset_Icc_self hu,eq⟩
    · cases p
      · exact Or.inr (Or.inr ⟨u,Ioo_subset_Icc_self hu,eq⟩)
      · exact Or.inr (Or.inl ⟨u,Ioo_subset_Icc_self hu,eq⟩)
    · cases p
      · exact Or.inr (Or.inl ⟨u,Ioo_subset_Icc_self hu,eq⟩)
      · exact Or.inr (Or.inr ⟨u,Ioo_subset_Icc_self hu,eq⟩)
  refine ⟨⟨h.compact,hk,ne,sub,isCompact_Icc,h.time_chart,h.chart_ext,convex_Icc ..,h.front_sites,
    ⟨h.rear_sites p,h.rear_sites (!p)⟩,h.power p,fun _ ht => h.regular p (sub ht),
    fun _ ht => h.independent p (interior_subset (sub ht)),fun _ ht => sign _ (interior_subset (sub ht)),
    h.taylor,h.factorF,m,hm,fun t ht u hu => (bds (u,t) ⟨hu,ht⟩).1,?_,acc,
    fun u hu => ((h.front_smooth u (h.chart_ext hu)).differentiableAt (by simp)).hasDerivAt,
    fun u hu => ((sm u hu).differentiableAt (by simp)).hasDerivAt,‖acc z‖,norm_nonneg _,fun _ hu => upper hu,
    a,ha,fun t ht x hx => margin t ht x ⟨hx.1,fun hx' => hx.2 (marks hx')⟩⟩⟩
  intro t ht u hu
  have bd := (bds (u,t) ⟨hu,ht⟩).2
  change m*(u-t)^2≤g.P t (g.rear p u) ∧ m*(u-t)^2≤g.P t (g.rear (!p) u)
  rw [h.factorR p t ht u hu,h.factorR (!p) t ht u hu]
  exact ⟨mul_le_mul_of_nonneg_right (bd _) (sq_nonneg _),mul_le_mul_of_nonneg_right (bd _) (sq_nonneg _)⟩

theorem localized : ∃ p : Bool, ∀ {K : Set ℝ}, IsCompact K → K.Nonempty → K⊆interior g.T →
    ExactFamilyEnclosure.Localized (g.H p) g.Φ g.Γ K := by
  obtain ⟨p,H⟩ := h.chart_family
  exact ⟨p,fun hk ne sub => ExactFamilyEnclosure.localized (H hk ne sub).some⟩

theorem phase_balls (p : Bool) : CurveSimultaneousContactBalls.PhaseBalls g.Γ (g.rear p) (g.rear (!p)) g.front := by
  have B := h.exact_arc g.front g.aB 4 (fun u hu => h.front_smooth u (h.chart_ext hu)) h.coeffF h.positiveF h.factorF
  have R (i : Bool) := h.exact_arc (g.rear i) (g.aR i) 2 (h.rear_smooth i) (h.coeffR i) (h.positiveR i) (h.factorR i)
  apply CurveSimultaneousContactBalls.exact_family isOpen_Ioo (convex_Ioo ..) h.Tpos h.time_open
    (fun t ht => ((h.center_smooth _ ht).differentiableAt (by simp)).differentiableWithinAt)
    (fun t ht => ((h.radius_smooth _ ht).differentiableAt (by simp)).differentiableWithinAt)
    B (R p) (R (!p)) (fun _ hu => h.front_sites (Ioo_subset_Icc_self hu))
    (fun _ ht => h.rear_sites p (h.time_chart ht)) (fun _ ht => h.rear_sites (!p) (h.time_chart ht))
  intro t ht
  have d := h.distinct t ht
  have v : iteratedDeriv 1 g.front t≠0 := by simpa using h.velocity t ht
  cases p
  · exact ⟨d.2.1,d.1,d.2.2.symm,v⟩
  · exact ⟨d.1,d.2.1,d.2.2,v⟩

theorem localized_and_balls :
    ∃ p : Bool, CurveSimultaneousContactBalls.PhaseBalls g.Γ (g.rear p) (g.rear (!p)) g.front ∧
      ∀ {K : Set ℝ}, IsCompact K → K.Nonempty → K⊆interior g.T →
        ExactFamilyEnclosure.Localized (g.H p) g.Φ g.Γ K := by
  obtain ⟨p,lo⟩ := h.localized
  exact ⟨p,h.phase_balls p,lo⟩

end Crossings.ExactFamilyCharts.Hyp
