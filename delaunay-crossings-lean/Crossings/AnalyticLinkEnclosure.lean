-- The full closed ball of a tilted analytic-link quartet meets only the front interval between its two vertices and two rear guard intervals.
import Crossings.AnalyticLinkTilt
import Crossings.CurveSimultaneousCorrection
import Crossings.CurveFrontInterval

noncomputable section
namespace Crossings.AnalyticLinkEnclosure
open Set Filter Metric Function CircleGeometry AnalyticLinkHeights AnalyticLinkProjection
open AnalyticLinkCircles AnalyticLinkEmbedding AnalyticLinkArcCharts AnalyticLinkContactFamily
open AnalyticLinkExterior AnalyticLinkTilt CurveSimultaneousTiltRoot CurveSimultaneousIncidence
open CurveQuarticTaylor SupportSlopes SphereSupport
open scoped Topology ContDiff InnerProductSpace

private theorem compact_link : IsCompact link := by
  let : Fact (0<(2*Real.pi:ℝ)) := ⟨by positivity⟩
  let : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*Real.pi:ℝ)))
  have eq : link=range (circle true)∪range (circle false) := by rw [range_circle,range_circle]; rfl
  rw [eq]
  exact (isCompact_range (continuous_circle true)).union (isCompact_range (continuous_circle false))

private theorem sub_band : band⊆interior phases := by
  rw [phases,interior_Icc]
  intro t h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem sub_phases : phases⊆window := by
  intro t h
  exact ⟨by dsimp [left]; linarith [h.1],by dsimp [right]; linarith [h.2]⟩

private def Z (q : ℝ×ℝ) := weight q.1 (beta q.2)*AnalyticLinkHeights.front (q.2-q.1)

private theorem actual {t : ℝ} (ht : t∈phases) (u : ℝ) : Z (t,u)=ballPower t (beta u) := (powers ht u).1.symm

private theorem factor {t : ℝ} (ht : t∈phases) (u : ℝ) : Z (t,u)=A (t,u)*(u-t)^4 :=
  (actual ht u).trans (powers_on_arcs (u:=u) ht).1

private theorem quartic : Contact Z A phases univ := by
  refine ⟨isOpen_univ,convex_univ,subset_univ _,?_,?_,fun t ht => .of_forall (factor ht)⟩
  · intro t ht u _
    have cb : ContDiffAt ℝ ∞ beta u := (analyticAt_beta u).contDiffAt
    have bb : ContDiffAt ℝ ∞ (beta ∘ Prod.snd) (t,u) := cb.comp (t,u) contDiffAt_snd
    have prod : ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => ⟪beta q.2,beta q.2⟫_ℝ) (t,u) := bb.inner ℝ bb
    have den : ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => 3+Real.cos (2*q.1)/AnalyticLinkHeights.b) (t,u) := by fun_prop
    have fr : ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => 2*(1-Real.cos (q.2-q.1))^2) (t,u) := by fun_prop
    change ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => ((1+‖beta q.2‖^2)/(3+Real.cos (2*q.1)/AnalyticLinkHeights.b))*(2*(1-Real.cos (q.2-q.1))^2)) (t,u)
    simp_rw [←real_inner_self_eq_norm_sq]
    exact ((contDiffAt_const.add prod).div den (pole_positive ht).ne').mul fr
  · intro t ht
    have cb := (continuousAt_weight t ht (beta t)).comp_of_eq
      (show ContinuousAt (fun x : ℝ => (t,beta x)) t from continuousAt_const.prodMk continuous_beta.continuousAt) rfl
    exact cb.mul (AnalyticLinkContactOrders.continuous_coefficients.1.continuousAt.comp
      (continuousAt_id.sub continuousAt_const))

private theorem front_band (C ξ : ℝ) (hC : 0≤C) (hξ : 0<ξ) :
    ∃ r>0, ∃ η>0, ∀ τ∈phases, ∀ w∈Ioo (0:ℝ) η, ∀ f∈window, ∀ g∈window,
      dist f τ<r → dist g τ<r → ξ*w^2≤f-τ → f<g → ∀ L : Plane Space,
      ‖L.grad‖≤C*(w^3)^2 → (∀ x∈link, L.eval x≤C*(w^3)^2) →
      ballPower τ (beta f)=L.eval (beta f) → ballPower τ (beta g)=L.eval (beta g) →
      ∀ u∈window, u<f ∨ g<u → 0<ballPower τ (beta u)-L.eval (beta u) := by
  obtain ⟨m,hm,_,bounds⟩ := AnalyticLinkContactFamily.uniform 0
  have smooth : ContDiff ℝ ∞ beta := contDiff_iff_contDiffAt.mpr fun t => (analyticAt_beta t).contDiffAt
  have dv : ContDiff ℝ ∞ (deriv beta) := ContDiff.deriv' (by simpa using smooth)
  have da : ContDiff ℝ ∞ (deriv (deriv beta)) := ContDiff.deriv' (by simpa using dv)
  have ca := da.continuous.norm
  have ne : window.Nonempty := nonempty_Icc.mpr (by norm_num [left,right])
  obtain ⟨b,hb,maxi⟩ := isCompact_Icc.exists_isMaxOn ne ca.continuousOn
  obtain ⟨r,hr,η,hη,ok⟩ := CurveFrontInterval.interval quartic isCompact_Icc Subset.rfl sub_phases
    (subset_univ _) (convex_Icc ..) hm (fun t ht u hu => (bounds (t,u) ⟨ht,hu⟩).1)
    (fun _ ht u _ => factor ht u) beta (deriv beta) (deriv (deriv beta))
    (fun u _ => (analyticAt_beta u).differentiableAt.hasDerivAt)
    (fun u _ => (dv.differentiable (by simp) u).hasDerivAt) (norm_nonneg _) hC hξ (fun u hu => maxi hu)
  refine ⟨r,hr,η,hη,?_⟩
  intro τ ht w hw f hf g hg nf ng xf fg L grad height zf zg u hu out
  rw [←actual ht u]
  exact ok τ ht w hw f hf g hg nf ng xf fg L grad (fun v _ => height _ (Or.inl ⟨v,rfl⟩))
    ((actual ht f).trans zf) ((actual ht g).trans zg) u hu out

private theorem inside_arcs {x : Space} (hx : x∈interiors) :
    x∈beta '' window ∨ x∈rho '' window ∨ x∈(fun u => rho (u+phase)) '' window := by
  rcases hx with ⟨θ,hθ,rfl⟩|⟨θ,hθ,rfl⟩
  · change θ∈arc 0 at hθ
    obtain ⟨u,hu,rfl⟩ := hθ
    exact Or.inl ⟨u,⟨by dsimp [left]; linarith [hu.1],by dsimp [right]; linarith [hu.2]⟩,rfl⟩
  · change θ∈arc 0 ∪ arc phase at hθ
    rcases hθ with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
    · exact Or.inr (Or.inl ⟨u,⟨by dsimp [left]; linarith [hu.1],by dsimp [right]; linarith [hu.2]⟩,rfl⟩)
    · refine Or.inr (Or.inr ⟨u-phase,⟨by dsimp [left]; linarith [hu.1],by dsimp [right]; linarith [hu.2]⟩,?_⟩)
      change rho (u-phase+phase)=rho u
      rw [sub_add_cancel]

private theorem offsets {ξ r w k F : ℝ} (hp : 0<ξ) (_hr : 0<r) (hw : 0<w)
    (hw1 : w≤1) (small : w < ξ/8) (close : w < r/(ξ+2))
    (hk : k∈Icc (0:ℝ) 2) (hF : F∈Icc (ξ/2) ξ) (t : ℝ) :
    dist (t+F*w^2) (t+k*w^3)<r ∧ (ξ/4)*w^2≤(t+F*w^2)-(t+k*w^3) := by
  have w2 : w^2≤w := by simpa using pow_le_pow_of_le_one hw.le hw1 (show 1≤2 by decide)
  have w3 : w^3≤w := by simpa using pow_le_pow_of_le_one hw.le hw1 (show 1≤3 by decide)
  have kw : k*w≤ξ/4 := by nlinarith [mul_le_mul_of_nonneg_right hk.2 hw.le]
  have pos : 0≤F := by linarith [hF.1]
  have low := mul_le_mul_of_nonneg_right (by linarith [hF.1] : ξ/4≤F-k*w) (sq_nonneg w)
  have sz := (lt_div_iff₀ (by linarith : 0<ξ+2)).mp close
  have fw := mul_le_mul hF.2 w2 (sq_nonneg w) hp.le
  have kww := mul_le_mul hk.2 w3 (pow_nonneg hw.le _) (by norm_num)
  rw [Real.dist_eq,abs_lt]
  exact ⟨⟨by nlinarith [mul_nonneg pos (sq_nonneg w),mul_nonneg hp.le hw.le],
    by nlinarith [mul_nonneg hk.1 (pow_nonneg hw.le 3)]⟩,by linarith only [low]⟩

def allowed (t D h f g : ℝ) : Set Space :=
  beta '' Icc f g ∪ (rho '' Icc (t-D*h) (t+D*h) ∪
    (fun u => rho (u+phase)) '' Icc (t-D*h) (t+D*h))

theorem guarded_sphere :
    ∃ ξ₁>0, ∃ ξ₂>ξ₁, ∃ D>0, ∃ ω₀>0,
      ∀ t∈band, ∀ e∈Icc (1:ℝ) 2, ∀ w∈Ioo (0:ℝ) ω₀,
      ∀ F∈Icc ξ₁ ξ₂, ∀ G∈Icc ξ₁ ξ₂, F<G →
        let f := t+F*w^2
        let g := t+G*w^2
        let a := rho t
        let b := rho ((t+e*w^3)+phase)
        let c := beta f
        let z := beta g
        AffineIndependent ℝ (![a,b,c,z] : Fin 4 → Space) ∧
          ∃ k∈Ioo 0 e, ∃ R> (0:ℝ),
            let o := SphereSupport.center (tiltedPlane H Φ t e F w k)
            ({a,b,c,z}:Set Space)⊆sphere o R ∧
              link ∩ closedBall o R ⊆ allowed t D (w^3) f g := by
  obtain ⟨ξ,hξ,ω₁,h₁,inc⟩ := four_sites
  obtain ⟨C,hC,ω₂,h₂,cor⟩ := CurveSimultaneousCorrection.uniform_correction H P
    (show IsCompact band from isCompact_Icc) (nonempty_Icc.mpr (by norm_num)) sub_band
    physical_data (fun _ ht => regular (sub_band ht)) (fun _ ht => independent (interior_subset (sub_band ht)))
    compact_link hξ
  obtain ⟨r,hr,η,hη,front⟩ := front_band C (ξ/4) hC.le (by positivity)
  obtain ⟨D,hD,ε,hε,rear⟩ := CurveTiltExclusion.analytic_link C hC.le
  obtain ⟨ν,hν,fit⟩ := window_inside (show IsCompact band from isCompact_Icc) sub_band hξ
  let W := min ω₁ (min ω₂ (min η (min ε (min 1 (min (ξ/8) (min (r/(ξ+2)) ν))))))
  have h : 0<W := by dsimp [W]; positivity
  refine ⟨ξ/2,by positivity,ξ,by linarith,D,hD,W,h,?_⟩
  intro t ht e he w hw F hF G hG FG
  have small := hw.2
  dsimp only [W] at small
  simp only [lt_min_iff] at small
  obtain ⟨w₁,w₂,wη,wε,w1,wx,wr,wν⟩ := small
  have inside (U : ℝ) (hU : U∈Icc (ξ/2) ξ) : U∈Icc (0:ℝ) ξ := ⟨by linarith [hU.1],hU.2⟩
  obtain ⟨ind,k,hk,root,R,hR,sph⟩ := inc t ht e he w ⟨hw.1,w₁⟩ F (inside _ hF) G (inside _ hG) FG
  dsimp only
  refine ⟨ind,k,hk,R,hR,sph,?_⟩
  let τ := t+k*w^3
  let f := t+F*w^2
  let g := t+G*w^2
  let L := correction H P t e F w k
  let M := tiltedPlane H Φ t e F w k
  let o := SphereSupport.center M
  have k2 : k∈Icc (0:ℝ) 2 := ⟨hk.1.le,hk.2.le.trans he.2⟩
  have lifts := fit t ht w ⟨hw.1,wν⟩
  have hτ : τ∈phases := lifts.1 k k2
  have cf : f∈window := sub_phases (lifts.2 F (inside _ hF))
  have cg : g∈window := sub_phases (lifts.2 G (inside _ hG))
  have foff := offsets hξ hr hw.1 w1.le wx wr k2 hF t
  have goff := offsets hξ hr hw.1 w1.le wx wr k2 hG t
  have fg : f<g := by dsimp [f,g]; linarith [mul_lt_mul_of_pos_right FG (sq_pos_of_pos hw.1)]
  have bound := cor t ht e he F (inside _ hF) k ⟨hk.1.le,hk.2.le⟩ w ⟨hw.1,w₂⟩
  have val (x : Space) (hx : x∈link) : L.eval x≤C*(w^3)^2 := (le_abs_self _).trans (bound.2.2 x hx)
  have zero : gap SphereSupport.height M (beta g)=0 := by
    unfold P at root
    rw [CurveSimultaneousIncidence.corrected_gap] at root
    exact (div_eq_zero_iff.mp root).resolve_right (pow_ne_zero _ (pow_ne_zero _ hw.1.ne'))
  have og : dist (beta g) o=R := sph (by simp : H.front (t+G*w^2) ∈
    ({H.plus t,H.minus (t+e*w^3),H.front (t+F*w^2),H.front (t+G*w^2)}:Set Space))
  have ofront : dist (beta f) o=R := sph (by simp : H.front (t+F*w^2) ∈
    ({H.plus t,H.minus (t+e*w^3),H.front (t+F*w^2),H.front (t+G*w^2)}:Set Space))
  have power (x : Space) : gap SphereSupport.height M x=ballPower τ x-L.eval x :=
    CurveTiltExclusion.tilted_gap τ L x
  have first : gap SphereSupport.height M (beta f)=0 := by
    rw [gap_eq_power_of_plane,←dist_eq_norm] at zero ⊢
    change dist (beta g) o ^ 2 - _ = 0 at zero
    change dist (beta f) o ^ 2 - _ = 0
    rw [ofront,←og]
    exact zero
  have heights := front τ hτ w ⟨hw.1,wη⟩ f cf g cg foff.1 goff.1 foff.2 fg L bound.1 val
    (sub_eq_zero.mp ((power _).symm.trans first)) (sub_eq_zero.mp ((power _).symm.trans zero))
  have weak : w^3≤w := by simpa using pow_le_pow_of_le_one hw.1.le w1.le (show 1≤3 by decide)
  have w3 : w^3∈Ioo (0:ℝ) ε := ⟨pow_pos hw.1 _,weak.trans_lt wε⟩
  have rest := rear t (w^3) k w3 k2 hτ L val (beta g) zero
  change Disjoint (closedBall o (dist (beta g) o)) (link \ interiors) ∧ _ at rest
  intro x hx
  obtain ⟨hx,hb⟩ := hx
  change x∈closedBall o R at hb
  rw [←og] at hb
  have hi : x∈interiors := by
    by_contra nope
    exact disjoint_left.mp rest.1 hb ⟨hx,nope⟩
  rcases inside_arcs hi with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · have good : u∈Icc f g := by
      by_contra outside
      have out : u<f ∨ g<u := by simpa only [mem_Icc,not_and_or,not_le] using outside
      have nonpos := (CurveTiltExclusion.inside_iff zero _).mp hb
      rw [power] at nonpos
      exact (heights _ hu out).not_ge nonpos
    exact Or.inl ⟨u,good,rfl⟩
  · have hu' := (abs_le.mp (rest.2 true u hu hb))
    exact Or.inr (Or.inl ⟨u,⟨by linarith [hu'.1],by linarith [hu'.2]⟩,rfl⟩)
  · have hu' := (abs_le.mp (rest.2 false u hu hb))
    exact Or.inr (Or.inr ⟨u,⟨by linarith [hu'.1],by linarith [hu'.2]⟩,rfl⟩)

end Crossings.AnalyticLinkEnclosure
