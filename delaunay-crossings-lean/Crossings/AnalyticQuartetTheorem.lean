-- Used in fourth-order contact on a connected analytic curve.
import Crossings.AnalyticQuartetLoop
import Crossings.AnalyticQuartetExterior
import Crossings.AnalyticQuartetData
import Crossings.PerturbedEmptyFourSites

noncomputable section
namespace Crossings.AnalyticQuartetTheorem
open Set Filter Metric Real CircleGeometry HelicalAngularCharts HelicalContact HelixGlobal
open AnalyticQuartetGeometry AnalyticQuartetGuards PerturbedEmpty
open scoped Topology ContDiff

private theorem front_scale {n : ℕ} (hn : 0<n) :
    (1/(n:ℝ))^(2/3:ℝ) = (width n)^2 := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  rw [scale_sq hn,one_div,Real.inv_rpow hp.le,Real.rpow_neg hp.le]

private theorem normalized {t u w : ℝ} (wp : 0<w) (hu : u∈Icc (t+w^2) (t+2*w^2)) :
    ∃ U∈Icc (1:ℝ) 2, u=t+U*w^2 := by
  have wp' : 0<w^2 := by positivity
  refine ⟨(u-t)/w^2,⟨(le_div_iff₀ wp').mpr (by linarith [hu.1]),
    (div_le_iff₀ wp').mpr (by linarith [hu.2])⟩,?_⟩
  field_simp
  ring

private theorem marked_cover (γ : Fin 3→ℝ→Space) (r : ℝ) :
    AnalyticQuartetGeometry.neighborhood γ r ⊆ marked (γ 0) (fun p => γ (rearIndex p)) (J r) := by
  intro x hx
  rcases mem_iUnion.mp hx with ⟨i,u,hu,rfl⟩
  have h : u∈J r := Ioo_subset_Icc_self hu
  fin_cases i
  · exact Or.inl ⟨u,h,rfl⟩
  · exact Or.inr (Or.inl ⟨u,h,rfl⟩)
  · exact Or.inr (Or.inr ⟨u,h,rfl⟩)

def SampleEmpty (Γ : Set Space) (b : ℝ → Space) (rear : Bool → ℝ → Space)
    (J : Set ℝ) (t r f g d : ℝ) (o : Space) (R : ℝ) : Prop :=
  ∀ Y⊆Γ, vertices b rear t r f g ⊆ Y →
    (∀ u∈Ioo f g, b u∉Y) →
    (∀ u∈J, |u-t|≤d → rear true u∈Y → u=t) →
    (∀ u∈J, |u-r|≤d → rear false u∈Y → u=r) →
    Y ∩ closedBall o R = vertices b rear t r f g ∧ Disjoint Y (ball o R)

private theorem matching_order {M : ℕ} {ε : ℝ} (ep : 0<ε) (es : ε<1/3)
    (exponent : 2<ε*((M-1:ℕ):ℝ)) : 4≤M := by
  by_contra! small
  have bound : ((M-1:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show M-1≤2 by omega)
  nlinarith [mul_le_mul_of_nonneg_left bound ep.le]

def Conclusion (Γ : Set Space) (γ : Fin 3 → ℝ → Space) (ε : ℝ) : Prop :=
    ∃ r>0, ∃ C>0, ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n≥n₀,
      let h := 1/(n:ℝ)
      let T := (n:ℝ)^(-ε)
      let b := γ 0
      let rear := fun p => γ (rearIndex p)
      ∀ t∈Icc 0 (T/2), ∀ e∈Icc (1:ℝ) 2,
      ∀ f∈Icc (t+h^(2/3:ℝ)) (t+2*h^(2/3:ℝ)), ∀ g∈Icc (t+h^(2/3:ℝ)) (t+2*h^(2/3:ℝ)),
      f<g → vertices b rear t (t+e*h) f g ⊆ Γ ∧
        AffineIndependent ℝ (![rear true t,rear false (t+e*h),b f,b g] : Fin 4 → Space) ∧
        ∃ o R, Localized Γ b rear (J r) t (t+e*h) f g (C*h) o R ∧
          SampleEmpty Γ b rear (J r) t (t+e*h) f g (C*h) o R

theorem proposition_C_1 {M : ℕ} (G : Germs M) {ε : ℝ}
    (ep : 0<ε) (es : ε<1/3) (exponent : 2<ε*((M-1:ℕ):ℝ)) :
    Conclusion G.Γ G.γ ε := by
  unfold Conclusion
  have hm := matching_order ep es exponent
  obtain ⟨r,rp,m,mp,maps,raw⟩ := raw_bounds G hm ep exponent
  let b := G.γ 0
  let rear := fun p => G.γ (rearIndex p)
  obtain ⟨δ,dp,C,Cp,w₀,w₀p,fit⟩ := four_sites (b:=b) (rear:=rear) (J:=J r) G.compact
    isCompact_Icc (convex_Icc ..) (fun _ _ => ((G.smooth 0).of_le (by simp)).contDiffAt)
    ((G.smooth 0).differentiable (by simp)) (by norm_num : 0<(1/4:ℝ)) zero_le_one mp
  have close := AnalyticQuartetData.eventual_close G.smooth G.jets (by omega) ep es exponent dp
  have main : ∀ᶠ n : ℕ in atTop, ∀ t∈Icc 0 ((n:ℝ)^(-ε)/2), ∀ e∈Icc (1:ℝ) 2,
      ∀ f∈Icc (t+(width n)^2) (t+2*(width n)^2),
      ∀ g∈Icc (t+(width n)^2) (t+2*(width n)^2), f<g →
      let w := width n
      vertices b rear t (t+e*w^3) f g ⊆ G.Γ ∧
      AffineIndependent ℝ (![rear true t,rear false (t+e*w^3),b f,b g] : Fin 4 → Space) ∧
      ∃ o R, Localized G.Γ b rear (J r) t (t+e*w^3) f g (C*w^3) o R ∧
          SampleEmpty G.Γ b rear (J r) t (t+e*w^3) f g (C*w^3) o R := by
    filter_upwards [phase_window ep es, width_zero.eventually_lt_const w₀p,raw,close] with n win sw rawN near
    rintro t ht e he f hf g hg fg
    let w := width n
    let T := (n:ℝ)^(-ε)
    have wp := win.1
    have ⟨times,fronts⟩ := points_in_window wp win.2.1 win.2.2 ht
    have incl : Icc 0 T ⊆ J r := Icc_subset_Icc (by linarith) rawN.1.le
    obtain ⟨F,hF,ef⟩ := normalized wp hf
    obtain ⟨H,hH,eg⟩ := normalized wp hg
    have fj : f∈J r := incl (ef ▸ fronts F hF)
    have gj : g∈J r := incl (eg ▸ fronts H hH)
    have tj : t∈J r := incl (by simpa using times 0 (by norm_num [mem_Icc]))
    have rtj : t+e*w^3∈J r := incl (times e ⟨by linarith [he.1],by linarith [he.2]⟩)
    have sites : vertices b rear t (t+e*w^3) f g ⊆ G.Γ := by
      intro x hx
      rcases hx with rfl | rfl | rfl | last
      · exact maps _ tj
      · exact maps _ rtj
      · exact maps _ fj
      · exact (mem_singleton_iff.mp last) ▸ maps _ gj
    have pert (k) (hk : k∈Icc (0:ℝ) 4) (u) (hu : u∈Icc f g) :
        ∃ U∈Icc (1:ℝ) 2, dist (PerturbedTilt.ideal e k U) (PerturbedTilt.data b rear t e f w k u)<δ := by
      obtain ⟨U,hU,eu⟩ := normalized wp (Icc_subset_Icc hf.1 hg.2 hu)
      refine ⟨U,hU,?_⟩
      rw [ef,eu]
      exact near t ht e he k hk F hF U hU
    obtain ⟨ind,o,R,loc⟩ := fit w ⟨wp,sw⟩ t e f g he fj gj hf.1 fg pert (fun k hk => by
      obtain ⟨ff,rr,ext⟩ := rawN.2 _ (times k hk)
      exact ⟨by simpa using ff,by simpa [rear] using rr,
        fun x hx => ext x ⟨hx.1,fun hit => hx.2 (marked_cover G.γ r hit)⟩⟩)
    refine ⟨sites,ind,o,R,loc,?_⟩
    intro Y sub sel next plus minus
    have h := sampled loc sub sel next plus minus
    exact ⟨h.1,h.2.1⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp main
  refine ⟨r,rp,C,Cp,max N 1,by omega,?_⟩
  intro n hn
  have np : 0<n := by omega
  simpa only [front_scale np,scale_cube np,b,rear] using hN n (le_trans (le_max_left ..) hn)

theorem on_analytic_loop (c : ℝ → Space) (analytic : AnalyticOnNhd ℝ c univ)
    (regular : ∀ t, deriv c t≠0) (per : Function.Periodic c (2*π))
    (embedded : Topology.IsClosedEmbedding (per.lift : Angle → Space))
    (γ : Fin 3 → ℝ → Space) (θ : Fin 3 → ℝ → ℝ)
    (smooth : ∀ i, ContDiff ℝ ∞ (γ i)) {M : ℕ} (jets : AnalyticBandJets.Matches M γ)
    (germs : ∀ i, c ∘ θ i =ᶠ[𝓝 (0:ℝ)] γ i)
    (outside : ∀ x∈range c, (∀ i, x≠γ i 0) → 0<power 0 x)
    {ε : ℝ} (ep : 0<ε) (es : ε<1/3) (exponent : 2<ε*((M-1:ℕ):ℝ)) :
    Conclusion (range c) γ ε := by
  have hM : 1≤M := (by decide : 1≤4).trans (matching_order ep es exponent)
  let L : SmoothCircleLength.Loop := ⟨c,analytic.contDiff,regular,per,embedded⟩
  have image : range c=L.Γ := by
    apply Subset.antisymm
    · rintro x ⟨t,rfl⟩
      exact ⟨(t:Angle),rfl⟩
    · rintro x ⟨a,rfl⟩
      induction a using Angle.induction_on with | _ t => exact ⟨t,rfl⟩
  let G := AnalyticQuartetLoop.of_local_charts L γ θ hM smooth jets germs
    (fun x hx => outside x (image.symm ▸ hx))
  rw [image]
  exact proposition_C_1 G ep es exponent

theorem for_close_analytic_curves {B : ℝ} (Bpos : 0<B) :
    ∃ ρ>0, ∀ (c : ℝ → Space) (_analytic : AnalyticOnNhd ℝ c univ)
      (_regular : ∀ t, deriv c t≠0) (per : Function.Periodic c (2*π))
      (_embedded : Topology.IsClosedEmbedding (per.lift : Angle → Space))
      (γ : Fin 3 → ℝ → Space) (θ : Fin 3 → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (γ i)) → (∀ i, c ∘ θ i =ᶠ[𝓝 (0:ℝ)] γ i) →
      (∀ i u, |u|≤1 → |power 0 (γ i u)-power 0 (helix i u)|≤B*|u|^5) →
      ∀ (refLoop : ℝ → Space) (U : Set ℝ) (m : ℝ), 0<m →
      (∀ a∈U, ∃ i u, |u|≤ρ ∧ c a=γ i u) →
      (∀ a∉U, m≤power 0 (refLoop a)) →
      (∀ a∉U, (‖c a-HelicalContact.center 0‖+‖refLoop a-HelicalContact.center 0‖)*
          dist (c a) (refLoop a)<m) →
      ∀ (M : ℕ), AnalyticBandJets.Matches M γ →
      ∀ (ε : ℝ), 0<ε → ε<1/3 → 2<ε*((M-1:ℕ):ℝ) → Conclusion (range c) γ ε := by
  obtain ⟨ρ,hρ,localize⟩ := AnalyticQuartetExterior.radius_of_bound Bpos
  refine ⟨ρ,hρ,?_⟩
  intro c analytic reg per emb γ θ sm germs close refLoop U m _ covered margin displacement M jets ε ep es expBound
  apply on_analytic_loop c analytic reg per emb γ θ sm jets germs _ ep es expBound
  exact AnalyticQuartetExterior.exterior_of_approximation (localize γ close) covered margin
    (fun a ha => (AnalyticQuartetExterior.power_displacement 0 (c a) (refLoop a)).trans_lt (displacement a ha))

end Crossings.AnalyticQuartetTheorem
