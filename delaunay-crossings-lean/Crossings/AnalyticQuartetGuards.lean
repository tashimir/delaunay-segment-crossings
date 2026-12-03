-- The two contact estimates and the far-field margin hold on the same phase window.
import Crossings.AnalyticQuartetGeometry
import Crossings.AnalyticBandScales

noncomputable section
namespace Crossings.AnalyticQuartetGuards
open Set Filter Metric Real CircleGeometry HelicalAngularCharts HelicalContact HelixGlobal
open AnalyticBandJets AnalyticQuartetGeometry
open scoped Topology ContDiff

structure Germs (M : ℕ) where
  Γ : Set Space
  γ : Fin 3 → ℝ → Space
  compact : IsCompact Γ
  manifold : ChartedSpace ℝ Γ
  smooth : ∀ i, ContDiff ℝ ∞ (γ i)
  jets : Matches M γ
  charts : ∃ R>0, ∀ i, MapsTo (γ i) (Ioo (-R) R) Γ ∧ InjOn (γ i) (Ioo (-R) R)
  exterior : ∀ x∈Γ, (∀ i, x≠γ i 0) → 0<power 0 x

def J (r : ℝ) := Icc (-r) r

theorem raw_bounds {M : ℕ} (G : Germs M) (hm : 4≤M) {ε : ℝ} (ep : 0<ε)
    (exponent : 2<ε*((M-1:ℕ):ℝ)) :
    ∃ r>0, ∃ m>0, (∀ i, MapsTo (G.γ i) (J r) G.Γ) ∧
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-ε)<r ∧
      ∀ τ∈Icc 0 ((n:ℝ)^(-ε)),
      (∀ u∈J r, (1/4:ℝ)*(u-τ)^2-(width n ^3)^2 ≤
        iteratedDeriv 2 (fun v => power τ (G.γ 0 v)) u) ∧
      (∀ p u, u∈J r → (1/4:ℝ)*(u-τ)^2-(width n ^3)^2 ≤
        power τ (G.γ (rearIndex p) u)) ∧
      (∀ x∈G.Γ \ AnalyticQuartetGeometry.neighborhood G.γ r, m≤power τ x) := by
  let : ChartedSpace ℝ G.Γ := G.manifold
  obtain ⟨R,Rpos,charts⟩ := G.charts
  obtain ⟨R',R'pos,outerErr⟩ := small_quadratic G.smooth G.jets hm (by norm_num : (0:ℝ)<1/16)
  let r := min (min R R') 1 / 4
  have rp : 0<r := by dsimp [r]; positivity
  have rR : r<R := by dsimp [r]; linarith [(min_le_left (min R R') 1).trans (min_le_left R R')]
  have rR' : r≤R' := by dsimp [r]; linarith [(min_le_left (min R R') 1).trans (min_le_right R R')]
  have rq : r≤1/4 := by dsimp [r]; linarith [min_le_right (min R R') (1:ℝ)]
  have sub : J r ⊆ Ioo (-R) R := Icc_subset_Ioo (by linarith) rR
  have sub' : Ioo (-r) r ⊆ Ioo (-R) R := Ioo_subset_Ioo (by linarith) rR.le
  let S := G.Γ \ AnalyticQuartetGeometry.neighborhood G.γ r
  have comp : IsCompact S := compact_remainder G.compact (fun i => (G.smooth i).continuous)
    (fun i => (charts i).2.mono sub') (fun i => (charts i).1.mono_left sub')
  have strict (x : Space) (hx : x∈S) : 0<power 0 x := by
    apply G.exterior x hx.1
    intro i eq
    exact hx.2 (mem_iUnion.mpr ⟨i,0,⟨neg_lt_zero.mpr rp,rp⟩,eq.symm⟩)
  obtain ⟨m,mp,ext⟩ := uniform_exterior comp strict
  obtain ⟨b,bp,exterior⟩ := Metric.mem_nhds_iff.mp ext
  refine ⟨r,rp,m,mp,fun i => (charts i).1.mono_left sub,?_⟩
  have tz : Tendsto (fun n : ℕ => (n:ℝ)^(-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ep).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),tz.eventually_lt_const rp,tz.eventually_lt_const bp,
    shrinking_band G.smooth G.jets (by omega) ep exponent (a:=1) zero_lt_one] with n hn nr nb errors
  refine ⟨nr,?_⟩
  intro τ hτ
  have ta : |τ| ≤ (n:ℝ)^(-ε) := by rw [abs_of_nonneg hτ.1]; exact hτ.2
  have ta' : |τ| ≤ 1 := by linarith
  have bound (i : Fin 3) (j : ℕ) (hj : j≤2) (u : ℝ) (hu : u∈J r)
      (low : 1/2*(u-τ)^2 ≤ iteratedDeriv j (fun v => power τ (helix i v)) u) :
      1/4*(u-τ)^2-(width n^3)^2 ≤ iteratedDeriv j (fun v => power τ (G.γ i v)) u := by
    have au : |u|≤r := abs_le.mpr hu
    have l := outerErr i j hj τ u ta' (au.trans rR')
    rw [errorJet_eq G.smooth] at l
    have bnd := combine_errors (E:=1) (h:=width n^3) ta low (fun inside => by
      rw [scale_cube hn,← errorJet_eq G.smooth]
      exact errors i j hj τ u ta inside) (by simpa only [sq_abs] using l) zero_le_one
    simpa using bnd
  have us (u : ℝ) (hu : u∈J r) : |u-τ|≤1 := by
    have au : |u|≤r := abs_le.mpr hu
    calc |u-τ| ≤ |u|+|τ| := abs_sub _ _
         _ ≤ 1 := by linarith
  refine ⟨fun u hu => bound 0 2 (by decide) u hu (front_lower (us u hu)),?_,?_⟩
  · intro p u hu
    have hb := (rear_bounds (rear_height_sq p) (us u hu)).1
    have he := helix_power_rear p τ u
    simpa only [iteratedDeriv_zero, id_eq] using
      bound (rearIndex p) 0 (by decide) u hu (by
        simp only [iteratedDeriv_zero, he]
        linarith [sq_nonneg (u-τ)])
  · apply exterior (a:=τ)
    rw [mem_ball,Real.dist_eq,sub_zero]
    linarith

end Crossings.AnalyticQuartetGuards
