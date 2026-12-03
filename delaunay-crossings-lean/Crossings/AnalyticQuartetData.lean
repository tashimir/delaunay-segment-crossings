-- The physical quartet is uniformly close to the limiting interpolation data throughout the parameter ranges, with no dependence on the separation of the two front sites.
import Crossings.AnalyticBandCoordinates
import Crossings.PerturbedTiltScale

noncomputable section
namespace Crossings.AnalyticQuartetData
open Set Filter Metric CircleGeometry HelicalAngularCharts HelicalContact HelixGlobal
  PerturbedTilt AnalyticBandJets AnalyticQuartetGeometry
open scoped Topology ContDiff

theorem eventual_close {γ : Fin 3 → ℝ → Space} {M : ℕ} (smooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (jets : Matches M γ) (hM : 2≤M) {ε : ℝ} (ep : 0<ε) (es : ε<1/3)
    (exponent : 2<ε*((M-1 : ℕ):ℝ)) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t∈Icc 0 ((n:ℝ)^(-ε)/2), ∀ e∈Icc (1:ℝ) 2,
      ∀ k∈Icc (0:ℝ) 4, ∀ F∈Icc (1:ℝ) 2, ∀ U∈Icc (1:ℝ) 2,
      dist (ideal e k U) (data (γ 0) (fun b => γ (rearIndex b)) t e (t+F*(width n)^2)
        (width n) k (t+U*(width n)^2)) < δ := by
  have half : 0<δ/2 := half_pos hd
  obtain ⟨r,hr,close⟩ := point_velocity smooth jets (by omega) hd
  obtain ⟨wMax,hwMax,heights⟩ := exact_heights half
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ep).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),phase_window ep es,lim.eventually_lt_const hr,
    width_zero.eventually_lt_const hwMax,shrinking_band smooth jets hM ep exponent half] with
    n hn fit small smallw band
  intro t ht e he k hk F hF U hU
  let T := (n:ℝ)^(-ε)
  let w := width n
  have Tpos : 0<T := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have inside := points_in_window fit.1 fit.2.1 fit.2.2 ht
  have t0 : t ∈ Icc 0 T := ⟨ht.1,by linarith [ht.2]⟩
  have r0 : t+e*w^3 ∈ Icc 0 T := inside.1 e ⟨by linarith [he.1],by linarith [he.2]⟩
  have f0 : t+F*w^2 ∈ Icc 0 T := inside.2 F hF
  have u0 : t+U*w^2 ∈ Icc 0 T := inside.2 U hU
  have near (x : ℝ) (hx : x∈Icc 0 T) : |x|<r :=
    (abs_of_nonneg hx.1).symm ▸ hx.2.trans_lt small
  apply data_close smooth hd fit.1
  · exact ⟨(close t (near _ t0)).1 1,(close _ (near _ r0)).1 2,
      (close _ (near _ f0)).1 0,(close _ (near _ u0)).2⟩
  · intro i j hj x hx
    have mem : x∈Icc 0 T := by
      rcases hx with h|h|h|h
      · exact h ▸ t0
      · exact h ▸ r0
      · exact h ▸ f0
      · exact h ▸ u0
    have cent := inside.1 k hk
    have rate := band i j (by omega) (t+k*w^3) x
      (by rw [abs_of_nonneg cent.1]; exact cent.2)
      (by rw [abs_of_nonneg mem.1]; linarith [mem.2])
    simpa [w,scale_cube hn] using rate
  · exact heights w ⟨fit.1,smallw⟩ e he k hk F hF U hU

end Crossings.AnalyticQuartetData
