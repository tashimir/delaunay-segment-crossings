-- Uniform prolate-spheroid walks for laws with common mass bounds on a fixed middle band, after normalization to the unit sphere.
import Crossings.AxialSpheroidCoverage
import Crossings.SliceSphereGeometry
import Crossings.SliceWalkLower
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section

namespace Crossings.AxialSpheroidWalk

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.Secant Crossings.AxialSpheroid
open Crossings.SliceWalkUpper Crossings.SliceWalkLower Crossings.SegmentCount Crossings.Occupancy
open Crossings.AxialSpheroidCoverage Crossings.SliceGeneralPosition
open scoped InnerProductSpace ENNReal

def BandLaw (j : ℕ) (η lo hi : ℝ) (ν : Measure (unit j)) : Prop :=
  ∀ A : Set (unit j), MeasurableSet A → (∀ p∈A, (p:Site (j+1)) 0∈Ioo (-η) η) →
      let H := (μH[(j:ℝ)] : Measure (unit j))
      lo*(H.real A/H.real univ) ≤ ν.real A ∧ ν.real A ≤ hi*(H.real A/H.real univ)

theorem walk_of_strip (k : ℕ) {κ η lo hi : ℝ} (_hk : 0<κ) (gap : κ<η) (inside : η<1)
    (hlo : 0<lo) (hhi : 0<hi) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (a R : ℝ) (ha : 0<a) (elong : a<R),
      let T := stretch (k+1) R a (ha.trans elong) ha
      let V := unit (k+1)
      ∀ (μ : Measure (T '' V)) [IsProbabilityMeasure μ], μ ≪ μH[((k+1:ℕ):ℝ)] →
      BandLaw (k+1) η lo hi (pulledLaw T V μ) →
      ∀ (rule : Selection (T '' V) (fun p => ‖p‖^2) ((k+1)+1)) (n : ℕ), N≤n → CoversHull rule n →
      ∀ u v : Site ((k+1)+1), segment ℝ u v ⊆ T '' closedBall 0 κ →
      let cost := ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ u v)).card:ℝ)
          ∂sampleLaw μ n
      c*(1+(n:ℝ)*(|v 0-u 0|/R)) ≤ cost ∧ cost ≤ C*(1+(n:ℝ)*(|v 0-u 0|/R)) := by
  let E := Site ((k+1)+1)
  let V := unit (k+1)
  let Q : Set E := closedBall 0 κ
  let I := Ioo (-η) η
  have hu : κ<1 := gap.trans inside
  let _ : Nonempty (sphere (0:Site ((k+1)+1)) 1) := (NormedSpace.sphere_nonempty (E:=Site ((k+1)+1))).mpr (by norm_num : (0:ℝ)≤1) |>.coe_sort
  have hQ : Q ⊆ interior (convexHull ℝ V) := by
    rw [show convexHull ℝ V=closedBall (0:E) 1 from convexHull_sphere_eq_closedBall _ zero_le_one,
      interior_closedBall _ one_ne_zero]
    exact closedBall_subset_ball hu
  have proj (p:E) : |p 0|≤‖p‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p 0
  have rangeV (p:E) (hp:p∈V) : SliceWindowTheorem.axis p ∈ Icc (-1:ℝ) 1 := by
    have norm : ‖p‖=1 := by simpa [V,unit] using hp
    exact abs_le.mp ((proj p).trans_eq norm)
  have hI : SliceWindowTheorem.axis '' Q ⊆ I := by
    rintro z ⟨w,hw,rfl⟩
    apply abs_lt.mp
    have norm : ‖w‖≤κ := by simpa [Q] using hw
    exact ((proj w).trans norm).trans_lt gap
  have hlevels : I ⊆ Ioo (-1:ℝ) 1 := fun p hp => ⟨(neg_lt_neg inside).trans hp.1,hp.2.trans inside⟩
  obtain ⟨c,hc,C,hC,N,bound⟩ := axial_walk (SliceSphereGeometry.atlas (k+1))
    (isCompact_sphere (0:E) 1) (isCompact_closedBall (0:E) κ) hQ rangeV
    SliceSphereGeometry.submersion SliceSphereGeometry.fills isOpen_Ioo hI hlevels (M:=2)
    (by norm_num : (0:ℝ)<2) hlo hhi
  refine ⟨c,hc,C,hC,N,?_⟩
  intro a R ha elong T W μ prob ac band rule n hn cov u v included
  let ν := pulledLaw T W μ
  let _ : IsProbabilityMeasure ν := prob_pulledLaw T μ
  let ht := fun x : E => (x 0)^2
  let ht' := fun p : E => ‖p‖^2
  have scale : 0<R^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr elong) (add_pos (ha.trans elong) ha)]
  have height : ∀ x∈W, ht' (T x)=(R^2-a^2)*ht x+a^2 := fun x hx =>
    height_on_unit (ha.trans elong) ha x hx
  let sel := pullSelection T scale height rule
  have regular : ContDiffOn ℝ 2 (fun x:ℝ => x^2) (Icc (-1:ℝ) 1) := by fun_prop
  have deriv (x:ℝ) : iteratedDeriv 2 (fun y:ℝ => y^2) x = 2 := by
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  have hyp : HyperplaneNull (ν.map ((↑) : W → E)) := by
    have he : ν.map ((↑) : W → E) = μ.map (fun p => ((siteMap T W).symm p : E)) :=
      Measure.map_map measurable_subtype_coe (siteMap T W).symm.continuous.measurable
    rw [he]
    exact AxialSpheroidHyperplanes.pulled_hyperplane_null (Nat.succ_pos _) T μ ac
  have hh := @bound (fun x:ℝ => x^2) regular (fun x _ => ⟨(deriv x).ge,(deriv x).le⟩) ν (prob_pulledLaw T μ)
    band hyp sel n hn (pull_covers T scale height rule cov) (T.symm u) (T.symm v) (segment_pull T included)
  have cost := expected_eq T scale height rule ν μ (map_pulledLaw T μ) (T.symm u) (T.symm v) n
  rw [T.apply_symm_apply,T.apply_symm_apply] at cost
  have ratio := axis_ratio (ha.trans elong) ha (T.symm u) (T.symm v)
  change |(T (T.symm v)) 0 - (T (T.symm u)) 0|/R = _ at ratio
  rw [T.apply_symm_apply,T.apply_symm_apply] at ratio
  rw [ratio,← cost]
  exact hh

end Crossings.AxialSpheroidWalk
