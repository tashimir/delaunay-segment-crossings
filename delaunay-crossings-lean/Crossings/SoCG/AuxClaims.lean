-- Supporting spheres and the geometry of crossing cells.
import Crossings.HelicalContact
import Crossings.MovingProfileExperiment
import Crossings.RegularManifold

noncomputable section

namespace Crossings.SoCG.AUX

open Real Set Filter Metric Topology MeasureTheory
open scoped Asymptotics InnerProductSpace

theorem cos_taylor_six :
    (fun w : ℝ => Real.cos w - (1 - w^2/2 + w^4/24 - w^6/720)) =o[𝓝 0] (fun w : ℝ => w^6) := by
  have tc (w : ℝ) : taylorWithinEval Real.cos 6 univ 0 w = 1-w^2/2+w^4/24-w^6/720 := by
    rw [taylorWithinEval_succ _ 5,taylorWithinEval_succ _ 4,taylorWithinEval_succ _ 3,
      taylorWithinEval_succ _ 2,taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0]
    norm_num [taylor_within_zero_eval,iteratedDerivWithin_univ,Real.iteratedDeriv_add_one_cos,
      Real.iteratedDeriv_add_one_sin,smul_eq_mul,Nat.factorial]
    ring
  have t := taylor_isLittleO_univ (x₀:=0) (n:=6) Real.contDiff_cos
  simp only [tc,sub_zero] at t
  convert! t using 1

theorem front_bigO :
    (fun w : ℝ => HelicalContact.front w - w^4/12) =O[𝓝 0] (fun w : ℝ => w^6) := by
  have h := (cos_taylor_six.isBigO.const_mul_left (2:ℝ)).sub
    ((Asymptotics.isBigO_refl (fun w : ℝ => w^6) (𝓝 0)).const_mul_left (1/360:ℝ))
  convert! h using 1
  ext w
  unfold HelicalContact.front
  ring

theorem front_sixth_bound : ∃ C η : ℝ, 0 < η ∧ ∀ w : ℝ, |w| < η →
    |HelicalContact.front w - w^4/12| ≤ C * w^6 := by
  obtain ⟨C, hC⟩ := front_bigO.bound
  obtain ⟨η, hη, inside⟩ := Metric.mem_nhds_iff.mp hC
  refine ⟨C, η, hη, fun w hw => ?_⟩
  have val := inside (mem_ball_zero_iff.mpr (by simpa using hw))
  change ‖HelicalContact.front w - w^4/12‖ ≤ C * ‖w^6‖ at val
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ w^6 by positivity)] using val

theorem rear_cubic_bound {z w : ℝ} (hz : z^2 = 2) (hw : |w| ≤ 1) :
    |HelicalContact.rear z w - 2*w^2| ≤ |w|^3 := by
  have s := abs_le.mp (HelicalContact.slope_error hw)
  have c := abs_le.mp (HelicalContact.curvature_error hw)
  have zb : |z| ≤ 3/2 := by nlinarith [sq_abs z, abs_nonneg z]
  have a0 := abs_nonneg w
  have p4 : |w|^4 ≤ |w|^3 := pow_le_pow_of_le_one a0 hw (by norm_num)
  have p5 : |w|^5 ≤ |w|^3 := pow_le_pow_of_le_one a0 hw (by norm_num)
  have p3 : 0 ≤ |w|^3 := pow_nonneg a0 3
  have w3 := abs_le.mp (le_of_eq (abs_pow w 3))
  have hB : |2*(w-sin w)| ≤ |w|^3/3 + |w|^5/50 := by
    rw [abs_le]; constructor <;> linarith [w3.1, w3.2, s.1, s.2]
  have hzB : |z*(2*(w-sin w))| ≤ (3/2)*(|w|^3/3 + |w|^5/50) := by
    rw [abs_mul]; exact mul_le_mul zb hB (abs_nonneg _) (by norm_num)
  have e : HelicalContact.rear z w - 2*w^2 = (2*(1-cos w)-w^2) + z*(2*(w-sin w)) := by
    unfold HelicalContact.rear; ring
  have a2 := abs_le.mp hzB
  rw [e, abs_le]; constructor <;> linarith [c.1, c.2, a2.1, a2.2]

theorem rear_bigO {z : ℝ} (hz : z^2 = 2) :
    (fun w : ℝ => HelicalContact.rear z w - 2*w^2) =O[𝓝 0] (fun w : ℝ => |w|^3) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) one_pos] with w hw
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hw
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg w) 3), one_mul]
  exact rear_cubic_bound hz hw

abbrev FSpace (δ : ℕ) := MovingProfileGeometry.Space (Secant.Site δ) (Secant.Site δ)

abbrev Fsurface (δ : ℕ) : Set (FSpace δ) :=
  MovingProfileGeometry.surface 0 (ContinuousLinearMap.id ℝ (Secant.Site δ))

abbrev Fatlas (δ : ℕ) :=
  MovingProfileAtlas.atlas 0 le_rfl (ContinuousLinearMap.id ℝ (Secant.Site δ))

theorem Fsurface_eq (δ : ℕ) : Fsurface δ =
    {y | ∃ (x : ℝ) (u : Secant.Site δ), x^2 + ‖u‖^2 = 1 ∧
      MovingProfileGeometry.block x ((2:ℝ) • u) (x • u) = y} := by
  ext y
  simp only [Fsurface, MovingProfileGeometry.surface, MovingProfileGeometry.site,
    MovingProfilePower.level, Set.mem_ofPred_eq, ContinuousLinearMap.id_apply]
  constructor
  · rintro ⟨x,u,h,rfl⟩; exact ⟨x,u,by linarith,rfl⟩
  · rintro ⟨x,u,h,rfl⟩; exact ⟨x,u,by linarith,rfl⟩

end Crossings.SoCG.AUX

namespace Crossings.SoCG

open Real Set Filter Metric Topology MeasureTheory
open scoped Asymptotics

theorem example_F_regular_bound (δ : ℕ) (dim : 0 < δ) :
    (0 : AUX.FSpace δ) ∈ RegularManifold.regular (AUX.Fatlas δ) ∧
    ∃ r > (0:ℝ), closedBall (0 : AUX.FSpace δ) r ⊆ RegularManifold.regular (AUX.Fatlas δ) ∧
      ∀ m M : ℝ, 0 < m → 0 < M → ∃ C > (0:ℝ), ∃ N : ℕ,
        ∀ rule : RegularTheorem.Selection (AUX.Fsurface δ) (Module.finrank ℝ (AUX.FSpace δ)),
        ∀ (μ : Measure (AUX.FSpace δ)) [IsProbabilityMeasure μ],
          SamplingLaw.OnSupport (AUX.Fsurface δ) δ μ m M →
          ∀ n ≥ N, ∀ a b : AUX.FSpace δ, segment ℝ a b ⊆ closedBall 0 r →
            RegularTheorem.expected rule μ n a b ≤ C * (1 + dist a b * (n:ℝ)^(1/(δ:ℝ))) := by
  let w : Secant.Site δ := EuclideanSpace.single ⟨0, dim⟩ 1
  have hw : ‖w‖ = 1 := by simp [w]
  obtain ⟨hQ, -⟩ := MovingProfileExperiment.projected_case (Z := Secant.Site δ) dim 0 le_rfl
    zero_le_one (ContinuousLinearMap.id ℝ _) (fun y => ⟨y, rfl⟩) w hw (fun t u => by simp)
  have h0 : (0 : AUX.FSpace δ) ∈ RegularManifold.regular (AUX.Fatlas δ) := by
    apply hQ
    unfold MovingProfileSeries.Q
    exact ⟨0, ⟨by linarith [Real.sqrt_nonneg 5], by linarith [Real.sqrt_nonneg 5]⟩, zero_smul ℝ _⟩
  have hopen := RegularManifold.isOpen_regular (AUX.Fatlas δ)
    (MovingProfileAtlas.compact 0 le_rfl _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hsub : closedBall (0 : AUX.FSpace δ) (ε/2) ⊆ RegularManifold.regular (AUX.Fatlas δ) :=
    (closedBall_subset_ball (by linarith)).trans hball
  refine ⟨h0, ε/2, by linarith, hsub, ?_⟩
  intro m M hm hM
  have non : Nonempty (MovingProfileGeometry.surface (U := Secant.Site δ) (Z := Secant.Site δ) 0
      (ContinuousLinearMap.id ℝ (Secant.Site δ))) :=
    ⟨⟨MovingProfileGeometry.site (ContinuousLinearMap.id ℝ (Secant.Site δ)) 1 0, 1, 0,
      by simp [MovingProfilePower.level], rfl⟩⟩
  have d : 0 < Module.finrank ℝ (Secant.Site δ) := by simpa [Secant.Site] using dim
  simpa only [Secant.Site, finrank_euclideanSpace_fin] using
    RegularTheorem.compact_estimate (AUX.Fatlas δ) (MovingProfileAtlas.compact 0 le_rfl _) d
      (isCompact_closedBall 0 (ε/2)) hsub hm hM

theorem helix_powers :
    (∀ t u : ℝ, HelicalContact.power t (HelicalContact.screw u 1 0 0) =
      HelicalContact.front (u - t)) ∧
    (∀ w : ℝ, HelicalContact.front w = w^2 - 2*(1 - Real.cos w)) ∧
    (fun w : ℝ => HelicalContact.front w - w^4/12) =O[𝓝 0] (fun w : ℝ => w^6) ∧
    (∃ C η : ℝ, 0 < η ∧ ∀ w : ℝ, |w| < η → |HelicalContact.front w - w^4/12| ≤ C * w^6) ∧
    ∀ z : ℝ, z^2 = 2 →
      (∀ t u : ℝ, HelicalContact.power t (HelicalContact.screw u (-1) z z) =
        HelicalContact.rear z (u - t)) ∧
      (fun w : ℝ => HelicalContact.rear z w - 2*w^2) =O[𝓝 0] (fun w : ℝ => |w|^3) ∧
      ∀ w : ℝ, |w| ≤ 1 → |HelicalContact.rear z w - 2*w^2| ≤ |w|^3 :=
  ⟨HelicalContact.front_power, fun _ => rfl, AUX.front_bigO, AUX.front_sixth_bound,
    fun _ hz => ⟨HelicalContact.rear_power hz, AUX.rear_bigO hz,
      fun _ hw => AUX.rear_cubic_bound hz hw⟩⟩

theorem helix_powers_positive :
    ∃ η > (0:ℝ), ∀ w : ℝ, w ≠ 0 → |w| < η →
      0 < HelicalContact.front w ∧ ∀ z : ℝ, z^2 = 2 → 0 < HelicalContact.rear z w := by
  obtain ⟨η, hη, hb⟩ := HelicalContact.front_bounds
  refine ⟨min η 1, lt_min hη one_pos, fun w hw0 hw => ⟨?_, fun z hz => ?_⟩⟩
  · have h4 : 0 < w^4 := lt_of_le_of_ne (by positivity) (Ne.symm (pow_ne_zero 4 hw0))
    have := (hb w (lt_of_lt_of_le hw (min_le_left _ _))).1
    linarith
  · have h2 : 0 < w^2 := lt_of_le_of_ne (sq_nonneg w) (Ne.symm (pow_ne_zero 2 hw0))
    have := (HelicalContact.rear_bounds hz (le_of_lt (lt_of_lt_of_le hw (min_le_right _ _)))).1
    linarith

end Crossings.SoCG
