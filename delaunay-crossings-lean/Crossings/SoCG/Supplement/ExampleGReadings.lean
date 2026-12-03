-- Geometric criteria for a change of contacts on the sampled surface.
import Crossings.SoCG.InterfaceApplication
import Crossings.SoCG.InterfaceExampleSwitch
import Crossings.SoCG.InterfaceExampleGrowth
import Crossings.SoCG.GEN
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

noncomputable section
open Set Metric MeasureTheory
open Crossings Crossings.Secant Crossings.RegularManifold
open Crossings.SoCG.InterfaceExample

namespace Crossings.SoCG.ExampleGReadings

abbrev Mdl (m : ℕ) : Set (Site (2*((m+1)+1))) := Crossings.SoCG.InterfaceApplication.model m

theorem printed_extra (m : ℕ) :
    affineSpan ℝ (Mdl m) = ⊤ ∧ (0 : Site (2*((m+1)+1))) ∈ interior (convexHull ℝ (Mdl m)) := by
  obtain ⟨U, -, hU, sub, -⟩ := Crossings.SoCG.InterfaceApplication.example_window m
  have h0 := sub hU
  exact ⟨interior_convexHull_nonempty_iff_affineSpan_eq_top.mp ⟨0, h0⟩, h0⟩

theorem genuine_expectation (m : ℕ) (rule : RegularTheorem.Selection (Mdl m) (2*((m+1)+1)))
    (μ : Measure (Site (2*((m+1)+1)))) [IsProbabilityMeasure μ] {l u : ℝ}
    (hμ : SamplingLaw.OnSupport (Mdl m) (m+1) μ l u) (n : ℕ) (a b : Site (2*((m+1)+1))) :
    Integrable (fun w => ((SegmentCount.hits (rule.cells n w)
      (fun s => interior (WindowWalk.simplex s)) (segment ℝ a b)).card : ℝ))
      (Occupancy.sampleLaw μ n) :=
  Crossings.SoCG.GEN.integrable_count
    (Crossings.SoCG.InterfaceApplication.model_compact m).isClosed.measurableSet rule μ hμ.1 n a b

def phi (m : ℕ) (i : Fin (m+1)) : Ambient m →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (coords m)

theorem phi_point (m : ℕ) (i : Fin (m+1)) (x : ℝ) (u : Site (m+1)) :
    phi m i (point x u) = u i := by
  simp [phi, coords_point]

theorem axis_contacts_phi (m : ℕ) {i : Fin (m+1)} (hi : i ≠ 0) {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 2)
    {p : Ambient m} (hp : p ∈ imageG m ∩ sphere (axis m t) (radius t)) : phi m i p = 0 := by
  obtain ⟨⟨x, u, leaf, rfl⟩, hs⟩ := hp
  rw [phi_point]
  have hunit : (unit m) i = 0 := by simp [unit, EuclideanSpace.single_apply, hi]
  rcases lt_or_eq_of_le ht.1 with hlo | heq
  · rcases lt_or_eq_of_le ht.2 with hhi | heq'
    · have := (mid_contact_iff leaf ⟨hlo, hhi⟩).mp hs
      simp [this]
    · subst heq'
      rcases (plus_contact_iff leaf).mp hs with h | h
      · simp [h]
      · obtain ⟨-, rfl⟩ := unit_rigidity leaf h
        exact hunit
  · subst heq
    rcases (minus_contact_iff leaf).mp hs with h | h
    · simp [h]
    · have nl : x^2+‖-u‖^2=1 := by simpa using leaf
      have nc : (-u) 0 = 1 := by simp [h]
      obtain ⟨-, un⟩ := unit_rigidity nl nc
      have : u = -unit m := by rw [← un, neg_neg]
      simp [this, hunit]

theorem both_poles_plane (m : ℕ) {i : Fin (m+1)} (hi : i ≠ 0) {q c : Ambient m} {R : ℝ}
    (hc : (q, c, R) ∈ SupportFamily.family (imageG m) univ)
    (h1 : pole m 1 ∈ sphere c R) (h2 : pole m (-1) ∈ sphere c R) : phi m i q = 0 := by
  have p1 : pole m 1 ∈ imageG m ∩ sphere c R := ⟨(pole_contact m (s := 1) (by norm_num) 0).1, h1⟩
  have p2 : pole m (-1) ∈ imageG m ∩ sphere c R := ⟨(pole_contact m (s := -1) (by norm_num) 0).1, h2⟩
  have h0 : ((0 : Ambient m), c, R) ∈ SupportFamily.family (imageG m) univ := by
    refine ⟨mem_univ _, hc.2.1, hc.2.2.1, ?_⟩
    rw [mean_poles m]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ p1) (subset_convexHull ℝ _ p2)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t, ht, rfl, rfl⟩ := centres h0
  have sub : imageG m ∩ sphere (axis m t) (radius t) ⊆ (LinearMap.ker (phi m i).toLinearMap : Set _) :=
    fun p hp => axis_contacts_phi m hi ht hp
  have hq := convexHull_min sub (LinearMap.ker (phi m i).toLinearMap).convex hc.2.2.2
  exact hq

def v0 : Site 2 := EuclideanSpace.single 0 2 + EuclideanSpace.single 1 1

def sharedQuery (w : ℝ) : Ambient 1 :=
  WithLp.toLp 2 (MovingProfileGeometry.site (ContinuousLinearMap.id ℝ (Site 2)) 0 (w • v0), (0:ℝ))

theorem phi_shared (w : ℝ) : phi 1 1 (sharedQuery w) = w := by
  have h : coords 1 (sharedQuery w) = w • v0 :=
    MovingProfileCoordinates.param_site _ _ _
  simp [phi, h, v0, EuclideanSpace.single_apply]

theorem shared_reading_fails {w : ℝ} (hw : w ≠ 0) {c : Ambient 1} {R : ℝ}
    (hc : (sharedQuery w, c, R) ∈ SupportFamily.family (imageG 1) univ) :
    ¬ (pole 1 1 ∈ sphere c R ∧ pole 1 (-1) ∈ sphere c R) := by
  rintro ⟨h1, h2⟩
  have := both_poles_plane 1 (i := 1) (by decide) hc h1 h2
  rw [phi_shared] at this
  exact hw this

example (m : ℕ) (i : Fin (m+1)) (hi : i ≠ 0) (w : ℝ) : phi m i (w • point 0 (unit m)) = 0 := by
  rw [map_smul, phi_point]
  simp [unit, EuclideanSpace.single_apply, hi]

end Crossings.SoCG.ExampleGReadings
