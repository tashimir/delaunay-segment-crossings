-- Crossings near a change of contacts on the model surface.
import Crossings.SoCG.InterfaceModel
import Crossings.SoCG.InterfaceTransport
import Crossings.SoCG.InterfaceExampleOrdinary
import Crossings.SoCG.InterfaceExampleFacts

noncomputable section
namespace Crossings.SoCG.InterfaceApplication
open Set Metric RegularManifold Secant InterfaceExample
open MeasureTheory RegularTheorem SamplingLaw
private def extra (m : ℕ) (s : ℝ) (hs : s=1 ∨ s= -1) : imageG m :=
  ⟨point 0 (s • unit m), ⟨0,_,by rcases hs with rfl|rfl <;> simp [unit_norm],rfl⟩⟩

private def endpoint (m : ℕ) (s : ℝ) (hs : s=1 ∨ s= -1) :
    InterfaceTransport.End (atlas m) (baseFin m) where
  c := axis m (2*s)
  r := radius (2*s)
  nonneg := Real.sqrt_nonneg _
  empty := (empty_iff _).2 (by rcases hs with rfl|rfl <;> norm_num)
  p := extra m s hs
  extra := extra_not_pole m s
  contacts := by rw [base_coe]; exact end_contacts m hs
  ordinary := all_ordinary (atlas m) ((supporting_axis_iff m (2*s)).2
    (by rcases hs with rfl|rfl <;> norm_num))

theorem example_window (m : ℕ) : InterfaceTheorem.CommonLocalWindow (model m) 0 (m+1) := by
  have hr : Module.finrank ℝ (RegularContacts.contactSpan (tangent (imageG m))
      (baseFin m : Set (Ambient m))) = 2*((m+1)+1)-1 :=
    (rank_poles m).trans (congrArg (fun n : ℕ => n-1) (InterfaceGraphAtlas.ambient_dimension m))
  let l := endpoint m (-1) (Or.inr rfl)
  let r := endpoint m 1 (Or.inl rfl)
  have ce : l.c ≠ r.c := by
    intro eq
    have bad := congrArg (fun y : Ambient m => y.ofLp.2) eq
    change (2:ℝ)*(-1) = 2*1 at bad
    norm_num at bad
  have ex : l.p ≠ r.p := by
    intro eq
    have bad := congrArg (fun p : imageG m => (p:Ambient m).ofLp.2) eq
    change ((-1:ℝ) • unit m) 0 * ‖(-1:ℝ) • unit m‖^2 =
      ((1:ℝ) • unit m) 0 * ‖(1:ℝ) • unit m‖^2 at bad
    norm_num [unit_coord,unit_norm] at bad
  simpa only [model,map_zero] using InterfaceTransport.common_window
    (r:=1) (InterfaceGraphAtlas.coordinates m) (atlas m) (compact m) (Nat.succ_pos m)
    (by omega) 0 (baseFin m) (minimal_poles m) (card_poles m) hr l r ce ex

theorem example_segment_bound (m : ℕ) :
    ∃ r > (0:ℝ), closedBall 0 r ⊆ interior (convexHull ℝ (model m)) ∧
      ∀ l u : ℝ, 0 < l → 0 < u → ∃ C > (0:ℝ), ∃ N : ℕ,
        ∀ (rule : Selection (model m) (2*((m+1)+1))) (μ : Measure (Site (2*((m+1)+1))))
          [IsProbabilityMeasure μ], OnSupport (model m) (m+1) μ l u →
          ∀ n ≥ N, ∀ a b, segment ℝ a b ⊆ closedBall 0 r →
            expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/((m+1:ℕ):ℝ))) :=
  InterfaceTransport.walk_from_window (model_compact m) (example_window m)

end Crossings.SoCG.InterfaceApplication
