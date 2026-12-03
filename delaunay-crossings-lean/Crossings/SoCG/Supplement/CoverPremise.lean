-- Covering the sample hull with simplices of an empty circumball.
import Crossings.SoCG.Supplement.Base

noncomputable section

open Set Metric Filter MeasureTheory Real
open Crossings Crossings.SoCG
open Crossings.CircleGeometry (Space)
open scoped Topology ContDiff

namespace Crossings.SoCG.CoverPremise

def emptyRule (V : Set Space) : RegularTheorem.Selection V 3 where
  cells _ _ := ∅
  index _ _ := ∅
  decision := by intro n I; simp
  encodes := by intro n x _ s; simp
  distinct := by intro n x _; simp
  emptySpheres := by intro n x _ s hs; simp at hs
  size := by intro n x _ v hv; simp at hv

theorem emptyRule_expected (V : Set Space) (μ : Measure Space) (n : ℕ) (a b : Space) :
    RegularTheorem.expected (emptyRule V) μ n a b = 0 := by
  simp [RegularTheorem.expected, emptyRule, SegmentCount.hits]

theorem F1_premise_not_vacuous {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/3) :
    ∃ L : SmoothCircleLength.Loop,
      ¬ (∀ᶠ n : ℕ in atTop, ∀ᵐ y ∂Occupancy.sampleLaw L.sampling n,
        (interior (convexHull ℝ (range y))).Nonempty →
        ∀ q ∈ convexHull ℝ (range y), ∃ T ∈ (emptyRule L.Γ).cells n y,
          q ∈ WindowWalk.simplex T) := by
  obtain ⟨L, -, -, -, -, -, -, -, -, cm, cp, ρ, hρ, -, -, -, c, hc, -, -, -, -, -, rule, -⟩ :=
    theorem_F_1 hε hε'
  refine ⟨L, fun prem => ?_⟩
  have h := rule (emptyRule L.Γ) prem cm (mem_ball_self hρ) cp (mem_ball_self hρ)
  simp only [emptyRule_expected, zero_div, EReal.coe_zero, liminf_const] at h
  exact absurd (EReal.coe_le_coe_iff.mp (by simpa using h)) (not_le.mpr hc)

end Crossings.SoCG.CoverPremise
