-- Compact-segment inference for the moving-contact models.
import Crossings.MovingProfileRegular
import Crossings.MovingProfileAtlas
import Crossings.RegularTheorem
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section
namespace Crossings.MovingProfileSeries
open Real Set Metric MeasureTheory MovingProfilePower MovingProfileGeometry MovingProfileExamples
open RegularManifold RegularTheorem SamplingLaw
open Secant (Site)
variable {δ : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "U" => Site δ

def Q (w : U) : Set (Space U Z) :=
  (fun t : ℝ => t • query (Z:=Z) w) '' Icc (-(√5/16)) (√5/16)

omit [FiniteDimensional ℝ Z] in
theorem Q_segment (w : U) : Q (Z:=Z) w =
    segment ℝ (-(√5/16) • query (Z:=Z) w) ((√5/16) • query (Z:=Z) w) := by
  let L := (ContinuousLinearMap.toSpanSingleton ℝ (query (Z:=Z) w)).toLinearMap
  have ord : -(√5/16)≤√5/16 := by linarith [Real.sqrt_nonneg 5]
  change L '' Icc _ _=_
  rw [←segment_eq_Icc ord]
  exact image_segment ℝ L.toAffineMap _ _

omit [FiniteDimensional ℝ Z] in
theorem smul_query (w : U) (t : ℝ) : t • query (Z:=Z) w=query (t • w) := by
  change block (t*0) (t • ((2:ℝ) • w)) (t • (0:Z))=block 0 ((2:ℝ) • t • w) 0
  simp [smul_smul,mul_comm]

variable [MeasurableSpace Z] [BorelSpace Z]

def Rate (k : ℝ) (P : U →L[ℝ] Z) (w : U) : Prop :=
  ∀ m M : ℝ, 0<m → 0<M → ∃ C>0, ∃ N : ℕ, ∀ rule : Selection (surface k P) (Module.finrank ℝ (Space U Z)),
    ∀ (μ : Measure (Space U Z)) [IsProbabilityMeasure μ], OnSupport (surface k P) δ μ m M →
      ∀ n ≥ N, ∀ a b : Space U Z, segment ℝ a b ⊆ Q w →
      expected rule μ n a b ≤ C*(1+dist a b*(n:ℝ)^(1/(δ:ℝ)))

theorem from_regular (k : ℝ) (k0 : 0≤k) (P : U →L[ℝ] Z) (w : U) (dim : 0<δ)
    (all : ∀ t : ℝ, |t|≤√5/16 → query (t • w)∈regular (MovingProfileAtlas.atlas k k0 P)) :
    Q (Z:=Z) w ⊆ regular (MovingProfileAtlas.atlas k k0 P) ∧ Rate k P w := by
  have non : Nonempty (surface k P) := ⟨⟨site P 1 0,1,0,by simp [level],rfl⟩⟩
  have inc : Q (Z:=Z) w ⊆ regular (MovingProfileAtlas.atlas k k0 P) := by
    rintro _ ⟨t,ht,rfl⟩
    change t • query w ∈ _
    rw [smul_query]; exact all t (abs_le.mpr ht)
  refine ⟨inc,?_⟩
  intro m M hm hM
  have comp : IsCompact (Q (Z:=Z) w) := isCompact_Icc.image (continuous_id.smul continuous_const)
  have d : 0<Module.finrank ℝ U := by simpa [Secant.Site] using dim
  simpa only [Secant.Site,finrank_euclideanSpace_fin] using
    RegularTheorem.compact_estimate (MovingProfileAtlas.atlas k k0 P) (MovingProfileAtlas.compact k k0 P)
      d comp inc hm hM

end Crossings.MovingProfileSeries
