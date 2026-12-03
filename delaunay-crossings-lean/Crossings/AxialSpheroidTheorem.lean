-- The prolate spheroid with surface-area sampling, in physical coordinates.
import Crossings.AxialSpheroidWalk
import Crossings.SpheroidDensity
import Crossings.SliceSphereMass

noncomputable section

namespace Crossings.AxialSpheroidTheorem

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.Secant Crossings.AxialSpheroid
open Crossings.SliceWalkUpper Crossings.SliceWalkLower Crossings.SegmentCount Crossings.Occupancy
open Crossings.AxialSpheroidCoverage Crossings.AxialSpheroidWalk
open scoped InnerProductSpace ENNReal Pointwise

def quadratic {k : ℕ} (R a : ℝ) (p : Site (k+1)) : ℝ :=
  (p 0/R)^2 + ∑ i : Fin k, (p i.succ/a)^2

private lemma inv_norm {k : ℕ} {R a : ℝ} (hR : 0<R) (ha : 0<a) (p : Site (k+1)) :
    ‖(stretch k R a hR ha).symm p‖^2 = quadratic R a p := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  change (p 0/(if (0:Fin (k+1))=0 then R else a))^2 +
    (∑ i : Fin k, (p i.succ / (if i.succ = 0 then R else a))^2) = _
  simp [quadratic]

theorem physical_shell {k : ℕ} {R a : ℝ} (hR : 0<R) (ha : 0<a) :
    stretch k R a hR ha '' unit k = {p | quadratic R a p=1} := by
  let T := stretch k R a hR ha
  ext p
  have mem : p ∈ T '' unit k ↔ ‖T.symm p‖=1 := by
    constructor
    · rintro ⟨x,hx,rfl⟩; simpa [unit] using hx
    · intro h; exact ⟨T.symm p,by simpa [unit] using h,T.apply_symm_apply p⟩
  rw [mem]
  change ‖T.symm p‖=1 ↔ quadratic R a p=1
  rw [←inv_norm hR ha p]
  change ‖T.symm p‖=1 ↔ ‖T.symm p‖^2=1
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [norm_nonneg (T.symm p)]

theorem physical_solid {k : ℕ} {R a κ : ℝ} (hR : 0<R) (ha : 0<a) (hκ : 0≤κ) :
    stretch k R a hR ha '' closedBall 0 κ = {p | quadratic R a p≤κ^2} := by
  let T := stretch k R a hR ha
  ext p
  have mem : p ∈ T '' closedBall 0 κ ↔ ‖T.symm p‖≤κ := by
    constructor
    · rintro ⟨x,hx,rfl⟩; simpa using hx
    · intro h; exact ⟨T.symm p,by simpa using h,T.apply_symm_apply p⟩
  rw [mem]
  change ‖T.symm p‖≤κ ↔ quadratic R a p≤κ^2
  rw [←inv_norm hR ha p]
  exact (sq_le_sq₀ (norm_nonneg _) hκ).symm

theorem center_dilation {k : ℕ} {R a κ : ℝ} (hR : 0<R) (ha : 0<a) (hκ : 0≤κ) :
    κ • {p : Site (k+1) | quadratic R a p≤1} = {p | quadratic R a p≤κ^2} := by
  let T := stretch k R a hR ha
  have solid1 := physical_solid (k:=k) hR ha zero_le_one
  rw [one_pow] at solid1
  rw [←solid1,←physical_solid (k:=k) hR ha hκ]
  have ball : κ • closedBall (0:Site (k+1)) 1=closedBall 0 κ := by
    rw [smul_unitClosedBall,Real.norm_of_nonneg hκ]
  rw [←ball]
  ext p
  change p ∈ κ • (T '' closedBall 0 1) ↔ p ∈ T '' (κ • closedBall 0 1)
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨κ • x,⟨x,hx,rfl⟩,T.map_smul κ x⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨T x,⟨x,hx,rfl⟩,(T.map_smul κ x).symm⟩

theorem corollary_4_3 (k : ℕ) {κ : ℝ} (hκ : 0<κ) (hκ1 : κ<1) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (a R : ℝ) (ha : 0<a) (elong : a<R),
      let T := stretch (k+1) R a (ha.trans elong) ha
      let V := unit (k+1)
      let μ := ChartMass.normalizedIntrinsic (T '' V) (k+1)
      IsProbabilityMeasure μ ∧
      ∀ (rule : Selection (T '' V) (fun p => ‖p‖^2) ((k+1)+1)) (n : ℕ), N≤n → CoversHull rule n →
      ∀ u v : Site ((k+1)+1), (∀ p∈segment ℝ u v, quadratic R a p≤κ^2) →
      let cost := ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ u v)).card:ℝ)
          ∂sampleLaw μ n
      c*(1+(n:ℝ)*(|v 0-u 0|/R)) ≤ cost ∧ cost ≤ C*(1+(n:ℝ)*(|v 0-u 0|/R)) := by
  let η := (κ+1)/2
  have epos : 0<η := by dsimp [η]; linarith
  have egap : κ<η := by dsimp [η]; linarith
  have eone : η<1 := by dsimp [η]; linarith
  have bpos := (SliceSphereMass.equator (k+1) (Nat.succ_pos _) epos).2.1
  obtain ⟨lo,hlo,hi,hhi,den⟩ := SpheroidDensity.uniform_on_strip (Nat.succ_pos k) epos.le eone
    (SliceSphereMass.total (k+1)).2 ((ENNReal.toReal_pos_iff.mp bpos).1)
  obtain ⟨c,hc,C,hC,N,bound⟩ := walk_of_strip k hκ egap eone hlo hhi
  refine ⟨c,hc,C,hC,N,?_⟩
  intro a R ha elong T V μ
  obtain ⟨prob,bounds⟩ := den ha elong.le
  have ac : μ ≪ μH[((k+1:ℕ):ℝ)] := Measure.smul_absolutelyContinuous
  have law : BandLaw (k+1) η lo hi (pulledLaw T V μ) := by
    intro S hm h
    exact bounds S hm (fun p hp => (abs_lt.mpr (h p hp)).le)
  refine ⟨prob,?_⟩
  intro rule n hn hull u v incl
  have incl' : segment ℝ u v ⊆ T '' closedBall 0 κ := by
    rw [physical_solid (ha.trans elong) ha hκ.le]
    exact incl
  exact @bound a R ha elong μ prob ac law rule n hn hull u v incl'

end Crossings.AxialSpheroidTheorem
