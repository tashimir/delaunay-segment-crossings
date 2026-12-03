-- The axial crossing rate on a fixed query segment and the exceptional ordered endpoint pairs having exactly equal axial coordinates.
import Crossings.AnalyticHyperplaneManifold
import Crossings.SliceWalkLower
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section

namespace Crossings.ProductWalkLaw

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.Secant Crossings.SliceWindowTheorem
open Crossings.SliceWalkUpper Crossings.SliceWalkLower Crossings.SegmentCount Crossings.Occupancy
open Crossings.ChartMass Crossings.RegularManifold Crossings.AnalyticHyperplaneManifold
open scoped ENNReal InnerProductSpace Topology

def cost {d : ℕ} {V : Set (Site (d+1))} (k : ℕ)
    (rule : Selection V (fun p => ‖p‖^2) (d+1)) (n : ℕ) (u v : Site (d+1)) : ℝ :=
  ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ u v)).card:ℝ)
    ∂sampleLaw (normalizedIntrinsic V k) n

def Law {d : ℕ} (k : ℕ) (V : Set (Site (d+1))) : Prop :=
  IsProbabilityMeasure (normalizedIntrinsic V k) ∧ ∀ u v : Site (d+1),
    segment ℝ u v ⊆ interior (convexHull ℝ V) →
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ,
    ∀ (rule : Selection V (fun p => ‖p‖^2) (d+1)) (n : ℕ), N≤n → CoversHull rule n →
      c*(1+(n:ℝ)*|axis v-axis u|) ≤ cost k rule n u v ∧
      cost k rule n u v ≤ C*(1+(n:ℝ)*|axis v-axis u|)

private def changeHeight {d : ℕ} {V : Set (Site (d+1))} {f g : Site (d+1) → ℝ}
    (agree : EqOn f g V) (rule : Selection V f (d+1)) : Selection V g (d+1) where
  cells := rule.cells
  decision := rule.decision
  size := rule.size
  lower n ω F h := by
    obtain ⟨plane,support,eqn⟩ := rule.lower _ _ _ h
    refine ⟨plane,?_,?_⟩
    · rintro _ ⟨i,rfl⟩; exact (support _ (mem_range_self i)).trans_eq (agree (ω i).property)
    · intro i hi
      exact ⟨mem_range_self i,((eqn i hi).2).trans (agree (ω i).property)⟩

theorem interior_axis {d : ℕ} {V : Set (Site (d+1))} {l r : ℝ}
    (bounds : ∀ p∈V, axis p ∈ Icc l r) :
    axis '' interior (convexHull ℝ V) ⊆ Ioo l r := by
  let A := axis (d:=d)
  have all : convexHull ℝ V ⊆ A ⁻¹' Icc l r := convexHull_min (fun p hp => bounds p hp)
    ((convex_Icc l r).linear_preimage A.toLinearMap)
  have onto : Function.Surjective A := fun t => ⟨PiLp.single 2 0 t,by simp [A,axis]⟩
  have op := A.isOpenMap onto (interior (convexHull ℝ V)) isOpen_interior
  have range : A '' interior (convexHull ℝ V) ⊆ Icc l r := by
    rintro _ ⟨x,h,rfl⟩; exact all (interior_subset h)
  simpa only [interior_Icc] using op.subset_interior_iff.mpr range

theorem normalized_prob {d k : ℕ} {V : Set (Site (d+1))} {ι : Type*}
    [Nonempty V] (atlas : EmbeddedAtlas (Site k) V ι) (compact : IsCompact V) :
    IsProbabilityMeasure (normalizedIntrinsic V k) := by
  let _ : CompactSpace V := isCompact_iff_compactSpace.mp compact
  obtain ⟨cc,cover⟩ := embedded_chart_cover (E:=Site k) (V:=V) (by
    intro p
    obtain ⟨i,hi⟩ := atlas.cover p
    have src := (atlas.chart i).map_target hi
    exact ⟨atlas.chart i,hi,((atlas.smooth i).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
      ((atlas.chart i).open_source.mem_nhds src),atlas.immersion i _ src⟩)
  obtain ⟨pos,fin⟩ := total_mass_pos_finite cc (fun p => ⟨p,cover p⟩)
  apply normalizedIntrinsic_probability
  · simpa only [Site,finrank_euclideanSpace_fin] using pos
  · simpa only [Site,finrank_euclideanSpace_fin] using fin

theorem of_geometry {d j : ℕ} {V : Set (Site (d+1))} {ι : Type*} [Nonempty V] [PreconnectedSpace V]
    (atlas : EmbeddedAtlas (Site (j+1)) V ι) (analytic : AnalyticCharts (Site (j+1)) V)
    (compact : IsCompact V) (full : affineSpan ℝ V=⊤) {l r : ℝ}
    (rangeV : ∀ p∈V, axis p∈Icc l r)
    (submersion : ∀ p:V, axis (p:Site (d+1))∈ Ioo l r → ∃ w∈tangent V (p:Site (d+1)), axis w≠0)
    (fills : ∀ t∈Ioo l r, convexHull ℝ V ∩ {p | axis p=t}=convexHull ℝ {p∈V | axis p=t})
    (h : ℝ→ℝ) (regular : ContDiffOn ℝ 2 h (Icc l r)) {m M : ℝ} (hm : 0<m)
    (curvature : ∀ t∈Ioo l r, m ≤ iteratedDeriv 2 h t ∧ iteratedDeriv 2 h t≤M)
    (height : ∀ p∈V, ‖p‖^2=h (axis p)) : Law (j+1) V := by
  let μ := normalizedIntrinsic V (j+1)
  have hprob := normalized_prob atlas compact
  refine ⟨hprob,?_⟩
  intro u v contained
  let Q := segment ℝ u v
  have qlevels : axis '' Q ⊆ Ioo l r := (image_mono contained).trans (interior_axis rangeV)
  have segCompact : IsCompact (segment ℝ u v) := by
    rw [segment_eq_image ℝ]; apply isCompact_Icc.image; fun_prop
  obtain ⟨c,hc,C,hC,N,bound⟩ := axial_walk atlas compact segCompact (M:=M)
    contained rangeV submersion fills isOpen_Ioo qlevels Subset.rfl hm
      (show (0:ℝ)<1 from zero_lt_one) (show (0:ℝ)<1 from zero_lt_one)
  refine ⟨c,hc,C,hC,N,?_⟩
  intro rule n hn cover
  have ac : μ ≪ μH[((j+1:ℕ):ℝ)] := Measure.smul_absolutelyContinuous
  have hyp := hyperplanes analytic full μ (by simpa only [Site,finrank_euclideanSpace_fin] using ac)
  apply @bound h regular curvature μ hprob _ hyp (changeHeight (g:=fun x => h (axis x)) height rule)
    n hn cover u v Subset.rfl
  intro A _ _
  simp only [one_mul,μ,normalizedIntrinsic_real,le_refl,and_self]

theorem equal_axis {d k : ℕ} {V : Set (Site (d+1))} (law : Law k V) (u v : Site (d+1))
    (inside : segment ℝ u v ⊆ interior (convexHull ℝ V)) (same : axis v=axis u) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (fun p => ‖p‖^2) (d+1)) (n:ℕ),
      N≤n → CoversHull rule n → cost k rule n u v ≤ C := by
  obtain ⟨_,_,C,hC,N,bounds⟩ := law.2 u v inside
  exact ⟨C,hC,N,fun rule n hn cov => by simpa [same] using (bounds rule n hn cov).2⟩

theorem different_axis {d k : ℕ} {V : Set (Site (d+1))} (law : Law k V) (u v : Site (d+1))
    (inside : segment ℝ u v ⊆ interior (convexHull ℝ V)) (different : axis v≠axis u) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ (rule : Selection V (fun p => ‖p‖^2) (d+1)) (n:ℕ),
      N≤n → CoversHull rule n → c*n ≤ cost k rule n u v ∧ cost k rule n u v ≤ C*n := by
  obtain ⟨c,hc,C,hC,N,bounds⟩ := law.2 u v inside
  let t := |axis v-axis u|
  have ht : 0<t := abs_pos.mpr (sub_ne_zero.mpr different)
  refine ⟨c*t,mul_pos hc ht,C*(1+t),by positivity,max 1 N,?_⟩
  intro rule n hn covered
  obtain ⟨low,up⟩ := bounds rule n ((le_max_right ..).trans hn) covered
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (le_max_left 1 N).trans hn
  change c*(1+n*t) ≤ _ at low
  change _ ≤ C*(1+n*t) at up
  constructor <;> nlinarith

end Crossings.ProductWalkLaw
