-- Coherent triangulations for the weighted axial construction.
import Crossings.SoCG.CoherentApplication
import Crossings.SoCG.PROD

noncomputable section
namespace Crossings.SoCG.CoherentWeighted
open Set Function MeasureTheory SupportSlopes SliceWalkUpper SliceWalkLower MeasurableSimplices SegmentCount
open CoherentMeasurable
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n d : ℕ}

def base (H : E → ℝ) (x : Fin n → E) (i : Fin n) := H (x i)

omit [MeasurableSpace E] [BorelSpace E] in
theorem existsGood (H : E → ℝ) (hd : Module.finrank ℝ E=d) (x : Fin n → E) :
    ∃ k, Weighted.Good (base H) d k x := by
  obtain ⟨k,hk⟩ := CoherentTie.exists_reciprocal x (base H x) d hd
  refine ⟨k,fun I size ind low => hk I size ?_ low⟩
  rw [← CoherentApplication.indexed_span]
  exact ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa [hd] using size)

abbrev indices (H : E → ℝ) (hd : Module.finrank ℝ E=d) (x : Fin n → E) :=
  Weighted.members (base H) d (existsGood H hd) x

abbrev score (H : E → ℝ) (hd : Module.finrank ℝ E=d) (x : Fin n → E) :=
  Weighted.weights (base H) (Weighted.first (base H) d (existsGood H hd) x) x

omit [MeasurableSpace E] [BorelSpace E] in
theorem stable (H : E → ℝ) {hd : Module.finrank ℝ E=d} {x : Fin n → E} {I : Finset (Fin n)}
    (hi : I ∈ indices H hd x) :
    Lower x (base H x) I ∧ ∀ j ∉ I, ¬Lower x (score H hd x) (insert j I) := by
  obtain ⟨size,ind,low⟩ := (Weighted.members_iff _ _ _ _ _).mp hi
  exact Weighted.first_spec _ _ (existsGood H hd) x I size ind low

def rule (V : Set E) (H H' : E → ℝ) (cont : Continuous H') (agree : ∀ p ∈ V,H' p=H p)
    (hd : Module.finrank ℝ E=d) : Selection V H d where
  cells _ ω := indices H' hd (points ω)
  decision n I := by
    have cb : Continuous (base H' : (Fin n → E) → Fin n → ℝ) :=
      continuous_pi fun i => cont.comp (continuous_apply i)
    have mp : Measurable (points (V:=V) (n:=n)) :=
      Measurable.of_eval fun j => measurable_subtype_coe.comp (measurable_pi_apply j)
    exact mp (Weighted.members_measurable _ cb _ _ I)
  size n ω I hi := ((Weighted.members_iff _ _ _ _ _).mp hi).1
  lower := by
    intro n ω I hi
    obtain ⟨g,le,eq⟩ := lower_iff.mp (stable H' hi).1
    let p : Plane E := ⟨g.1,g.2⟩
    refine ⟨p,?_,?_⟩
    · rintro _ ⟨j,rfl⟩
      exact (le j).trans_eq (agree _ (ω j).property)
    · intro j hj
      exact ⟨mem_range_self _,(eq j hj).trans (agree _ (ω j).property)⟩

theorem covers (V : Set E) (H H' : E → ℝ) (cont : Continuous H') (agree : ∀ p ∈ V,H' p=H p)
    (hd : Module.finrank ℝ E=d) (n : ℕ) : CoversHull (rule V H H' cont agree hd) n := by
  intro ω q hq
  obtain ⟨I,sz,ind,low,hit⟩ := CoherentApplication.covers_interior_all (points ω) (score H' hd (points ω)) hd hq
  have sel := (Weighted.members_iff (base H') d (existsGood H' hd) (points ω) I).2 ⟨sz,ind,low⟩
  have solid := CoherentApplication.solid_of_independent (x:=points ω) (I:=I) hd sz ind
  have eq : region ω I = convexHull ℝ (points ω '' (I:Set (Fin n))) := by
    simp only [region,WindowWalk.simplex,sampledVertices,Finset.coe_image]
  exact ⟨I,sel,eq.symm ▸ (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr solid),eq.symm ▸ hit⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem compatible (H : E → ℝ) (hd : Module.finrank ℝ E=d) (x : Fin n → E)
    {I J : Finset (Fin n)} (hi : I∈indices H hd x) (hj : J∈indices H hd x) (ne : I≠J) :
    CoherentFaces.region x (I:Set (Fin n)) ∩ CoherentFaces.region x J =
       CoherentFaces.region x ((I∩J:Finset _):Set _) ∧
    IsExtreme ℝ (CoherentFaces.region x I) (CoherentFaces.region x ((I∩J:Finset _):Set _)) ∧
    IsExtreme ℝ (CoherentFaces.region x J) (CoherentFaces.region x ((I∩J:Finset _):Set _)) ∧
    Disjoint (interior (CoherentFaces.region x I)) (interior (CoherentFaces.region x J)) := by
  classical
  have mem {A : Finset (Fin n)} (p : A∈({I,J}:Finset _)) : A ∈ indices H hd x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at p
    rcases p with rfl|rfl <;> assumption
  exact CoherentFaces.compatible_pair_of_no_lower ne (fun A h => (stable H (mem h)).2)
    (fun A h => ((Weighted.members_iff _ _ _ _ _).mp (mem h)).2.2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem extend_interval {V : Set E} (axis : E → ℝ) (aCont : Continuous axis)
    {l r : ℝ} (lr : l ≤ r) (levels : ∀ p ∈ V, axis p ∈ Icc l r) {h : ℝ → ℝ}
    (cont : ContinuousOn h (Icc l r)) : ∃ H : E → ℝ, Continuous H ∧ ∀ p ∈ V, H p = h (axis p) := by
  let clip (p : E) := min (max l (axis p)) r
  have lives (p : E) : clip p ∈ Icc l r := ⟨le_min (le_max_left _ _) lr,min_le_right _ _⟩
  have cc : Continuous clip := (continuous_const.max aCont).min continuous_const
  let f (p : E) : Icc l r := ⟨clip p,lives p⟩
  refine ⟨fun p => h (clip p),cont.domRestrict.comp (cc.subtype_mk lives),?_⟩
  intro p hp
  simp [clip,max_eq_right (levels p hp).1,min_eq_left (levels p hp).2]

theorem interval_selection (V : Set E) (axis : E → ℝ) (aCont : Continuous axis)
    {l r : ℝ} (lr : l ≤ r) (levels : ∀ p ∈ V, axis p ∈ Icc l r) {h : ℝ → ℝ}
    (cont : ContinuousOn h (Icc l r)) (hd : Module.finrank ℝ E = d) :
    ∃ R : Selection V (h ∘ axis) d, (∀ n, CoversHull R n) ∧
      (∀ n (ω : Fin n → V), (interior (convexHull ℝ (range (points ω)))).Nonempty →
        ∀ q ∈ convexHull ℝ (range (points ω)), ∃ I ∈ R.cells n ω, q ∈ region ω I) ∧
      (∀ n (ω : Fin n → V) I, I ∈ R.cells n ω →
        AffineIndependent ℝ (fun i : I => points ω i)) ∧
      ∀ n (ω : Fin n → V), ∀ I ∈ R.cells n ω, ∀ J ∈ R.cells n ω, I ≠ J →
        region ω I ∩ region ω J = region ω (I ∩ J) ∧
        IsExtreme ℝ (region ω I) (region ω (I ∩ J)) ∧
        IsExtreme ℝ (region ω J) (region ω (I ∩ J)) ∧
        Disjoint (interior (region ω I)) (interior (region ω J)) := by
  obtain ⟨H, hc, ha⟩ := extend_interval axis aCont lr levels cont
  refine ⟨rule V (h ∘ axis) H hc ha hd, covers V (h ∘ axis) H hc ha hd, ?_, ?_, ?_⟩
  · intro n ω full q hq
    obtain ⟨I,hi,hit⟩ := CoherentApplication.covers_hull_all (points ω) (score H hd (points ω))
      hd full (indices H hd (points ω)) (fun I sz ind lw =>
        (Weighted.members_iff _ _ _ _ _).2 ⟨sz,ind,lw⟩) q hq
    exact ⟨I,hi,by simpa only [region,WindowWalk.simplex,sampledVertices,Finset.coe_image] using hit⟩
  · intro n ω I hi
    exact ((Weighted.members_iff _ _ _ _ _).1 hi).2.1
  · intro n ω I hi J hj ne
    simpa only [region,WindowWalk.simplex,sampledVertices,Finset.coe_image,
      CoherentFaces.region] using compatible H hd (points ω) hi hj ne

end Crossings.SoCG.CoherentWeighted
