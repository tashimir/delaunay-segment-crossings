-- Slicing a candidate-volume-simplex event by its displacement tuple and anchor.
import Crossings.VolumeDisplacements

noncomputable section

namespace Crossings.VolumeCandidate

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.VolumeDisplacements
open scoped Pointwise InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

theorem unique_center {i : Type*} (x : E) (z : i → E) (hs : Submodule.span ℝ (range z)=⊤)
    {c c' : E} (h : ∀ i, dist (x+z i) c = dist x c) (h' : ∀ i, dist (x+z i) c' = dist x c') :
    c = c' := by
  have f (i) (u : E) (H : dist (x+z i) u=dist x u) : 2*⟪x-u,z i⟫_ℝ + ‖z i‖^2=0 := by
    rw [dist_eq_norm,dist_eq_norm,show x+z i-u=x-u+z i by abel] at H
    linarith [norm_add_sq_real (x-u) (z i),congrArg (fun t:ℝ => t^2) H]
  let L := innerSL ℝ (c-c')
  have hker : Submodule.span ℝ (range z) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ⟪c-c',z i⟫_ℝ=0
    have hf := f i c (h i)
    have hg := f i c' (h' i)
    simp only [inner_sub_left] at *
    linarith
  rw [hs] at hker
  have hz : ⟪c-c',c-c'⟫_ℝ=0 := hker (Submodule.mem_top)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

def certified {k N : ℕ} (K S : Set E) (x : E) (z : Fin (k+1) → E) (ω : Fin N → E) : Prop :=
  Submodule.span ℝ (range z) = ⊤ ∧ x ∈ K ∧ (∀ i, x+z i ∈ K) ∧
    (∃ p ∈ facet z, x+p ∈ S) ∧
    ∃ c : E, (∀ i, dist (x+z i) c = dist x c) ∧ ω ∈ Occupancy.missed N (ball c (dist x c))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem longest {i : Type*} [Fintype i] [Nonempty i] (z : i → E) :
    ∃ t, ‖z‖=‖z t‖ := by
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ (fun t => ‖z t‖) Finset.univ_nonempty
  exact ⟨t,le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ht _ (Finset.mem_univ j))
    (norm_le_pi_norm z t)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_pos_of_span {k : ℕ} (hd : Module.finrank ℝ E = k+1) (z : Fin (k+1) → E)
    (span : Submodule.span ℝ (range z)=⊤) : 0 < ‖z‖ := by
  apply norm_pos_iff.mpr
  intro e
  have H : Submodule.span ℝ (range z) ≤ ⊥ := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩; simp [e])
  rw [span,top_le_iff] at H
  have rr := congrArg (fun W : Submodule ℝ E => Module.finrank ℝ W) H
  simp [hd] at rr

def voidCoefficient (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) (m : ℝ) :=
  m*((volume : Measure E).real (ball (0:E) 1)/8^(k+1))

theorem coefficient_pos (k : ℕ) {m : ℝ} (hm : 0 < m) : 0 < voidCoefficient E k m := by
  have h : 0 < (volume : Measure E).real (ball 0 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos (μ:=(volume : Measure E))
      (nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
  exact mul_pos hm (div_pos h (by positivity))

theorem fiber {k N : ℕ} (hd : Module.finrank ℝ E = k+1)
    {K S : Set E} (hK : IsClosed K) (conv : Convex ℝ K) (hS : S ⊆ K)
    {m b : ℝ} (hm : 0 ≤ m) (hb : 0 < b) (margin : ∀ y ∈ S, ∀ w ∈ frontier K, b ≤ dist w y)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (density : ∀ W ⊆ K, MeasurableSet W → m*volume.real W ≤ ν.real W)
    (x : E) (z : Fin (k+1) → E) {P : Set (Fin N → E)} (valid : ∀ ω ∈ P, certified K S x z ω) :
    (Occupancy.sampleLaw ν N).real P ≤ (S-facet z).indicator
      (fun _ => Real.exp (k+2:ℕ) * Real.exp
        (-(voidCoefficient E k m * ((N:ℝ)+(k+2:ℕ)) * ‖z‖ * (min ‖z‖ b)^k))) x := by
  classical
  rcases P.eq_empty_or_nonempty with he | ⟨ω,hω⟩
  · rw [he,measureReal_empty]; apply indicator_nonneg; intro _ _; positivity
  obtain ⟨span,hx,sites,⟨p,hp,hy⟩,c,eqc,_⟩ := valid ω hω
  have offset : x ∈ S-facet z := ⟨x+p,hy,p,hp,add_sub_cancel_right x p⟩
  rw [indicator_of_mem offset]
  let R := dist x c
  have sub : P ⊆ Occupancy.missed N (ball c R) := by
    intro ω' hw'
    obtain ⟨_,_,_,_,c',eq',avoid⟩ := valid ω' hw'
    change ω' ∈ Occupancy.missed N (ball c (dist x c))
    rwa [unique_center x z span eqc eq']
  have hz := norm_pos_of_span hd z span
  obtain ⟨i,hi⟩ := longest z
  have vertex (j) : x+z j ∈ closedBall c R := mem_closedBall.mpr (eqc j).le
  have support : facet z ⊆ (fun p => x+p) ⁻¹' closedBall c R := by
    have cot : Convex ℝ ((fun p => x+p) ⁻¹' closedBall c R) := by
      intro u hu v hv a b ha hb hab
      change x+(a • u+b • v) ∈ closedBall c R
      rw [show x+(a • u+b • v)=a • (x+u)+b • (x+v) by
        rw [show a=1-b by linarith]; module]
      exact convex_closedBall c R hu hv ha hb hab
    apply convexHull_min _ cot
    exact insert_subset (by change x+0 ∈ closedBall c R; simp [mem_closedBall,R])
      (by rintro _ ⟨j,rfl⟩; exact vertex _)
  have hdist : ‖z‖ ≤ dist x (x+z i) := by rw [hi,dist_comm,dist_eq_norm]; simp
  have mass := VolumeVoid.crossing_mass volume hd hK conv c (x+p) x (x+z i) hz hb
    (hS hy) (support hp) ⟨hx,mem_closedBall.mpr le_rfl⟩ ⟨sites i,vertex i⟩ hdist (margin _ hy)
  let q := voidCoefficient E k m * ‖z‖ * (min ‖z‖ b)^k
  have hq : q ≤ ν.real (ball c R) := calc
    _ ≤ m*volume.real (K ∩ ball c R) := (show q = m*(_ * ‖z‖ * (min ‖z‖ b)^k) by dsimp [q,voidCoefficient]; ring).le.trans
      (mul_le_mul_of_nonneg_left mass hm)
    _ ≤ _ := (density _ inter_subset_left (hK.measurableSet.inter measurableSet_ball)).trans (measureReal_mono inter_subset_right)
  have one : q ≤ 1 := hq.trans (by simp)
  apply (measureReal_mono sub).trans ((Occupancy.miss_probability_le ν N measurableSet_ball hq).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ ((k+2:ℕ):ℝ))
  dsimp only [q] at h
  linarith

end Crossings.VolumeCandidate
