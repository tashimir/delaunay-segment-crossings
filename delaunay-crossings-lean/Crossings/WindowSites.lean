-- Used in window estimates for regular contacts.
import Crossings.WindowLemma

open MeasureTheory Set
open scoped Classical

namespace Crossings.Occupancy

noncomputable def siteIndex {X : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → X) (p : X) : Fin n :=
  if h : ∃ i, x i = p then Classical.choose h else ⟨0, hn⟩

theorem siteIndex_represents {X : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → X) {p : X}
    (hp : p ∈ range x) : x (siteIndex hn x p) = p := by
  change ∃ i, x i = p at hp
  simp only [siteIndex, dite_eq_left hp]
  exact Classical.choose_spec hp

theorem decode_vertices {X : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → X) (s : Finset X)
    (h : ∀ p ∈ s, p ∈ range x) : (s.image (siteIndex hn x)).image x = s := by
  ext p
  constructor
  · intro hp
    obtain ⟨_, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
    simpa [siteIndex_represents hn x (h q hq)] using hq
  · intro hp
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hp, siteIndex_represents hn x (h p hp)⟩

noncomputable def encodeCells {X : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → X)
    (cells : Finset (Finset X)) : Finset (Finset (Fin n)) :=
  cells.image (fun c => c.image (siteIndex hn x))

theorem encodeCells_card {X : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → X)
    (cells : Finset (Finset X)) (hsites : ∀ c ∈ cells, ∀ p ∈ c, p ∈ range x) :
    (encodeCells hn x cells).card = cells.card := by
  apply Finset.card_image_of_injOn
  intro s hs t ht heq
  have hd := congrArg (fun (a : Finset (Fin n)) => a.image x) heq
  simpa [decode_vertices hn x s (hsites s hs), decode_vertices hn x t (hsites t ht)] using hd

def SitePatches {X : Type*} [MeasurableSpace X] (μ : Measure X) {n : ℕ}
    (cells : (Fin n → X) → Finset (Finset X)) (a A v₀ : ℝ) (J : ℕ) : Prop :=
  ∀ v : ℝ, 1 / (n:ℝ) ≤ v → v ≤ v₀ →
    ∃ j ≤ J, ∃ (P : Fin j → Set X) (R : Set X),
      (∀ i, MeasurableSet (P i) ∧ a*v ≤ μ.real (P i)) ∧ MeasurableSet R ∧
      μ.real R ≤ A*v ∧ ∀ x, (∀ i, x ∉ missed n (P i)) →
        ∀ c ∈ cells x, ∀ p ∈ c, p ∈ R

theorem window_count_sites_moment (d J : ℕ) {a A v₀ p : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hv : 0 < v₀) (hp : 0 ≤ p) :
    ∃ C : ℝ, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (n : ℕ), 0 < n → ∀ (cells : (Fin n → X) → Finset (Finset X)),
      (∀ x, ∀ c ∈ cells x, c.card = d+1 ∧ ∀ p ∈ c, p ∈ range x) →
      Measurable (fun x => ((cells x).card : ℝ)) →
      SitePatches μ cells a A v₀ J →
      Integrable (fun x => ((cells x).card : ℝ)^p) (sampleLaw μ n) ∧
      (∫ x, ((cells x).card : ℝ)^p ∂sampleLaw μ n) ≤ C := by
  obtain ⟨C, hC⟩ := window_count_uniform_moment d J ha hA hv hp
  refine ⟨C, ?_⟩
  intro X m μ hprob n hn cells hs hm hw
  let E x := encodeCells hn x (cells x)
  have hcard x : (E x).card = (cells x).card :=
    encodeCells_card hn x (cells x) (fun t ht => (hs x t ht).2)
  have hsize x c (hc : c ∈ E x) : c.card = d+1 := by
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hc
    refine (Finset.card_image_of_injOn ?_).trans (hs x s hs').1
    intro p hp q hq h
    have := congrArg x h
    simpa [siteIndex_represents hn x ((hs x s hs').2 p hp),
      siteIndex_represents hn x ((hs x s hs').2 q hq)] using this
  have hpatch : WindowPatches μ E a A v₀ J := by
    intro v h₁ h₂
    obtain ⟨j, hj, P, R, hP, hR, hμ, hloc⟩ := hw v h₁ h₂
    refine ⟨j, hj, P, R, hP, hR, hμ, ?_⟩
    intro x hx c hc i hi
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [siteIndex_represents hn x ((hs x s hs').2 q hq)]
      exact hloc x hx s hs' q hq⟩
  simpa only [hcard] using hC μ n hn E hsize (by simpa only [hcard] using hm) hpatch

theorem window_count_sites (d J : ℕ) {a A v₀ : ℝ} (ha : 0 < a) (hA : 0 < A) (hv : 0 < v₀) :
    ∃ C : ℝ, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (n : ℕ), 0 < n → ∀ (cells : (Fin n → X) → Finset (Finset X)),
      (∀ x, ∀ c ∈ cells x, c.card = d+1 ∧ ∀ p ∈ c, p ∈ range x) →
      Measurable (fun x => ((cells x).card : ℝ)) →
      SitePatches μ cells a A v₀ J →
      (∫ x, ((cells x).card : ℝ) ∂sampleLaw μ n) ≤ C := by
  obtain ⟨C, hC⟩ := window_count_sites_moment d J ha hA hv (p := 1) zero_le_one
  refine ⟨C, ?_⟩
  intro X m μ prob n hn cells hs hm hw
  simpa only [Real.rpow_one] using (hC μ n hn cells hs hm hw).2

theorem window_count_sites_Lp (d J : ℕ) {a A v₀ p : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hv : 0 < v₀) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (n : ℕ), 0 < n → ∀ (cells : (Fin n → X) → Finset (Finset X)),
      (∀ x, ∀ c ∈ cells x, c.card = d+1 ∧ ∀ p ∈ c, p ∈ range x) →
      Measurable (fun x => ((cells x).card : ℝ)) →
      SitePatches μ cells a A v₀ J →
      (∫ x, ((cells x).card : ℝ)^p ∂sampleLaw μ n) ^ (1/p) ≤ C := by
  have hp₀ := zero_le_one.trans hp
  obtain ⟨C, hC⟩ := window_count_sites_moment d J ha hA hv hp₀
  refine ⟨C^(1/p), ?_⟩
  intro X m μ prob n hn cells hs hm hw
  apply Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (hC μ n hn cells hs hm hw).2 (div_nonneg zero_le_one hp₀)

end Crossings.Occupancy
