-- Assumptions for counting crossed internal facets.
import Crossings.SoCG.CountIdentity
import Crossings.SoCG.VOL

open Set MeasureTheory Crossings Crossings.SoCG Crossings.SegmentCount Crossings.WindowWalk
open scoped Classical

namespace CountIdentityTest

theorem mem_hits' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Finset ι}
    {A : ι → Set E} {U : Set E} {i : ι} : i ∈ hits C A U ↔ i ∈ C ∧ (A i ∩ U).Nonempty := by
  classical
  unfold hits
  convert Finset.mem_filter

abbrev Plane := EuclideanSpace ℝ (Fin 2)

example (a b : Plane) (ab : a ≠ b) :
    ∃ x : Fin 7 → Plane,
      (hits ((CoherentSelection.rule (Metric.closedBall (0:Plane) 1)
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).cells 7 x)
          (fun s => interior (simplex s)) (segment ℝ a b)).card =
        (if (interior (convexHull ℝ (range x)) ∩ segment ℝ a b).Nonempty then 1 else 0) +
        (hits (CountIdentity.facets ((CoherentSelection.rule (Metric.closedBall (0:Plane) 1)
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).cells 7 x) (convexHull ℝ (range x)))
          simplex (segment ℝ a b)).card := by
  have hK : IsCompact (Metric.closedBall (0:Plane) 1) := isCompact_closedBall 0 1
  have hint : (interior (Metric.closedBall (0:Plane) 1)).Nonempty :=
    ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩
  obtain ⟨prob, law⟩ := VOL.uniform_density hK hint
  have := prob
  exact (CountIdentity.volume_count_ae hK.isClosed.measurableSet law
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) a b ab 7).exists

def half : Bool → Set ℝ
  | false => Icc (-2) 0
  | true => Icc 0 2

example : (hits Finset.univ (fun i => interior (half i)) (segment ℝ (0:ℝ) 1)).card = 1 ∧
    (if (interior (Icc (-2:ℝ) 2) ∩ segment ℝ (0:ℝ) 1).Nonempty then 1 else 0) +
      (hits ({()} : Finset Unit) (fun _ => ({0} : Set ℝ)) (segment ℝ (0:ℝ) 1)).card = 2 := by
  classical
  have seg : segment ℝ (0:ℝ) 1 = Icc 0 1 := segment_eq_Icc (by norm_num)
  have h1 : hits Finset.univ (fun i => interior (half i)) (segment ℝ (0:ℝ) 1) = {true} := by
    ext i
    rw [mem_hits', Finset.mem_singleton, seg]
    cases i
    · simp only [Finset.mem_univ, true_and, half, interior_Icc, reduceCtorEq, iff_false]
      rintro ⟨y, ⟨_, hy⟩, hy', _⟩
      linarith
    · simp only [Finset.mem_univ, true_and, half, interior_Icc, iff_true]
      exact ⟨1/2, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have h2 : hits ({()} : Finset Unit) (fun _ => ({0} : Set ℝ)) (segment ℝ (0:ℝ) 1) = {()} := by
    ext u
    rw [mem_hits', seg]
    simp only [Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, 0, rfl, by norm_num, by norm_num⟩
  have h3 : (interior (Icc (-2:ℝ) 2) ∩ segment ℝ (0:ℝ) 1).Nonempty := by
    rw [interior_Icc, seg]
    exact ⟨1/2, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine ⟨by rw [h1, Finset.card_singleton], ?_⟩
  rw [h2, Finset.card_singleton]
  simp only [h3, ↓reduceIte, Nat.reduceAdd]

example : (hits Finset.univ
      (fun i : Bool => interior (if i then {p : ℝ × ℝ | 0 ≤ p.2} else {p : ℝ × ℝ | p.2 ≤ 0}))
      (segment ℝ ((-1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)))).card = 0 ∧
    (if (interior (univ : Set (ℝ × ℝ)) ∩ segment ℝ ((-1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ))).Nonempty
      then 1 else 0) +
      (hits ({()} : Finset Unit) (fun _ => {p : ℝ × ℝ | p.2 = 0})
        (segment ℝ ((-1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)))).card = 2 := by
  classical
  have onLine : ∀ p ∈ segment ℝ ((-1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)), p.2 = 0 := by
    intro p hp
    obtain ⟨u, v, -, -, -, rfl⟩ := hp
    simp
  have mid : ((0:ℝ), (0:ℝ)) ∈ segment ℝ ((-1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩
  have upper : interior {p : ℝ × ℝ | 0 ≤ p.2} = Prod.snd ⁻¹' Ioi 0 := by
    rw [← interior_Ici, isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd]
    rfl
  have lower : interior {p : ℝ × ℝ | p.2 ≤ 0} = Prod.snd ⁻¹' Iio 0 := by
    rw [← interior_Iic, isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd]
    rfl
  have h1 : hits Finset.univ
      (fun i : Bool => interior (if i then {p : ℝ × ℝ | 0 ≤ p.2} else {p : ℝ × ℝ | p.2 ≤ 0}))
      (segment ℝ ((-1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ))) = ∅ := by
    ext i
    rw [mem_hits']
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro _
    rintro ⟨p, hp, hs⟩
    have h0 := onLine p hs
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte, lower, mem_preimage, mem_Iio] at hp
      linarith
    · simp only [↓reduceIte, upper, mem_preimage, mem_Ioi] at hp
      linarith
  have h2 : hits ({()} : Finset Unit) (fun _ => {p : ℝ × ℝ | p.2 = 0})
      (segment ℝ ((-1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ))) = {()} := by
    ext u
    rw [mem_hits']
    simp only [Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, (0, 0), rfl, mid⟩
  have h3 : (interior (univ : Set (ℝ × ℝ)) ∩
      segment ℝ ((-1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ))).Nonempty :=
    ⟨(0, 0), by rw [interior_univ]; trivial, mid⟩
  refine ⟨by rw [h1, Finset.card_empty], ?_⟩
  rw [h2, Finset.card_singleton]
  simp only [h3, ↓reduceIte, Nat.reduceAdd]

example {d : ℕ} (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 1 ≤ n → ∀ a b : EuclideanSpace ℝ (Fin d), segment ℝ a b ⊆ K →
      (∀ y ∈ segment ℝ a b, ∀ w ∈ frontier K, A * (n:ℝ) ^ (-(1/(d:ℝ))) ≤ dist y w) →
      RegularTheorem.expected
        (CoherentSelection.rule K (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)))
        (ProbabilityTheory.cond volume K) n a b ≤ 1 + C * dist a b * (n:ℝ) ^ (1/(d:ℝ)) := by
  obtain ⟨prob, law⟩ := VOL.uniform_density hK hint
  have := prob
  obtain ⟨C, hC, h⟩ := (proposition_A_1 hd hK hconv hint one_pos one_pos).1 A hA
  exact ⟨C, hC, fun n hn a b hs hm =>
    (h _ law _ (CountIdentity.canonical_disjointInteriors K _) n hn a b hs hm).2⟩

end CountIdentityTest

#print axioms Crossings.SoCG.CountIdentity.count_eq_of_pos
#print axioms Crossings.SoCG.CountIdentity.canonical_count_eq
#print axioms Crossings.SoCG.CountIdentity.canonical_count_of_genpos
#print axioms Crossings.SoCG.CountIdentity.canonical_count_ae
#print axioms Crossings.SoCG.CountIdentity.volume_count_ae
#print axioms Crossings.SoCG.CountIdentity.analytic_count_ae
#print axioms Crossings.SoCG.CountIdentity.canonical_disjointInteriors
