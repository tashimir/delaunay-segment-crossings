-- Exchangeability of the sample and charging an interior crossing to an ordered facet.
import Crossings.VolumeEvents
import Crossings.VolumeWalkFacets

noncomputable section

namespace Crossings.VolumeLabels

open Set Metric MeasureTheory VolumeWalkFacets VolumeEvents
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def selectData {n k N : ℕ} (F : Fin (k+2) → Fin n) (G : Fin N → Fin n) (ω : Fin n → E) :
    Data E k N := ((ω (F 0),fun i => ω (F i.succ)),ω ∘ G)

theorem measurable_label {k n : ℕ} (hd : Module.finrank ℝ E = k+1)
    {K S : Set E} (hK : IsClosed K) (hS : IsClosed S) (F : Fin (k+2) → Fin n) :
    MeasurableSet {ω : Fin n → E | labelEvent K S F ω} := by
  by_cases inj : Function.Injective F
  · have h : Measurable (selectData (E:=E) F id) := by
      unfold selectData
      exact ((measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply _)).prodMk measurable_id
    simpa [labelEvent,inj,event,selectData] using (measurable_event (N:=n) hd hK hS).preimage h
  · simp [labelEvent,inj]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem split_law {n k N : ℕ} (e : Fin (k+2) ⊕ Fin N ≃ Fin n) (ν : Measure E)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (selectData (e ∘ Sum.inl) (e ∘ Sum.inr))
      (Occupancy.sampleLaw ν n)
      ((ν.prod (Occupancy.sampleLaw ν (k+1))).prod (Occupancy.sampleLaw ν N)) := by
  have a := measurePreserving_arrowCongr' (fun _ : Fin n => ν)
    (fun _ : Fin (k+2) ⊕ Fin N => ν) e.symm (MeasurableEquiv.refl E)
    (fun _ => MeasurePreserving.id ν)
  have b := measurePreserving_sumPiEquivProdPi (fun _ : Fin (k+2) ⊕ Fin N => ν)
  have c := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+2) => ν) 0).prod
    (MeasurePreserving.id (Occupancy.sampleLaw ν N))
  convert c.comp (b.comp a) using 1
  funext ω
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext i
      change _ = ω (e (Sum.inl ((0 : Fin (k+2)).succAbove i)))
      simp [selectData]
  · rfl

theorem probability_of_label {k : ℕ} (hd : Module.finrank ℝ E = k+1)
    {K : Set E} (compact : IsCompact K) (conv : Convex ℝ K) {A m : ℝ}
    (hA : 0 < A) (hm : 0 < m) {M : ℝ≥0} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) {b ℓ : ℝ} (a e : E), ‖e‖=1 → 0 ≤ ℓ →
    A ≤ (n:ℝ)^(1/((k+1:ℕ):ℝ))*b → segment ℝ a (a+ℓ • e) ⊆ K →
    (∀ y ∈ segment ℝ a (a+ℓ • e), ∀ w ∈ frontier K, b ≤ dist w y) →
    ∀ (ν : Measure E) [IsProbabilityMeasure ν], ν ≤ M • volume →
    (∀ W ⊆ K, MeasurableSet W → m*volume.real W ≤ ν.real W) →
    ∀ F : Fin (k+2) → Fin n,
    (n:ℝ)^(k+2) * (Occupancy.sampleLaw ν n).real {ω | labelEvent K (segment ℝ a (a+ℓ • e)) F ω}
        ≤ C*ℓ*(n:ℝ)^(1/((k+1:ℕ):ℝ)) := by
  classical
  obtain ⟨C,hC,bound⟩ := VolumeLaw.candidate_probability hd compact conv hA hm hM
  refine ⟨C,hC,?_⟩
  intro n b ℓ a e he hℓ clear inc margin ν prob upper lower F
  by_cases inj : Function.Injective F
  swap
  · simp [labelEvent,inj]
    positivity
  let T := (range F)ᶜ
  let N := Fintype.card T
  let G := (Fintype.equivFin T).symm
  let q : Fin (k+2) ⊕ Fin N ≃ Fin n :=
    ((Equiv.ofInjective F inj).sumCongr G).trans (Equiv.Set.sumCompl (range F))
  have equality (i) : q (.inl i) = F i := rfl
  have hn : (n:ℝ) = (N:ℝ)+(k+2:ℕ) := by
    have h := Fintype.card_congr q
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    exact_mod_cast (by omega : n=N+(k+2))
  let S := segment ℝ a (a+ℓ • e)
  have cl : IsClosed S := by
    dsimp [S]; rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed
  have mp := split_law (E:=E) q ν
  have sub : {ω | labelEvent K S F ω} ⊆ selectData (q ∘ Sum.inl) (q ∘ Sum.inr) ⁻¹' event K S := by
    intro ω h
    obtain ⟨span,hx,sites,offset,c,hc,miss⟩ := h.2
    exact ⟨span,hx,sites,offset,c,hc,fun i _ => miss (q (.inr i)) (mem_univ _)⟩
  have comp := (measureReal_mono sub (μ:=Occupancy.sampleLaw ν n)).trans_eq
    (mp.measureReal_preimage (measurable_event hd compact.isClosed cl).nullMeasurableSet)
  have res := bound N a e he hℓ (hn ▸ clear) inc margin ν upper lower
    (event K S) (measurable_event hd compact.isClosed cl) (fun _ h => h)
  exact (mul_le_mul_of_nonneg_left comp (by positivity : 0 ≤ (n:ℝ)^(k+2))).trans
    (by simpa only [← hn] using res)

end Crossings.VolumeLabels
