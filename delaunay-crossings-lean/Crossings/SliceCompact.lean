-- Uniform patch parameters on a compact family of physical query centers.
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

namespace Crossings.SliceCompact

private theorem common_lower {ι : Type*} (F : Finset ι) (g : ι → ℝ) (pos : ∀ i, 0 < g i) :
    ∃ r > (0:ℝ), ∀ i ∈ F, r ≤ g i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨r,hr,bound⟩ := ih
    refine ⟨min r (g i),lt_min hr (pos i),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact min_le_right ..
    · exact (min_le_left ..).trans (bound _ h)

theorem uniform {E : Type*} [TopologicalSpace E] {Q : Set E} (hQ : IsCompact Q)
    (P : E → ℝ → ℝ → ℝ → ℝ → ℕ → Prop)
    (mono : ∀ q t ρ D c J ρ' D' c' J', 0<t → 0<ρ' → ρ'≤ρ → D≤D' →
      0<c' → c'≤c → J≤J' → P q t ρ D c J → P q t ρ' D' c' J')
    (available : ∀ q₀ ∈ Q, ∃ N : Set E, IsOpen N ∧ q₀ ∈ N ∧
      ∃ ρ > (0:ℝ), ∃ D > (0:ℝ), ∃ τ > (0:ℝ), ∃ c > (0:ℝ), ∃ J : ℕ,
        ∀ q ∈ N ∩ Q, ∀ t : ℝ, 0<t → t≤τ → P q t ρ D c J) :
    ∃ ρ > (0:ℝ), ∃ D > (0:ℝ), ∃ τ > (0:ℝ), ∃ c > (0:ℝ), ∃ J : ℕ,
      ∀ q ∈ Q, ∀ t : ℝ, 0<t → t≤τ → P q t ρ D c J := by
  classical
  choose N hN hp ρ hρ D hD τ hτ c hc J h using fun q : Q => available q q.property
  obtain ⟨F,cover⟩ := hQ.elim_finite_subcover N hN
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q,hq⟩,hp ⟨q,hq⟩⟩)
  obtain ⟨R,hR,bR⟩ := common_lower F ρ hρ
  obtain ⟨T,hT,bT⟩ := common_lower F τ hτ
  obtain ⟨C,hC,bC⟩ := common_lower F c hc
  let D' := 1 + ∑ i ∈ F, D i
  have positive : 0 < D' := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => (hD i).le))
  refine ⟨R,hR,D',positive,T,hT,C,hC,∑ i ∈ F, J i,?_⟩
  intro q hq t ht hsmall
  obtain ⟨i,hi,mem⟩ := Set.mem_iUnion₂.mp (cover hq)
  have cost : D i ≤ ∑ j ∈ F, D j := Finset.single_le_sum (fun j _ => (hD j).le) hi
  apply mono q t (ρ i) (D i) (c i) (J i) R D' C _ ht hR (bR _ hi)
    (by dsimp [D']; linarith) hC (bC _ hi) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
  exact h i q ⟨mem,hq⟩ t ht (hsmall.trans (bT _ hi))

end Crossings.SliceCompact
