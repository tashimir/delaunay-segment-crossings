-- Realizing the compact frame above each supporting ball and transferring the witness enclosure to the original coordinates.
import Crossings.FrameBundle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

noncomputable section

namespace Crossings.FrameRealization

open Set Metric Crossings.SupportFamily Crossings.RegularContacts Crossings.FrameBundle
open scoped InnerProductSpace BigOperators Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_admissible_within {V Q : Set E} (T : E → Submodule ℝ E) (δ : ℕ)
    (hdim : ∀ x ∈ V, Module.finrank ℝ (T x) = δ) (s : family V Q)
    {P : Set E} (hP : P ⊆ V ∩ sphere s.val.2.1 s.val.2.2) (hrep : s.val.1 ∈ convexHull ℝ P) :
    ∃ z ∈ admissible (V:=V) (Q:=Q) (r:=Module.finrank ℝ E + 1) (δ:=δ) T,
      z.1 = s ∧ range (fun i => (z.2.1 i : E)) ⊆ P ∧ ∃ F : Finset E, MinimalRep s.val.1 F ∧
        range (fun i => (z.2.1 i : E)) = (F : Set E) ∧
        ∀ i k, z.2.1 i = z.2.1 k → z.2.2.2 i = z.2.2.2 k := by
  classical
  obtain ⟨F, hFP, hmin, hind⟩ := minimal_subset hrep
  have hF := hFP.trans hP
  obtain ⟨w, hw, hsum, hbary⟩ := Finset.mem_convexHull'.mp hmin.1
  let r := Module.finrank ℝ E + 1
  have hcard : F.card ≤ r := by
    simpa [r] using hind.card_le_finrank_succ.trans
      (Nat.succ_le_succ (vectorSpan ℝ (range ((↑) : F → E))).finrank_le)
  let J := F ⊕ Fin (r - F.card)
  let lab : Fin r ≃ J := Fintype.equivOfCardEq (by simp [J, Nat.add_sub_of_le hcard])
  obtain ⟨x₀, hx₀⟩ := convexHull_nonempty_iff.mp (show (convexHull ℝ (F : Set E)).Nonempty
    from ⟨_, hmin.1⟩)
  let site : J → F := Sum.elim id (fun _ => ⟨x₀,hx₀⟩)
  let wt : J → ℝ := Sum.elim (fun x : F => w x) (fun _ => 0)
  have hwt (j : J) : wt j ∈ Icc (0 : ℝ) 1 := by
    cases j with
    | inl i =>
      exact ⟨hw i i.property, (Finset.single_le_sum hw i.property).trans_eq hsum⟩
    | inr k => exact ⟨le_rfl, zero_le_one⟩
  let p := fun i : Fin r => site (lab i)
  let b (x : F) := (stdOrthonormalBasis ℝ (T (x : E))).reindex (finCongr (hdim x (hF x.property).1))
  let basis (x : F) (j : Fin δ) : sphere (0:E) 1 :=
    ⟨(b x j : E), by rw [Metric.mem_sphere, dist_zero_right]; exact (b x).orthonormal.1 j⟩
  let z : Config V Q r δ := ⟨s, fun i => ⟨p i, (hF (p i).property).1⟩,
    fun i => ⟨wt (lab i), hwt _⟩, fun i => basis (p i)⟩
  refine ⟨z, ?_, rfl, (by rintro _ ⟨i,rfl⟩; exact hFP (p i).property), F, hmin, ?_, ?_⟩
  · refine ⟨fun i => (hF (p i).property).2, ?_, ?_, fun i j => (b (p i) j).property,
      fun i => (b (p i)).orthonormal.comp_linearIsometry (T (p i)).subtypeₗᵢ⟩
    · change ∑ i, wt (lab i) = 1
      rw [lab.sum_comp wt, Fintype.sum_sum_type]
      simpa [wt, Finset.sum_attach] using hsum
    · change ∑ i, wt (lab i) • (site (lab i) : E) = s.val.1
      rw [lab.sum_comp (fun j => wt j • (site j : E)), Fintype.sum_sum_type]
      simpa [site, wt] using (Finset.sum_attach F (fun y : E => w y • y)).trans hbary
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (p i).property
    · intro hx
      exact ⟨lab.symm (.inl ⟨x,hx⟩), by simp [z,p,site]⟩
  · intro i k h
    have heq : p i = p k := Subtype.ext (congrArg (fun v : V => (v : E)) h)
    exact congrArg basis heq

theorem exists_admissible_above {V Q : Set E} (T : E → Submodule ℝ E) (δ : ℕ)
    (hdim : ∀ x ∈ V, Module.finrank ℝ (T x) = δ) (s : family V Q) :
    ∃ z ∈ admissible (V:=V) (Q:=Q) (r:=Module.finrank ℝ E + 1) (δ:=δ) T,
      z.1 = s ∧ ∃ F : Finset E, MinimalRep s.val.1 F ∧
        range (fun i => (z.2.1 i : E)) = (F : Set E) ∧
        ∀ i k, z.2.1 i = z.2.1 k → z.2.2.2 i = z.2.2.2 k := by
  obtain ⟨z,hz,hs,_,h⟩ := exists_admissible_within T δ hdim s (Subset.rfl) s.property.2.2.2
  exact ⟨z,hz,hs,h⟩

theorem uniform_enclosure_at_support {V Q : Set E} (hV : IsCompact V) (hQ : IsCompact Q)
    (hi : Q ⊆ interior (convexHull ℝ V)) (T : E → Submodule ℝ E)
    (hT : IsClosed {p : E × E | p.1 ∈ V ∧ p.2 ∈ T p.1}) (δ : ℕ) (hδ : 0 < δ)
    (hdim : ∀ x ∈ V, Module.finrank ℝ (T x) = δ)
    (hreg : ∀ s ∈ family V Q, ∀ F : Finset E, ↑F ⊆ V ∩ sphere s.2.1 s.2.2 →
      MinimalRep s.1 F → contactSpan T F = ⊤) :
    ∃ ε > (0:ℝ), ∃ γ > (0:ℝ), ∀ C ≥ (0:ℝ), ∃ t₀ > (0:ℝ),
      ∀ s : family V Q, ∃ z ∈ admissible (V:=V) (Q:=Q) (r:=Module.finrank ℝ E+1) (δ:=δ) T,
      z.1 = s ∧ ∀ t ∈ Ioc (0:ℝ) t₀, ∀ S : Set E, S.Finite →
        (∀ i j, ∃ a ∈ S, ‖((z.2.1 i : E) + t • signed (fun l => (z.2.2.2 i l : E)) j) - a‖
          ≤ ε*t + C*t^2) → closedBall s.val.1 (γ*t) ⊆ convexHull ℝ S := by
  obtain ⟨ε,hε,γ,hγ,h⟩ := uniform_enclosure hV hQ hi T hT (Module.finrank ℝ E+1) δ hδ hdim hreg
  refine ⟨ε,hε,γ,hγ,?_⟩
  intro C hC
  obtain ⟨t₀, ht₀, he⟩ := h C hC
  refine ⟨t₀, ht₀, ?_⟩
  intro s
  obtain ⟨z,hz,hs,_⟩ := exists_admissible_above T δ hdim s
  refine ⟨z,hz,hs,?_⟩
  intro t ht S hS hsites
  let q := s.val.1
  let A := (-q) +ᵥ S
  have hpert : ∀ i j, ∃ a ∈ A, ‖((z.2.1 i : E) - z.1.val.1 +
      t • signed (fun l => (z.2.2.2 i l : E)) j) - a‖ ≤ ε*t + C*t^2 := by
    intro i j
    obtain ⟨a, ha, hh⟩ := hsites i j
    refine ⟨(-q) + a, ⟨a, ha, rfl⟩, ?_⟩
    rw [hs]
    change ‖((z.2.1 i : E) - q + _) - (-q + a)‖ ≤ _
    convert hh using 2
    abel
  intro x hx
  have hx' : -q + x ∈ closedBall (0:E) (γ*t) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm, q] using hx
  have hmem := he z hz t ht A (hS.image _) hpert hx'
  rw [show A = (-q) +ᵥ S from rfl, convexHull_vadd] at hmem
  obtain ⟨a, ha, heq⟩ := hmem
  exact (add_left_cancel (show -q + a = -q + x from heq)) ▸ ha

end Crossings.FrameRealization
