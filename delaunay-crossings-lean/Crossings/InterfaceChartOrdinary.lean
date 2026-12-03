-- The local collector charts obtained from the actual supports and their ordinary contacts.
import Crossings.InterfaceCharts
import Crossings.RegularManifold

noncomputable section

namespace Crossings.InterfaceChartOrdinary

open Set Filter Metric Crossings.InterfaceCharts Crossings.InterfaceLocalization
open Crossings.OrdinaryPower Crossings.OrdinaryLocus Crossings.FiniteContacts
open Crossings.SphereSupport Crossings.SupportSlopes Crossings.RegularManifold
open scoped Topology

variable {X D E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Set E} {x₀ : X}

def Supports (V : Set E) (B : E × ℝ) := IsSupport V height (powerPlane B.1 (B.2^2))

omit [FiniteDimensional ℝ E] in
private theorem gap_nonneg {B : E × ℝ} (h : Supports V B) (y : V) : 0 ≤ pointGap B y := by
  change 0 ≤ ‖(y:E)-B.1‖^2-B.2^2
  rw [← gap_eq_power]
  exact sub_nonneg.mpr (h _ y.property)

private theorem chart_for_owner {κ : Type*} (a : EmbeddedAtlas D V κ)
    (B : X → E × ℝ) (hB : ContinuousAt B x₀)
    (supp : ∀ᶠ x in 𝓝 x₀, Supports V (B x)) (z : X → V) (hz : ContinuousAt z x₀)
    (touch : ∀ᶠ x in 𝓝 x₀, (z x:E) ∈ ballContacts V (B x))
    (ord : ∀ y : V, (y:E) ∈ ballContacts V (B x₀) → Ordinary a.chart (B x₀) y) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ w : X × V in 𝓝 (x₀,z x₀),
      c*(dist w.2 (z w.1))^2 ≤ pointGap (B w.1) w.2 ∧
      pointGap (B w.1) w.2 ≤ C*(dist w.2 (z w.1))^2 := by
  obtain ⟨i,hi⟩ := ord _ touch.self_of_nhds
  have hs := (a.chart i).map_target hi.1
  exact named_contact_bounds B z (a.chart i) hB hz supp
    (touch.mono fun _ ht => (mem_ballContacts.mp ht).2) hi
    ((a.smooth i).contDiffAt ((a.chart i).open_source.mem_nhds hs)) (a.immersion i _ hs)

theorem of_contacts {κ ι : Type*} [Fintype ι] (atlas : EmbeddedAtlas D V κ) (hV : IsCompact V)
    (B F : X → E × ℝ) (z : ι → X → V) (k : ι → Kind)
    (hB : ContinuousAt B x₀) (hF : ContinuousAt F x₀) (hz : ∀ i, ContinuousAt (z i) x₀)
    (sB : ∀ᶠ x in 𝓝 x₀, Supports V (B x)) (sF : ∀ᶠ x in 𝓝 x₀, Supports V (F x))
    (ordB : ∀ y : V, (y:E) ∈ ballContacts V (B x₀) → Ordinary atlas.chart (B x₀) y)
    (ordF : ∀ y : V, (y:E) ∈ ballContacts V (F x₀) → Ordinary atlas.chart (F x₀) y)
    (cover : ballContacts V (B x₀) ∪ ballContacts V (F x₀) ⊆ range (fun i => (z i x₀:E)))
    (owners : ∀ i, BothOrOwn (k i)
      (∀ᶠ x in 𝓝 x₀, (z i x:E) ∈ ballContacts V (B x))
      (∀ᶠ x in 𝓝 x₀, (z i x:E) ∈ ballContacts V (F x)))
    (leftOnly : ∀ i, k i = .extraLeft → (z i x₀:E) ∉ ballContacts V (F x₀))
    (rightOnly : ∀ i, k i = .extraRight → (z i x₀:E) ∉ ballContacts V (B x₀)) :
    ∃ a > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 x₀,
      (∀ y : V, min (pointGap (B x) y) (pointGap (F x) y) < a → ∃ i,
        InChart (k i) (pointGap (B x) y) (pointGap (F x) y) (dist y (z i x)) a C a) ∧
      (∀ i (y : V), dist y (z i x) < a →
        InChart (k i) (pointGap (B x) y) (pointGap (F x) y) (dist y (z i x)) a C a) := by
  apply uniform_named_charts V hV B F z k hB hF hz sB.self_of_nhds sF.self_of_nhds cover
  intro i
  have h := owners i
  have l := chart_for_owner atlas B hB sB (z i) (hz i) (ord:=ordB)
  have r := chart_for_owner atlas F hF sF (z i) (hz i) (ord:=ordF)
  apply paired_chart B F (z i) (k i) hB hF
  · cases hi : k i with
    | persistent => rw [hi] at h; exact ⟨l h.1,r h.2⟩
    | extraLeft => rw [hi] at h; exact l h
    | extraRight => rw [hi] at h; exact r h
  · intro hi
    rw [hi] at h
    change ∀ᶠ x in 𝓝 x₀, (z i x:E) ∈ ballContacts V (B x) at h
    have hl := h.self_of_nhds
    have hz' : pointGap (B x₀) (z i x₀) = 0 := (mem_ballContacts.mp hl).2
    rw [hz']
    exact lt_of_le_of_ne (gap_nonneg sF.self_of_nhds _) (fun eq =>
      leftOnly i hi (mem_ballContacts.mpr ⟨(z i x₀).property,eq.symm⟩))
  · intro hi
    rw [hi] at h
    change ∀ᶠ x in 𝓝 x₀, (z i x:E) ∈ ballContacts V (F x) at h
    have hr := h.self_of_nhds
    have hz' : pointGap (F x₀) (z i x₀) = 0 := (mem_ballContacts.mp hr).2
    rw [hz']
    exact lt_of_le_of_ne (gap_nonneg sB.self_of_nhds _) (fun eq =>
      rightOnly i hi (mem_ballContacts.mpr ⟨(z i x₀).property,eq.symm⟩))

end Crossings.InterfaceChartOrdinary
