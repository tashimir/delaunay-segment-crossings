-- Simultaneous ordinary charts for the two extreme spheres of a secant pencil.
import Crossings.InterfaceChartOrdinary
import Crossings.InterfaceSecants

noncomputable section

namespace Crossings.InterfaceNamedPencil

open Set Filter Metric Crossings.Secant Crossings.BasePencil Crossings.BaseEndpoints
open Crossings.InterfaceSecants Crossings.InterfaceCharts Crossings.InterfaceChartOrdinary
open Crossings.InterfaceLocalization Crossings.OrdinaryPower Crossings.OrdinaryLocus
open Crossings.FiniteContacts Crossings.SphereSupport Crossings.SupportSlopes Crossings.RegularManifold
open scoped Topology InnerProductSpace

variable {δ r d : ℕ} {V : Set (Site d)}

abbrev Node (r : ℕ) := Fin (r+1) ⊕ Bool

def kind : Node r → Kind
  | .inl _ => .persistent
  | .inr true => .extraLeft
  | .inr false => .extraRight

def centre {e : Charts δ r V} {x₀ : Tuple δ r} {c ν : Tuple δ r → Site d}
    {a b : ℝ} {pL pR : Site d} (L : Continued e x₀ c ν a pL) (R : Continued e x₀ c ν b pR)
    (i : Node r) (x : Tuple δ r) : V :=
  match i with
  | .inl j => e j (x j)
  | .inr true => ⟨R.site x,R.site_in x⟩
  | .inr false => ⟨L.site x,L.site_in x⟩

def extreme {e : Charts δ r V} {x₀ : Tuple δ r} {c ν : Tuple δ r → Site d}
    {a : ℝ} {p : Site d} (C : Continued e x₀ c ν a p) (x : Tuple δ r) :=
  sphere (c x) (anchor e x) (ν x) (C.param x)

def plane (B : Site d × ℝ) : Plane (Site d) := powerPlane B.1 (B.2^2)

theorem gap_plane (B : Site d × ℝ) (w : V) : gap height (plane B) w = pointGap B w :=
  gap_eq_power _ _ _

theorem extreme_cont {e : Charts δ r V} {x₀ : Tuple δ r} {c ν : Tuple δ r → Site d}
    {a : ℝ} {p : Site d} (L : Continued e x₀ c ν a p)
    (hc : ContinuousAt c x₀) (hn : ContinuousAt ν x₀)
    (ha : ContinuousAt (anchor e) x₀) : ContinuousAt (extreme L) x₀ := by
  have hp := L.param_smooth.continuousAt
  unfold extreme BaseEndpoints.sphere
  fun_prop

theorem named_pencil_charts {ι : Type*} (atlas : EmbeddedAtlas (Site δ) V ι) (hV : IsCompact V)
    (e : Charts δ r V) (x₀ : Tuple δ r) (c ν : Tuple δ r → Site d) {a b : ℝ}
    {pL pR : Site d} (L : Continued e x₀ c ν a pL) (R : Continued e x₀ c ν b pR)
    (hc : ContinuousAt c x₀) (hn : ContinuousAt ν x₀)
    (he : ∀ i, ContinuousAt (fun y => (e i y:Site d)) (x₀ i))
    (ordL : ∀ y : V, (y:Site d) ∈ ballContacts V (extreme L x₀) → Ordinary atlas.chart (extreme L x₀) y)
    (ordR : ∀ y : V, (y:Site d) ∈ ballContacts V (extreme R x₀) → Ordinary atlas.chart (extreme R x₀) y)
    (sepL : pL ∉ ballContacts V (extreme R x₀)) (sepR : pR ∉ ballContacts V (extreme L x₀)) :
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 x₀,
      (∀ w : V, min (gap height (plane (extreme R x)) w) (gap height (plane (extreme L x)) w) < η →
        ∃ i : Node r, InChart (kind i) (gap height (plane (extreme R x)) w)
          (gap height (plane (extreme L x)) w) (dist w (centre L R i x)) η C η) ∧
      ∀ i (w : V), dist w (centre L R i x) < η →
        InChart (kind i) (gap height (plane (extreme R x)) w)
          (gap height (plane (extreme L x)) w) (dist w (centre L R i x)) η C η := by
  have cont (i) : ContinuousAt (fun x : Tuple δ r => sites e x i) x₀ :=
    (he i).comp (f:=fun x : Tuple δ r => x i) (continuous_apply i).continuousAt
  have centres (i : Node r) : ContinuousAt (centre L R i) x₀ := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    rcases i with i | (_ | _)
    · exact cont i
    · exact L.site_smooth.continuousAt
    · exact R.site_smooth.continuousAt
  have validL := L.valid
  have validR := R.valid
  change ∀ᶠ x in 𝓝 x₀, Disjoint V (ball (extreme L x).1 (extreme L x).2) ∧
      ballContacts V (extreme L x) = insert (L.site x) (range (sites e x)) at validL
  change ∀ᶠ x in 𝓝 x₀, Disjoint V (ball (extreme R x).1 (extreme R x).2) ∧
      ballContacts V (extreme R x) = insert (R.site x) (range (sites e x)) at validR
  have supL : ∀ᶠ x in 𝓝 x₀, Supports V (extreme L x) :=
    validL.mono fun x hx => (support_iff_empty_ball V _ (norm_nonneg _)).mpr hx.1
  have supR : ∀ᶠ x in 𝓝 x₀, Supports V (extreme R x) :=
    validR.mono fun x hx => (support_iff_empty_ball V _ (norm_nonneg _)).mpr hx.1
  have cover : ballContacts V (extreme R x₀) ∪ ballContacts V (extreme L x₀) ⊆
      range (fun i => (centre L R i x₀:Site d)) := by
    rw [validR.self_of_nhds.2,validL.self_of_nhds.2]
    rintro _ ((rfl | ⟨i,rfl⟩) | (rfl | ⟨i,rfl⟩))
    · exact ⟨.inr true,rfl⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr false,rfl⟩
    · exact ⟨.inl i,rfl⟩
  have own (i : Node r) : BothOrOwn (kind i)
      (∀ᶠ x in 𝓝 x₀, (centre L R i x:Site d) ∈ ballContacts V (extreme R x))
      (∀ᶠ x in 𝓝 x₀, (centre L R i x:Site d) ∈ ballContacts V (extreme L x)) := by
    rcases i with i | (_ | _)
    · exact ⟨validR.mono (fun x h => h.2 ▸ mem_insert_of_mem _ (mem_range_self i)),
        validL.mono (fun x h => h.2 ▸ mem_insert_of_mem _ (mem_range_self i))⟩
    · exact validL.mono (fun x h => h.2 ▸ mem_insert _ _)
    · exact validR.mono (fun x h => h.2 ▸ mem_insert _ _)
  have hleft (i : Node r) : kind i = .extraLeft → (centre L R i x₀:Site d) ∉ ballContacts V (extreme L x₀) := by
    rcases i with i | (_ | _) <;> simp [kind,centre,R.site_at,sepR]
  have hright (i : Node r) : kind i = .extraRight → (centre L R i x₀:Site d) ∉ ballContacts V (extreme R x₀) := by
    rcases i with i | (_ | _) <;> simp [kind,centre,L.site_at,sepL]
  simpa only [gap_plane] using of_contacts atlas hV (extreme R) (extreme L) (centre L R) kind
    (extreme_cont R hc hn (cont _)) (extreme_cont L hc hn (cont _)) centres supR supL ordR ordL cover own hleft hright

end Crossings.InterfaceNamedPencil
