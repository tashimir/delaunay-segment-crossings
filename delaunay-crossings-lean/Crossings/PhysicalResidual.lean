-- A single residual set for the actual chart systems of the crossing theorem.
import Crossings.ResidualChartBlocks
import Crossings.ContactDomains

noncomputable section
namespace Crossings.PhysicalResidual

open Set Filter Function Secant SmoothEmbeddingSpace ResidualChartBlocks
open scoped Topology ContDiff

variable {ι X : Type*} [Countable ι] [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
variable {δ k : ℕ} (C : ι → OpenPartialHomeomorph (Site (δ+1)) X)

abbrev Flat (ι : Type*) (δ k : ℕ) := Σ r : Fin (k+3),
  (Fin (r.val+1) → ι) × Fin (r.val+1) × FlatContactPhysical.DirIndex δ
abbrev High (ι : Type*) (δ k : ℕ) := Σ r : {r : Fin (k+2) // k+1<(r.val+1)*((δ+1)+1)},
  (Fin (r.val.val+1) → ι) × Fin (k+1)
abbrev Critical (δ k : ℕ) := {r : ℕ // k+1=(r+1)*((δ+1)+1)}
abbrev Two (ι : Type*) (δ k : ℕ) := Σ r : Critical δ k, (Fin (r.val+1) → ι) × (Fin 2 → ι)
abbrev Plane (ι : Type*) (δ k : ℕ) := Σ r : Critical δ k, (Fin (r.val+1) → ι) × ι × Fin (k+1)

def flatEval (i : Flat ι δ k) (p : Map C (Site (k+1))) :=
  FlatContactIncidence.equations (fun j u => p.f (C (i.2.1 j) u)) i.2.2.1 (FlatContactPhysical.direction i.2.2.2)
def highEval (i : High ι δ k) (p : Map C (Site (k+1))) :=
  SubcriticalSecantsConstraints.equations (fun j u => p.f (C (i.2.1 j) u)) (SubcriticalSecantsCharts.chart i.2.2)
def twoEval (i : Two ι δ k) (p : Map C (Site (k+1))) :=
  ExtraContacts.twoTests (fun j u => p.f (C (i.2.1 j) u)) (fun j u => p.f (C (i.2.2 j) u))
def planeEval (i : Plane ι δ k) (p : Map C (Site (k+1))) :=
  ExtraContacts.planeTests (fun j u => p.f (C (i.2.1 j) u)) (fun u => p.f (C i.2.2.1 u))
    (CoplanarContactPhysical.normal i.2.2.2) (CoplanarContactPhysical.offset i.2.2.2)

abbrev FlatAnalysis (i : Flat ι δ k) := Analysis (ContactDomains.flat C i.2.1 i.2.2.2) (flatEval C i)
abbrev HighAnalysis (i : High ι δ k) := Analysis (ContactDomains.base C i.2.1) (highEval C i)
abbrev TwoAnalysis (i : Two ι δ k) := Analysis (ContactDomains.two C i.2.1 i.2.2) (twoEval C i)
abbrev PlaneAnalysis (i : Plane ι δ k) := Analysis (ContactDomains.coplanar C i.2.1 i.2.2.1) (planeEval C i)

theorem residual_walk (cover : ∀ x, ∃ i, x∈(C i).target) (dim : δ+1<k+1)
    (flat : ∀ i : Flat ι δ k, FlatAnalysis C i) (high : ∀ i : High ι δ k, HighAnalysis C i)
    (two : ∀ i : Two ι δ k, TwoAnalysis C i) (plane : ∀ i : Plane ι δ k, PlaneAnalysis C i) :
    ∀ᶠ p in residual (Embeddings C (Site (k+1))), FixedEmbeddingTests.CommonWalk (range p.val.f) (δ+1) := by
  have f := eventually_countable_forall.mpr (fun i : Flat ι δ k =>
    residual_on_open cover (ContactDomains.flat_open C i.2.1 i.2.2.2) (flat i))
  have h := eventually_countable_forall.mpr (fun i : High ι δ k =>
    residual_on_open cover (ContactDomains.base_open C i.2.1) (high i))
  have t := eventually_countable_forall.mpr (fun i : Two ι δ k =>
    residual_on_open cover (ContactDomains.two_open C i.2.1 i.2.2) (two i))
  have b := eventually_countable_forall.mpr (fun i : Plane ι δ k =>
    residual_on_open cover (ContactDomains.coplanar_open C i.2.1 i.2.2.1) (plane i))
  filter_upwards [f,h,t,b] with p hf hh ht hb
  let A := ContactDomains.imageAtlas C cover p
  let _ : Nonempty (range p.val.f) := ⟨⟨_,mem_range_self (Classical.arbitrary X)⟩⟩
  refine FixedEmbeddingTests.common_walk A (isCompact_range p.property.1.continuous) dim
    (fun i => (p.val.smooth i).of_le (by simp)) ?_
  constructor
  · intro r hr a m j z hz
    let i : Flat ι δ k := ⟨⟨r,by omega⟩,a,m,j⟩
    obtain ⟨domain,zero⟩ := (ContactDomains.flat_incidence C cover p a m j z).mp hz
    exact hf i z domain zero
  · intro r hr hi a j z hz
    let i : High ι δ k := ⟨⟨⟨r,by omega⟩,hi⟩,a,j⟩
    obtain ⟨domain,zero⟩ := (ContactDomains.base_incidence C cover p a j z).mp hz
    exact hh i z domain zero
  · intro r hr a b z hz
    let i : Two ι δ k := ⟨⟨r,hr⟩,a,b⟩
    obtain ⟨domain,zero⟩ := (ContactDomains.two_incidence C cover p a b z).mp hz
    exact ht i z domain zero
  · intro r hr a b j z hz
    let i : Plane ι δ k := ⟨⟨r,hr⟩,a,b,j⟩
    obtain ⟨domain,zero⟩ := (ContactDomains.coplanar_incidence C cover p a b j z).mp hz
    exact hb i z domain zero

end Crossings.PhysicalResidual
