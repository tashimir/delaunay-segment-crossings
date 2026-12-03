-- Used in window estimates for regular contacts.
import Crossings.UniformFrame

namespace Crossings.InterfaceFrame

open Set Metric

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [TopologicalSpace X] [Fintype ι] [Fintype κ] [Nonempty κ]

private def extend (e : ι → κ → E) (N : E) (i : ι) : κ ⊕ Bool → E
  | .inl j => e i j
  | .inr true => N
  | .inr false => -N

def ideal (z : E →ₗ[ℝ] ℝ) (p : ι → E) (e : ι → κ → E)
    (hp : ∀ i, z (p i) = 0) (he : ∀ i j, z (e i j) = 0)
    (t : ℝ) (ij : ι × κ) : z.ker :=
  ⟨p ij.1 + t • e ij.1 ij.2, by simp [hp,he]⟩

theorem exists_uniform_interface_frame {K : Set X} (hK : IsCompact K)
    (z : X → E →ₗ[ℝ] ℝ) (N : X → E) (p : X → ι → E) (w : X → ι → ℝ) (e : X → ι → κ → E)
    (hN : ContinuousOn N K) (htrans : ∀ x ∈ K, z x (N x) ≠ 0)
    (hp : ∀ i, ContinuousOn (fun x => p x i) K)
    (hw : ∀ i, ContinuousOn (fun x => w x i) K)
    (he : ∀ i j, ContinuousOn (fun x => e x i j) K)
    (hpos : ∀ x ∈ K, ∀ i, 0 ≤ w x i) (hsum : ∀ x ∈ K, ∑ i, w x i = 1)
    (hbary : ∀ x ∈ K, ∑ i, w x i • p x i = 0)
    (hsym : ∀ x ∈ K, ∀ i j, ∃ l, e x i l = -e x i j)
    (hplane : ∀ x ∈ K, ∀ i, z x (p x i)=0)
    (htan : ∀ x ∈ K, ∀ i j, z x (e x i j)=0)
    (hspan : ∀ x ∈ K, Submodule.span ℝ
      (range (fun i : {i // 0 < w x i} => p x i) ∪
        ⋃ i : {i // 0 < w x i}, range (e x i)) = (z x).ker) :
    ∃ R > (0:ℝ), ∀ x (hx : x ∈ K) t, t ∈ Ioc (0:ℝ) 1 →
      closedBall 0 (R*t) ⊆ convexHull ℝ
        (range (ideal (z x) (p x) (e x) (hplane x hx) (htan x hx) t)) := by
  classical
  let U := fun x i j => extend (e x) (N x) i j
  have hcont (i) (j) : ContinuousOn (fun x => U x i j) K := by
    rcases j with j | (_ | _)
    · exact he i j
    · exact hN.neg
    · exact hN
  have hsym' (x) (hx : x ∈ K) (i j) : ∃ l, U x i l = -U x i j := by
    rcases j with j | (_ | _)
    · obtain ⟨k,hk⟩ := hsym x hx i j
      exact ⟨.inl k,hk⟩
    · exact ⟨.inr true, (neg_neg _).symm⟩
    · exact ⟨.inr false,rfl⟩
  have hspan' (x) (hx : x ∈ K) : Submodule.span ℝ
      (range (fun i : {i // 0 < w x i} => p x i) ∪
        ⋃ i : {i // 0 < w x i}, range (U x i)) = ⊤ := by
    let L := Submodule.span ℝ (range (fun i : {i // 0 < w x i} => p x i) ∪
      ⋃ i : {i // 0 < w x i}, range (U x i))
    have hker : (z x).ker ≤ L := by
      rw [← hspan x hx]
      apply Submodule.span_mono
      rintro u (h | h)
      · exact Or.inl h
      · obtain ⟨i,j,rfl⟩ := mem_iUnion.mp h
        exact Or.inr (mem_iUnion.mpr ⟨i,.inl j,rfl⟩)
    obtain ⟨i,hi⟩ : ∃ i, 0 < w x i := by
      by_contra! h
      linarith [Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => h i),hsum x hx]
    have hNL : N x ∈ L :=
      Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,.inr true,rfl⟩))
    apply top_unique
    intro v _
    let a := z x v / z x (N x)
    have hsub : v - a • N x ∈ (z x).ker := by
      change z x (v - a • N x) = 0
      simp [a, htrans x hx]
    change v ∈ L
    simpa only [sub_add_cancel] using L.add_mem (hker hsub) (L.smul_mem a hNL)
  obtain ⟨R,hR,all⟩ := exists_uniform_signed_frame_inradius hK p w U hp hw hcont
    hpos hsum hbary hsym' hspan'
  refine ⟨R,hR,?_⟩
  intro x hx t ht
  let T := range (fun ij : ι × (κ ⊕ Bool) => p x ij.1 + t • U x ij.1 ij.2)
  have big : closedBall 0 (R*t) ⊆ convexHull ℝ T :=
    closedBall_subset_convexHull_signed_witnesses (p x) (w x) (fun i => range (U x i))
      (hpos x hx) (hsum x hx) (hbary x hx) (fun i => range_nonempty (U x i))
      (by rintro i _ ⟨j,rfl⟩; exact hsym' x hx i j) ht.1 ht.2
      (by rintro i _ ⟨j,rfl⟩; exact ⟨(i,j),rfl⟩) (all x hx)
  let P₀ : E →ₗ[ℝ] E := LinearMap.id - (z x).smulRight ((z x (N x))⁻¹ • N x)
  have inKer (y : E) : P₀ y ∈ (z x).ker := by
    change z x (y - z x y • (z x (N x))⁻¹ • N x) = 0
    simp [htrans x hx]
  let P := P₀.codRestrict (z x).ker inKer
  have fixed (y : (z x).ker) : P y = y := by
    apply Subtype.ext
    change (y:E) - z x y • (z x (N x))⁻¹ • N x = _
    simp
  have kill : P (N x) = 0 := by
    apply Subtype.ext
    change N x - z x (N x) • (z x (N x))⁻¹ • N x = 0
    simp [smul_smul, htrans x hx]
  let f := ideal (z x) (p x) (e x) (hplane x hx) (htan x hx) t
  let C := convexHull ℝ (range f)
  have hgen (i j) : P (p x i + t • e x i j) ∈ C := by
    have h := fixed (f (i,j))
    change P (p x i + t • e x i j) = f (i,j) at h
    exact h ▸ subset_convexHull ℝ _ (mem_range_self (i,j))
  have hcentre (i : ι) : P (p x i) ∈ C := by
    let j := Classical.choice (inferInstance : Nonempty κ)
    obtain ⟨l,hl⟩ := hsym x hx i j
    have h := convex_convexHull ℝ (range f) (hgen i j) (hgen i l)
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
    rw [hl,smul_neg,map_add,map_add,map_neg,smul_add,smul_add,smul_neg] at h
    have eq : (1/2:ℝ) • P (p x i) + (1/2:ℝ) • P (t • e x i j) +
       ((1/2:ℝ) • P (p x i) + -((1/2:ℝ) • P (t • e x i j))) = P (p x i) := by
      calc
        _ = (1/2:ℝ) • P (p x i) + (1/2:ℝ) • P (p x i) := by abel
        _ = _ := by rw [← add_smul]; norm_num
    exact eq ▸ h
  have hproj : T ⊆ P ⁻¹' C := by
    rintro _ ⟨⟨i,(j | (_ | _))⟩,rfl⟩
    · exact hgen i j
    · change P (p x i + t • -N x) ∈ C
      simpa only [map_add,map_smul,map_neg,kill,neg_zero,smul_zero,add_zero] using hcentre i
    · change P (p x i + t • N x) ∈ C
      simpa only [map_add,map_smul,kill,smul_zero,add_zero] using hcentre i
  intro y hy
  have hmem : (y:E) ∈ closedBall 0 (R*t) := by simpa using hy
  have h := convexHull_min hproj ((convex_convexHull ℝ _).linear_preimage P) (big hmem)
  exact fixed y ▸ h
omit [FiniteDimensional ℝ E] in

theorem span_from_chords {I J : Type*} (z : E →ₗ[ℝ] ℝ) (p : I → E) (e : I → J → E)
    (hp : ∀ i, z (p i) = 0) (he : ∀ i j, z (e i j) = 0)
    (h : z.ker ≤ Submodule.span ℝ
      (range (fun ij : I × I => p ij.1 - p ij.2) ∪ ⋃ i, range (e i))) :
    Submodule.span ℝ (range p ∪ ⋃ i, range (e i)) = z.ker := by
  let L := Submodule.span ℝ (range p ∪ ⋃ i, range (e i))
  have hmem i : p i ∈ L := Submodule.subset_span (Or.inl (mem_range_self i))
  refine le_antisymm (Submodule.span_le.mpr ?_) (h.trans (Submodule.span_le.mpr ?_))
  · rintro a (⟨i,rfl⟩ | ha)
    · exact hp i
    · obtain ⟨i,j,rfl⟩ := mem_iUnion.mp ha
      exact he i j
  · rintro a (⟨ij,rfl⟩ | ha)
    · exact L.sub_mem (hmem _) (hmem _)
    · exact Submodule.subset_span (Or.inr ha)

noncomputable def enumerate {I T : Type*} [Fintype I] (f : I → T) :
    Fin (Fintype.card I) → T := f ∘ (Fintype.equivFin I).symm

@[simp] theorem range_enumerate {I T : Type*} [Fintype I] (f : I → T) :
    range (enumerate f) = range f := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact mem_range_self _
  · rintro ⟨i,rfl⟩
    exact ⟨Fintype.equivFin I i, by simp [enumerate]⟩

end Crossings.InterfaceFrame
