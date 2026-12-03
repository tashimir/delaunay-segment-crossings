-- Distinct tetrahedra from disjoint rear guards and consecutive front sites.
import Crossings.CurveSimultaneous
import Mathlib.Data.Finset.Sort

noncomputable section
namespace Crossings.CurveSimultaneousQuartets

open Set Function MeasureTheory Crossings.Occupancy Crossings.CurveQuartetGuards
open scoped BigOperators

variable {X : Type*} {n : ℕ}

def quartet (a b f g : Fin n) : Finset (Fin n) := {a,b,f,g}

theorem sorted_window (W : Finset (Fin n)) (phase : Fin n → ℝ) (unique : (W:Set (Fin n)).InjOn phase)
    {m : ℕ} (size : W.card=m) :
    ∃ b : Fin m → Fin n, range b = W ∧ StrictMono (phase ∘ b) ∧
    ∀ (r : ℕ) (h : r+1<m) (v : Fin n), v∈W →
        phase (b ⟨r,by omega⟩)<phase v → phase v<phase (b ⟨r+1,h⟩) → False := by
  classical
  let S := W.image phase
  have hsize : S.card=m := (Finset.card_image_of_injOn unique).trans size
  let e := S.orderEmbOfFin hsize
  have sites (i : Fin m) : ∃ v∈W, phase v = e i := Finset.mem_image.mp (S.orderEmbOfFin_mem hsize i)
  choose b inside restore using sites
  have cov : range b = W := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩; exact inside i
    · intro hv
      have p : phase v ∈ range e := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ hv
      obtain ⟨i,hi⟩ := p
      exact ⟨i,unique (inside i) hv ((restore i).trans hi)⟩
  have mono : StrictMono (phase ∘ b) := by
    intro i j hij
    simpa only [comp_apply,restore] using e.strictMono hij
  refine ⟨b,cov,mono,?_⟩
  intro r hr v hv hleft hright
  have hv' : v ∈ range b := by rw [cov]; exact hv
  obtain ⟨i,rfl⟩ := hv'
  have hlow : (⟨r,by omega⟩ : Fin m) < i := mono.lt_iff_lt.mp hleft
  have hupp : i < (⟨r+1,hr⟩ : Fin m) := mono.lt_iff_lt.mp hright
  change r < i.val at hlow
  change i.val < r+1 at hupp
  omega

theorem distinct_quartets {J : Type*} [Fintype J] (x : Fin n → X)
    (G : J → Set X) (sep : Pairwise (Function.onFun Disjoint G))
    (a b : J → Fin n) (rear : ∀ i, x (a i)∈G i ∧ x (b i)∈G i)
    (m : J → ℕ) (f : (i : J) → Fin (m i+1) → Fin n)
    (inj : ∀ i, Injective (f i)) (outside : ∀ i k j, x (f i k)∉G j) :
    Injective (fun p : (i : J) × Fin (m i) => quartet (a p.1) (b p.1)
      (f p.1 p.2.castSucc) (f p.1 p.2.succ)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ equal
  change quartet (a i) (b i) (f i k.castSucc) (f i k.succ) =
    quartet (a j) (b j) (f j l.castSucc) (f j l.succ) at equal
  have mem := equal ▸ (show a i∈quartet (a i) (b i) (f i k.castSucc) (f i k.succ) by simp [quartet])
  simp only [quartet,Finset.mem_insert,Finset.mem_singleton] at mem
  have ij : i=j := by
    by_contra ne
    rcases mem with h|h|h|h
    · exact Set.disjoint_left.mp (sep ne) (rear i).1 (h ▸ (rear j).1)
    · exact Set.disjoint_left.mp (sep ne) (rear i).1 (h ▸ (rear j).2)
    · exact outside j l.castSucc i (h ▸ (rear i).1)
    · exact outside j l.succ i (h ▸ (rear i).1)
  subst j
  have le (u v : Fin (m i)) (eq : quartet (a i) (b i) (f i u.castSucc) (f i u.succ) =
      quartet (a i) (b i) (f i v.castSucc) (f i v.succ)) : u≤v := by
    have he := eq ▸ (show f i u.succ∈quartet (a i) (b i) (f i u.castSucc) (f i u.succ) by simp [quartet])
    simp only [quartet,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with h|h|h|h
    · exact (outside i u.succ i (h ▸ (rear i).1)).elim
    · exact (outside i u.succ i (h ▸ (rear i).2)).elim
    · have e := congrArg Fin.val (inj i h); simp at e; omega
    · exact (Fin.succ_injective _ (inj i h)).le
  exact congrArg (Sigma.mk i) (le_antisymm (le k l equal) (le l k equal.symm))

theorem common_card {J : Type*} [Fintype J] (x : Fin n → X)
    (G : J → Set X) (sep : Pairwise (Function.onFun Disjoint G))
    (a b : J → Fin n) (rear : ∀ i, x (a i)∈G i ∧ x (b i)∈G i)
    (m : J → ℕ) (f : (i : J) → Fin (m i+1) → Fin n)
    (inj : ∀ i, Injective (f i)) (out : ∀ i k j, x (f i k)∉G j)
    (cells : Finset (Finset (Fin n)))
    (member : ∀ i (k : Fin (m i)), quartet (a i) (b i) (f i k.castSucc) (f i k.succ) ∈ cells) :
    ∑ i, m i ≤ cells.card := by
  let F (p : (i : J) × Fin (m i)) : cells :=
    ⟨quartet (a p.1) (b p.1) (f p.1 p.2.castSucc) (f p.1 p.2.succ),member p.1 p.2⟩
  have injF : Injective F := fun _ _ eq => distinct_quartets x G sep a b rear m f inj out (congrArg Subtype.val eq)
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective F injF

def Realizes (x : Fin n → X) {j : ℕ} (P R G W : Fin j → Set X)
    (phase : Fin n → ℝ) (cells : Finset (Finset (Fin n))) : Prop :=
  ∀ i (p : Pair n), x∈assigned (P i) (R i) (G i) p → ∀ v w : Fin n,
    x v∈W i → x w∈W i → phase v<phase w →
    (∀ u, x u∈W i → phase v<phase u → phase u<phase w → False) →
    quartet p.val.1 p.val.2 v w ∈ cells

private theorem count_filter {Y : Type*} {N : ℕ} (y : Fin N → Y) (W : Set Y)
    [DecidablePred (fun v => y v∈W)] :
    countIn W y = ((Finset.univ.filter (fun v => y v∈W)).card : ℝ) := by
  classical
  unfold countIn
  calc
    _ = ∑ v : Fin N, (if y v∈W then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : y v∈W <;> simp [h]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem fan_count {j : ℕ} (x : Fin n → X) (P R G W : Fin j → Set X)
    (sep : Pairwise (Function.onFun Disjoint G)) (incl : ∀ i, P i⊆G i ∧ R i⊆G i)
    (disjoint : ∀ i k, Disjoint (W i) (G k)) (phase : Fin n → ℝ)
    (unique : ∀ i, {v | x v∈W i}.InjOn phase)
    (cells : Finset (Finset (Fin n))) (geom : Realizes x P R G W phase cells)
    {q t : ℝ} (t1 : 1≤t) (rear : q≤CurveSimultaneous.rearCount P R G x)
    (front : ∀ i, t<countIn (W i) x) : q*(t-1) ≤ cells.card := by
  classical
  let S := Finset.univ.filter (fun i => x∈successful n (P i) (R i) (G i))
  let B (i : S) := Finset.univ.filter (fun v : Fin n => x v∈W i)
  let m (i : S) := (B i).card-1
  have success (i : S) : x∈successful n (P i) (R i) (G i) := (Finset.mem_filter.mp i.property).2
  choose p hp using fun i : S => mem_iUnion.mp (success i)
  let a (i : S) := (p i : Pair n).val.1
  let b (i : S) := (p i : Pair n).val.2
  have hr (i : S) : x (a i)∈G i ∧ x (b i)∈G i := by
    have ne : b i≠a i := (Finset.mem_offDiag.mp (p i).property).2.2.symm
    exact ⟨(incl i).1 (by simpa [coordinate,a] using hp i (a i) (mem_univ _)),
      (incl i).2 (by simpa [coordinate,ne,a,b] using hp i (b i) (mem_univ _))⟩
  have card (i : S) : ((B i).card:ℝ) = countIn (W i) x := (count_filter x (W i)).symm
  have size (i : S) : (B i).card=m i+1 := by
    have pos : 0<((B i).card:ℝ) := (by linarith [front i,card i])
    have : 0<(B i).card := by exact_mod_cast pos
    dsimp [m]; omega
  have ui (i : S) : ((B i):Set (Fin n)).InjOn phase := (unique i).mono (by simp [B])
  choose f cov mono adj using fun i : S => sorted_window (B i) phase (ui i) (size i)
  have wf (i : S) (k) : x (f i k)∈W i := by
    have : f i k ∈ (B i:Set (Fin n)) := cov i ▸ mem_range_self k
    exact (Finset.mem_filter.mp this).2
  have out (i : S) (k) (v : S) : x (f i k)∉G v := fun h => Set.disjoint_left.mp (disjoint i v) (wf i k) h
  have member (i : S) (k : Fin (m i)) : quartet (a i) (b i) (f i k.castSucc) (f i k.succ)∈cells := by
    apply geom i (p i) (hp i) _ _ (wf i _) (wf i _) (mono i Fin.castSucc_lt_succ)
    intro w hw h₁ h₂
    apply adj i k.val (by omega) w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩) h₁ h₂
  have cardLe := common_card x (fun i : S => G i) (fun i j ne => sep (fun e => ne (Subtype.ext e))) a b hr m f
    (fun i => fun u v eq => (mono i).injective (congrArg phase eq)) out cells member
  have rearEq : CurveSimultaneous.rearCount P R G x = (S.card:ℝ) := by
    unfold CurveSimultaneous.rearCount
    calc
      _ = ∑ i : Fin j, (if x∈successful n (P i) (R i) (G i) then (1:ℝ) else 0) :=
        Finset.sum_congr rfl (fun i _ => by by_cases h : x∈successful n (P i) (R i) (G i) <;> simp [h])
      _ = _ := by rw [← Finset.sum_filter]; simp [S]
  calc
    _ ≤ (S.card:ℝ)*(t-1) := mul_le_mul_of_nonneg_right (rear.trans_eq rearEq) (by linarith)
    _ = ∑ _i : S, (t-1) := by simp; ring
    _ ≤ ∑ i : S, (m i:ℝ) := Finset.sum_le_sum (fun i _ => by
      have e : ((B i).card:ℝ)=(m i:ℝ)+1 := by exact_mod_cast size i
      linarith [front i,card i])
    _ ≤ _ := by exact_mod_cast cardLe

theorem high_probability [MeasurableSpace X] {j : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (hn : 2 ≤ n) (P R G W : Fin j → Set X) (separate : Pairwise (Function.onFun Disjoint G))
    (meas : ∀ i, MeasurableSet (P i) ∧ MeasurableSet (R i) ∧ MeasurableSet (G i) ∧ MeasurableSet (W i))
    (sep : ∀ i, Disjoint (P i) (R i) ∧ P i ⊆ G i ∧ R i ⊆ G i)
    (disjoint : ∀ i k, Disjoint (W i) (G k))
    {a A t q : ℝ} (ha : 0≤a) (small : 2*A ≤ n)
    (masses : ∀ i, a/n ≤ μ.real (P i) ∧ a/n ≤ μ.real (R i) ∧ μ.real (G i) ≤ A/n ∧
      2*t ≤ (1-Real.exp (-1))*n*μ.real (W i))
    (hq : 0≤q) (ht : 1≤t) (mean : 2*q ≤ j*(a^2/2*Real.exp (-2*A))) (scale : q ≤ 4*n)
    (phase : (Fin n → X) → Fin n → ℝ) (cells : (Fin n → X) → Finset (Finset (Fin n)))
    (physical : ∀ᵐ x ∂sampleLaw μ n, (∀ i, {v | x v∈W i}.InjOn (phase x)) ∧
      Realizes x P R G W (phase x) (cells x)) :
    (sampleLaw μ n).real {x | ((cells x).card:ℝ) < q*(t-1)} ≤
      Real.exp (-q^2/(16*n))+j*Real.exp (-t) := by
  obtain ⟨good,_,fail,inside⟩ :=
    CurveSimultaneous.simultaneous_event μ hn P R G W separate meas sep ha small masses hq mean scale
  have sub : {x | ((cells x).card:ℝ) < q*(t-1)} ≤ᵐ[sampleLaw μ n] goodᶜ := by
    filter_upwards [physical] with x phys
    intro bad hg
    exact (not_lt_of_ge (fan_count x P R G W separate (fun i => (sep i).2) disjoint (phase x)
      phys.1 (cells x) phys.2 ht (inside x hg).1.le (inside x hg).2)) bad
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans fail

end Crossings.CurveSimultaneousQuartets
