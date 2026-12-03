-- The volume-sampling estimate, including the boundary margin at the spacing scale.
import Crossings.VolumeLabels

noncomputable section

namespace Crossings.VolumeTheorem

open Set Metric MeasureTheory RegularTheorem WindowWalk VolumeWalkFacets
open scoped NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def Density (K : Set E) (ν : Measure E) (m M : ℝ) : Prop :=
  ν Kᶜ = 0 ∧ ∀ W ⊆ K, MeasurableSet W →
    m * (volume.real W / volume.real K) ≤ ν.real W ∧
    ν.real W ≤ M * (volume.real W / volume.real K)

def disjointInteriors {k : ℕ} {K : Set E} (rule : Selection K k) : Prop :=
  ∀ n ω, ω ∈ samplesIn K n → (rule.cells n ω : Set (Finset E)).Pairwise
    (fun s t => Disjoint (interior (simplex s)) (interior (simplex t)))

private theorem density_le {K : Set E} (compact : IsCompact K)
    (ν : Measure E) [IsProbabilityMeasure ν] (M : ℝ≥0) (supp : ν Kᶜ=0)
    (hM : ∀ W ⊆ K, MeasurableSet W → ν.real W ≤ M*volume.real W) : ν ≤ M • volume := by
  apply Measure.le_iff.mpr
  intro W meas
  let T := W ∩ K
  have hT : MeasurableSet T := meas.inter compact.isClosed.measurableSet
  have finite : volume T ≠ ⊤ := measure_ne_top_of_subset inter_subset_right compact.measure_lt_top.ne
  have finite' : (M • (volume : Measure E)) T ≠ ⊤ := by
    rw [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]; exact ENNReal.mul_ne_top (by simp) finite
  have le : ν T ≤ (M • (volume : Measure E)) T := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top ν T) finite').mp
    change ν.real T ≤ (M • (volume : Measure E)).real T
    simpa only [measureReal_nnreal_smul_apply] using hM T inter_subset_right hT
  exact (measure_inter_conull (s:=W) supp).symm.le.trans (le.trans (measure_mono inter_subset_left))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem direction (a b : E) [Nontrivial E] : ∃ e : E, ‖e‖=1 ∧ a+dist a b • e=b := by
  by_cases h : a=b
  · obtain ⟨e,he⟩ := exists_norm_eq E (c:=1) zero_le_one
    exact ⟨e,he,by simp [h]⟩
  have pos := dist_pos.mpr h
  have eq : ‖b-a‖=dist a b := by rw [← dist_eq_norm,dist_comm]
  refine ⟨(dist a b)⁻¹ • (b-a),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),eq,inv_mul_cancel₀ pos.ne']
  · rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]; abel

theorem proposition_2_1 {k : ℕ} (hd : Module.finrank ℝ E = k+1) {K : Set E}
    (compact : IsCompact K) (conv : Convex ℝ K) (solid : (interior K).Nonempty)
    {A m M : ℝ} (hA : 0<A) (hm : 0<m) (hM : 0<M) :
    ∃ C > (0:ℝ), ∀ (n : ℕ), 1≤n → ∀ (a b : E), segment ℝ a b ⊆ K →
    (∀ y ∈ segment ℝ a b, ∀ w ∈ frontier K, A/(n:ℝ)^(1/((k+1:ℕ):ℝ)) ≤ dist w y) →
    ∀ (ν : Measure E) [IsProbabilityMeasure ν], Density K ν m M →
    ∀ rule : Selection K (k+1), disjointInteriors rule →
      expected rule ν n a b ≤ 1+C*dist a b*(n:ℝ)^(1/((k+1:ℕ):ℝ)) := by
  classical
  have vol : 0 < (volume : Measure E).real K :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume solid).ne' compact.measure_lt_top.ne
  let M' : ℝ≥0 := ⟨M/volume.real K,(div_pos hM vol).le⟩
  have Mpos : 0 < M' := div_pos hM vol
  obtain ⟨C,hC,bound⟩ := VolumeLabels.probability_of_label hd compact conv hA (div_pos hm vol) Mpos
  refine ⟨C,hC,?_⟩
  intro n hn a b inside far ν prob law rule tri
  let : Nontrivial E := (Module.finrank_pos_iff (R:=ℝ)).mp (hd ▸ Nat.succ_pos k)
  obtain ⟨e,he,rfl'⟩ := direction a b
  have scale : 0 < (n:ℝ)^(1/((k+1:ℕ):ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  let clearance := A/(n:ℝ)^(1/((k+1:ℕ):ℝ))
  have cl : A ≤ (n:ℝ)^(1/((k+1:ℕ):ℝ))*clearance := by dsimp [clearance]; field_simp; rfl
  have l (W : Set E) (sub : W ⊆ K) (meas : MeasurableSet W) : (m/volume.real K)*volume.real W ≤ ν.real W := by
    simpa only [div_mul_eq_mul_div,mul_div_assoc] using (law.2 W sub meas).1
  have u : ν ≤ M' • volume := density_le compact ν M' law.1 (by
    intro W sub meas
    change ν.real W ≤ M/volume.real K*volume.real W
    simpa only [div_mul_eq_mul_div,mul_div_assoc] using (law.2 W sub meas).2)
  have lim := bound n a e he (dist_nonneg (x:=a) (y:=b)) cl
  rw [rfl'] at lim
  have p := lim inside far ν u l
  have closed : IsClosed (segment ℝ a b) := by
    rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed
  have le := (expected_le_label_sum hd rule ν compact.isClosed.measurableSet law.1
    ((ae_samplesIn ν law.1 n).mono fun ω h => tri n ω h) a b
    (VolumeLabels.measurable_label hd compact.isClosed closed)).2
  apply le.trans
  refine add_le_add le_rfl ?_
  let R := C*dist a b*(n:ℝ)^(1/((k+1:ℕ):ℝ))
  have npos : (0:ℝ) < (n:ℝ)^(k+2) := pow_pos (by exact_mod_cast hn) _
  calc
    _ ≤ ∑ _ : Fin (k+2) → Fin n, R/(n:ℝ)^(k+2) :=
      Finset.sum_le_sum fun F _ => (le_div_iff₀ npos).mpr (by simpa only [mul_comm] using p F)
    _ = R := by simp [nsmul_eq_mul]; field_simp

theorem compact_interior {k : ℕ} (hd : Module.finrank ℝ E = k+1) {K Q : Set E}
    (compact : IsCompact K) (conv : Convex ℝ K) (solid : (interior K).Nonempty)
    (hQ : IsCompact Q) (inside : Q ⊆ interior K) {m M : ℝ} (hm : 0<m) (hM : 0<M) :
    ∃ C > (0:ℝ), ∀ (n : ℕ), 1≤n → ∀ (a b : E), segment ℝ a b ⊆ Q →
    ∀ (ν : Measure E) [IsProbabilityMeasure ν], Density K ν m M →
    ∀ rule : Selection K (k+1), disjointInteriors rule →
      expected rule ν n a b ≤ 1+C*dist a b*(n:ℝ)^(1/((k+1:ℕ):ℝ)) := by
  obtain ⟨A,hA,padded⟩ := hQ.exists_thickening_subset_open isOpen_interior inside
  obtain ⟨C,hC,bound⟩ := proposition_2_1 hd compact conv solid hA hm hM
  refine ⟨C,hC,?_⟩
  intro n hn a b seg
  apply bound n hn a b (seg.trans (inside.trans interior_subset))
  intro y hy w hw
  have dist : A ≤ dist w y := le_of_not_gt fun h =>
    hw.2 (padded (mem_thickening_iff.mpr ⟨y,seg hy,h⟩))
  exact (div_le_self hA.le (Real.one_le_rpow (by exact_mod_cast hn) (by positivity))).trans dist

end Crossings.VolumeTheorem
