-- The density bound for labelled sites and the translation from sites to displacements.
import Crossings.VolumeIntegral

noncomputable section

namespace Crossings.VolumeLaw

open Set MeasureTheory MeasureTheory.Measure Metric
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem iid_domination (ν : Measure E) [IsProbabilityMeasure ν] (M : ℝ≥0) (hM : ν ≤ M • volume)
    (n : ℕ) : Occupancy.sampleLaw ν n ≤ M^n • (volume : Measure (Fin n → E)) := by
  induction n with
  | zero =>
    rw [pow_zero,one_smul]
    change Measure.pi (fun _ : Fin 0 => ν) ≤ Measure.pi (fun _ : Fin 0 => volume)
    rw [Measure.pi_of_empty _ 0,Measure.pi_of_empty _ 0]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) 0
    have p := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm e
    have v := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure E)) 0).symm e
    have h : ν.prod (Occupancy.sampleLaw ν n) ≤ M^(n+1) • (volume : Measure E).prod
          (volume : Measure (Fin n → E)) := by
      simpa only [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,pow_succ] using
        Measure.prod_mono hM ih
    have h' := Measure.map_mono h e.symm.measurable
    rw [Measure.map_smul _ e.symm.measurable.aemeasurable,p.map_eq] at h'
    exact h'.trans_eq (congrArg (fun u => M^(n+1) • u) v.map_eq)

theorem site_density (ν : Measure E) [IsProbabilityMeasure ν] (M : ℝ≥0) (upper : ν ≤ M • volume)
    (j : ℕ) : ν.prod (Occupancy.sampleLaw ν j) ≤ M^(j+1) • (volume : Measure E).prod
      (volume : Measure (Fin j → E)) := by
  simpa only [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,pow_succ] using
    Measure.prod_mono upper (iid_domination ν M upper j)

def locations {j : ℕ} (p : E × (Fin j → E)) : E × (Fin j → E) :=
  (p.1,fun i => p.1+p.2 i)

theorem shear (j : ℕ) : MeasurePreserving (locations (E:=E) (j:=j))
    ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) := by
  apply (MeasurePreserving.id (volume : Measure E)).skew_product
    (g:=fun (x : E) (z : Fin j → E) i => x+z i)
  · exact Measurable.of_eval fun i => measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)
  · exact .of_forall fun x => (measurePreserving_add_left (volume : Measure (Fin j → E)) (fun _ => x)).map_eq

theorem tail_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Set (X × Y)} (meas : MeasurableSet T) :
    (μ.prod ν).real T = ∫ p, ν.real (Prod.mk p ⁻¹' T) ∂μ := by
  classical
  rw [← integral_indicator_one meas,integral_prod]
  · apply integral_congr_ae
    filter_upwards with x
    change (∫ y, T.indicator (fun _ => (1:ℝ)) (x,y) ∂ν) = _
    rw [← integral_indicator_one (μ:=ν) (measurable_prodMk_left meas)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : (x,y) ∈ T <;> simp [Set.indicator,Set.mem_preimage,h]
  · exact (integrable_const 1).indicator meas

theorem candidate_probability {k : ℕ} (hd : Module.finrank ℝ E = k+1)
    {K : Set E} (compact : IsCompact K) (conv : Convex ℝ K) {A m : ℝ}
    (hA : 0 < A) (hm : 0 < m) {M : ℝ≥0} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ (N : ℕ) {b ℓ : ℝ} (a e : E), ‖e‖=1 → 0 ≤ ℓ →
    let n := (N:ℝ)+(k+2:ℕ)
    A ≤ n^(1/((k+1:ℕ):ℝ))*b → segment ℝ a (a+ℓ • e) ⊆ K →
    (∀ y ∈ segment ℝ a (a+ℓ • e), ∀ w ∈ frontier K, b ≤ dist w y) →
    ∀ (ν : Measure E) [IsProbabilityMeasure ν], ν ≤ M • volume →
    (∀ W ⊆ K, MeasurableSet W → m*volume.real W ≤ ν.real W) →
    ∀ T : Set ((E × (Fin (k+1) → E)) × (Fin N → E)), MeasurableSet T →
    (∀ p ∈ T, VolumeCandidate.certified K (segment ℝ a (a+ℓ • e)) p.1.1
      (fun i => p.1.2 i-p.1.1) p.2) →
    n^(k+2)*((ν.prod (Occupancy.sampleLaw ν (k+1))).prod (Occupancy.sampleLaw ν N)).real T
      ≤ C*ℓ*n^(1/((k+1:ℕ):ℝ)) := by
  classical
  obtain ⟨D,hD,bound⟩ := VolumeIntegral.integrated_candidates hd compact.isClosed conv hA hm
  have hpos : 0 < (M:ℝ) := hM
  refine ⟨(M:ℝ)^(k+2)*D,by positivity,?_⟩
  intro N b ℓ a e he hℓ n clearance inside margin ν _ upper lower T meas valid
  let Y := Fin (k+1) → E
  let μ := (volume : Measure E).prod (volume : Measure Y)
  let F := fun p : E × Y => (Occupancy.sampleLaw ν N).real (Prod.mk p ⁻¹' T)
  let B := K ×ˢ univ.pi (fun _ : Fin (k+1) => K)
  have hB : IsCompact B := compact.prod (isCompact_univ_pi fun _ => compact)
  have hF : Measurable F := (measurable_measure_prodMk_left meas).ennreal_toReal
  have support : ∀ x ∉ B, F x=0 := by
    intro p hp
    have empty : Prod.mk p ⁻¹' T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have h := valid (p,ω) hω
      exact hp ⟨h.2.1,fun i _ => by simpa using h.2.2.1 i⟩
    simp [F,empty]
  have hi : Integrable F μ := by
    have maj : Integrable (B.indicator (fun _ => (1:ℝ))) μ :=
      (integrableOn_const hB.measure_lt_top.ne).integrable_indicator hB.isClosed.measurableSet
    apply maj.mono' hF.aestronglyMeasurable
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [hx,F,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    · simp [hx,support x hx]
  have sh := shear (E:=E) (k+1)
  have compint : (∫ x, F x ∂μ) = ∫ x, F (locations x) ∂μ := by
    calc
      _ = ∫ x, F x ∂Measure.map locations μ := by rw [sh.map_eq]
      _ = _ := integral_map sh.measurable.aemeasurable hF.aestronglyMeasurable
  let P := fun (z : Y) (x : E) => Prod.mk (locations (x,z)) ⁻¹' T
  have certified (z : Y) (x : E) (ω : Fin N → E) (hw : ω ∈ P z x) :
      VolumeCandidate.certified K (segment ℝ a (a+ℓ • e)) x z ω := by
    simpa [locations] using valid (locations (x,z),ω) hw
  have eq : (∫ x, F x ∂μ) = ∫ z, ∫ x, (Occupancy.sampleLaw ν N).real (P z x) := by
    rw [compint]
    exact integral_prod_symm _ (sh.integrable_comp_of_integrable hi)
  have dom := integral_mono_measure (site_density ν M upper (k+1))
      (f:=F) (.of_forall fun _ => measureReal_nonneg) hi.smul_measure_nnreal
  rw [integral_smul_nnreal_measure] at dom
  have lim := bound N a e he hℓ clearance inside margin ν lower P certified
  rw [tail_integral _ _ meas]
  change n^(k+2)*(∫ p, F p ∂ν.prod (Occupancy.sampleLaw ν (k+1))) ≤ _
  have nn : 0 ≤ n := by dsimp [n]; positivity
  calc
    _ ≤ n^(k+2)*((M:ℝ)^(k+2)*(∫ x, F x ∂μ)) :=
      mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_pow,NNReal.smul_def,smul_eq_mul] using dom)
        (pow_nonneg nn _)
    _ = (M:ℝ)^(k+2)*(n^(k+2)*∫ z, ∫ x, (Occupancy.sampleLaw ν N).real (P z x)) := by rw [eq]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left lim (pow_nonneg hpos.le _)).trans_eq (by ring)

end Crossings.VolumeLaw
