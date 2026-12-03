-- Integrating the probability of a labelled simplex and a specified facet.
import Crossings.VolumeCandidate

noncomputable section

namespace Crossings.VolumeIntegral

open Set Metric MeasureTheory MeasureTheory.Measure Crossings.VolumeDisplacements Crossings.VolumeCandidate
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integrable_kernel {k : ℕ} (hd : Module.finrank ℝ E = k+1)
    {c n b : ℝ} (hc : 0 < c) (hn : 0 < n) (hb : 0 < b) :
    Integrable (fun z : Fin (k+1) → E => kernel k n c b ‖z‖) := by
  let X := Fin (k+1) → E
  let d₂ := (k+1)*(k+1)
  have rank : Module.finrank ℝ X = d₂ := by simp [X,d₂,Module.finrank_pi_fintype,hd]
  let : Nontrivial X := (Module.finrank_pos_iff (R:=ℝ)).mp
    (rank ▸ Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
  apply (integrable_fun_norm_addHaar (volume : Measure X)).2
  simpa only [rank,kernel,smul_eq_mul,pow_add,mul_assoc] using
    VolumeRadial.integrable_profile (d₂-1+k) k hc hn hb

theorem anchor_integral {k N : ℕ} (hd : Module.finrank ℝ E = k+1)
    {K : Set E} (closedK : IsClosed K) (conv : Convex ℝ K) (a e : E) (he : ‖e‖=1)
    {ℓ b m : ℝ} (hℓ : 0 ≤ ℓ) (hb : 0 < b) (hm : 0 < m)
    (inside : segment ℝ a (a+ℓ • e) ⊆ K)
    (margin : ∀ y ∈ segment ℝ a (a+ℓ • e), ∀ w ∈ frontier K, b ≤ dist w y)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (density : ∀ W ⊆ K, MeasurableSet W → m*volume.real W ≤ ν.real W)
    (z : Fin (k+1) → E) (P : E → Set (Fin N → E))
    (valid : ∀ x ω, ω ∈ P x → certified K (segment ℝ a (a+ℓ • e)) x z ω) :
    (∫ x, (Occupancy.sampleLaw ν N).real (P x)) ≤ ℓ * unitVolume k * Real.exp (k+2:ℕ) *
      kernel k ((N:ℝ)+(k+2:ℕ)) (voidCoefficient E k m) b ‖z‖ := by
  classical
  let S := segment ℝ a (a+ℓ • e)
  let n := (N:ℝ)+(k+2:ℕ)
  let c := voidCoefficient E k m
  let w := Real.exp (k+2:ℕ) * Real.exp (-(c*n*‖z‖*(min ‖z‖ b)^k))
  have hw : 0 ≤ w := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hcmp (x) := fiber hd closedK conv inside hm.le hb margin ν density x z (valid x)
  by_cases hz : 0 < ‖z‖
  · let T := S-facet z
    have hs : IsCompact S := by dsimp [S]; rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
    have cf : IsCompact (facet z) := ((finite_range _).insert _).isCompact_convexHull ℝ
    have repr : T = (fun u : E × E => u.1-u.2) '' (S ×ˢ facet z) := by
      ext w
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        exact ⟨x,hx,y,hy,rfl⟩
    have compact : IsCompact T := by rw [repr]; exact (hs.prod cf).image (by fun_prop)
    have hvol := facet_offsets_le hd a e he hℓ z hz
    have hi : Integrable (T.indicator (fun _ => w)) := (integrableOn_const compact.measure_lt_top.ne).integrable_indicator compact.isClosed.measurableSet
    calc
      _ ≤ ∫ x, T.indicator (fun _ => w) x := integral_mono_of_nonneg
        (.of_forall (fun _ => measureReal_nonneg)) hi (.of_forall hcmp)
      _ = volume.real T*w := by rw [integral_indicator_const _ compact.isClosed.measurableSet,smul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hvol hw).trans_eq (by dsimp [w,kernel,n,c]; ring)
  · have empty (x : E) : P x=∅ := eq_empty_iff_forall_notMem.mpr
      (fun ω h => hz (norm_pos_of_span hd z (valid x ω h).1))
    simp_rw [empty,measureReal_empty,integral_zero]
    dsimp [kernel,unitVolume]; positivity

theorem integrated_candidates {k : ℕ} (hd : Module.finrank ℝ E = k+1)
    {K : Set E} (closedK : IsClosed K) (conv : Convex ℝ K) {A m : ℝ}
    (hA : 0 < A) (hm : 0 < m) :
    ∃ C > (0:ℝ), ∀ (N : ℕ) {b ℓ : ℝ} (a e : E), ‖e‖=1 → 0 ≤ ℓ →
    let n := (N:ℝ)+(k+2:ℕ)
    A ≤ n^(1/((k+1:ℕ):ℝ))*b → segment ℝ a (a+ℓ • e) ⊆ K →
    (∀ y ∈ segment ℝ a (a+ℓ • e), ∀ w ∈ frontier K, b ≤ dist w y) →
    ∀ (ν : Measure E) [IsProbabilityMeasure ν], (∀ W ⊆ K, MeasurableSet W → m*volume.real W ≤ ν.real W) →
    ∀ (P : (Fin (k+1) → E) → E → Set (Fin N → E)),
    (∀ z x ω, ω ∈ P z x → certified K (segment ℝ a (a+ℓ • e)) x z ω) →
    n^(k+2) * (∫ z, ∫ x, (Occupancy.sampleLaw ν N).real (P z x)) ≤ C*ℓ*n^(1/((k+1:ℕ):ℝ)) := by
  let c := voidCoefficient E k m
  have hc : 0 < c := coefficient_pos _ hm
  obtain ⟨D,hD,bound⟩ := integrated_kernel hd hA hc
  have hu : 0 < unitVolume k := ENNReal.toReal_pos (isOpen_ball.measure_pos
    (μ:=(volume : Measure (model k))) (nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
  refine ⟨unitVolume k * Real.exp (k+2:ℕ)*D,by positivity,?_⟩
  intro N b ℓ a e he hℓ n margin hs hdist ν _ density P valid
  have hn : 0 < n := by dsimp [n]; positivity
  have hb : 0 < b := pos_of_mul_pos_right (hA.trans_le margin) (Real.rpow_pos_of_pos hn _).le
  let W := ℓ*unitVolume k*Real.exp (k+2:ℕ)
  have hw : 0 ≤ W := by dsimp [W]; positivity
  have hi := (integrable_kernel hd hc hn hb).const_mul W
  have hint := integral_mono_of_nonneg (.of_forall (fun z => integral_nonneg
    (fun x => (measureReal_nonneg : 0 ≤ (Occupancy.sampleLaw ν N).real (P z x))))) hi
    (.of_forall (fun z => anchor_integral hd closedK conv a e he hℓ hb hm hs hdist ν density z _ (valid z)))
  rw [integral_const_mul] at hint
  calc
    _ ≤ n^(k+2)*(W*∫ z : Fin (k+1) → E, kernel k n c b ‖z‖) :=
      mul_le_mul_of_nonneg_left hint (pow_nonneg hn.le _)
    _ = W*(n^(k+2)*∫ z : Fin (k+1) → E, kernel k n c b ‖z‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (bound hn margin) hw).trans_eq (by dsimp [W]; ring)

end Crossings.VolumeIntegral
