-- Integrating the crossing and empty-ball factors over the displacement tuple.
import Crossings.FacetExtrusion
import Crossings.VolumeRadial
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section

namespace Crossings.VolumeDisplacements

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped Pointwise InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev model (k : ℕ) := EuclideanSpace ℝ (Fin k)

def unitVolume (k : ℕ) : ℝ := (volume : Measure (model k)).real (ball 0 1)

private theorem unit_volume_eq {k : ℕ} (hd : Module.finrank ℝ E = k) :
    (volume : Measure E).real (ball 0 1) = unitVolume k := by
  subst k
  let f := (stdOrthonormalBasis ℝ E).repr
  have hp := f.measurePreserving.measure_preimage (s:=ball 0 1) measurableSet_ball.nullMeasurableSet
  change (volume : Measure E).real _ = (volume : Measure (model _)).real _
  apply congrArg ENNReal.toReal
  convert hp using 2
  ext w
  simp [mem_ball,dist_zero_right,f]

def facet {k : ℕ} (z : Fin (k+1) → E) : Set E :=
  convexHull ℝ (insert 0 (range fun i : Fin k => z i.castSucc))

theorem facet_offsets_le {k : ℕ} (hd : Module.finrank ℝ E = k+1)
    (a e : E) (he : ‖e‖ = 1) {ℓ : ℝ} (hl : 0 ≤ ℓ) (z : Fin (k+1) → E) (hz : 0 < ‖z‖) :
    volume.real (segment ℝ a (a+ℓ • e) - facet z) ≤ ℓ * unitVolume k * ‖z‖^k := by
  classical
  let W := Submodule.span ℝ (range fun i : Fin k => z i.castSucc)
  have hW : W ≠ ⊤ := by
    intro top
    have := finrank_le_of_span_eq_top top
    simp [hd] at this
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Wᗮ ≠ ⊥ from fun h => hW (Submodule.orthogonal_eq_bot_iff.mp h))
  let L := innerSL ℝ v
  have hL : L ≠ 0 := by
    intro eq
    have h := DFunLike.congr_fun eq v
    exact hne (inner_self_eq_zero.mp h)
  have subW : facet z ⊆ W := by
    apply convexHull_min _ W.convex
    exact insert_subset W.zero_mem Submodule.subset_span
  have orth (x : E) (hx : x ∈ facet z) : L x = 0 :=
    (real_inner_comm x v).trans (hv x (subW hx))
  have compact : IsCompact (facet z) := ((finite_range _).insert _).isCompact_convexHull ℝ
  have enclosed : facet z ⊆ closedBall (0:E) ‖z‖ := by
    apply convexHull_min _ (convex_closedBall ..)
    refine insert_subset (mem_closedBall_self (norm_nonneg _)) ?_
    rintro _ ⟨i,rfl⟩
    simpa only [mem_closedBall,dist_zero_right] using norm_le_pi_norm z i.castSucc
  let T := FacetExtrusion.transverse e
  have hneE : e ≠ 0 := fun h => by simp [h] at he
  let : Fact (Module.finrank ℝ E = k+1) := ⟨hd⟩
  have hT : Module.finrank ℝ T = k := Submodule.finrank_orthogonal_span_singleton hneE
  have hproj : T.orthogonalProjectionOnto '' facet z ⊆ closedBall 0 ‖z‖ := by
    rintro _ ⟨x,hx,rfl⟩
    have hn : ‖x‖ ≤ ‖z‖ := by simpa only [mem_closedBall,dist_zero_right] using enclosed hx
    simpa only [mem_closedBall,dist_zero_right] using (T.norm_orthogonalProjectionOnto_apply_le x).trans hn
  rw [measureReal_def,FacetExtrusion.volume_segment_sub_facet _ compact L hL 0 orth a e he ℓ hl,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hl]
  have hvol := measureReal_mono (μ:=volume) hproj measure_closedBall_lt_top.ne
  rw [addHaar_real_closedBall volume _ hz.le,hT,unit_volume_eq hT] at hvol
  exact (mul_le_mul_of_nonneg_left hvol hl).trans_eq (by ring)

def kernel (k : ℕ) (n c b : ℝ) (t : ℝ) : ℝ := t^k*Real.exp (-(c*n*t*(min t b)^k))

theorem integrated_kernel {k : ℕ} (hd : Module.finrank ℝ E = k+1)
    {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ {n b : ℝ}, 0 < n → A ≤ n^(1/((k+1:ℕ):ℝ))*b →
      n^(k+2) * (∫ z : Fin (k+1) → E, kernel k n c b ‖z‖) ≤ C*n^(1/((k+1:ℕ):ℝ)) := by
  classical
  let X := Fin (k+1) → E
  let d₂ := (k+1)*(k+1)
  have rank : Module.finrank ℝ X = d₂ := by simp [X,d₂,Module.finrank_pi_fintype,hd]
  have pos : 0 < d₂ := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  let : Nontrivial X := (Module.finrank_pos_iff (R:=ℝ)).1 (rank ▸ pos)
  let p := d₂-1+k
  have degree : p+2=(k+1)*(k+2) := by
    have step : d₂-1+1=d₂ := Nat.sub_add_cancel pos
    dsimp [p]; rw [show (k+1)*(k+2) = d₂+(k+1) by dsimp [d₂]; ring]; omega
  let B := (volume : Measure X).real (ball 0 1)
  have hB : 0 < B := ENNReal.toReal_pos (isOpen_ball.measure_pos
    (μ:=(volume : Measure X)) (nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
  refine ⟨(d₂:ℝ)*B*VolumeRadial.constant p k c A,
    mul_pos (mul_pos (by exact_mod_cast pos) hB) (VolumeRadial.constant_pos _ _ hc hA),?_⟩
  intro n b hn margin
  have scale := VolumeRadial.integral_on_scales p k degree hn hA hc margin measurableSet_Ioi
    (Subset.rfl : Ioi (0:ℝ) ⊆ Ioi 0)
  rw [integral_fun_norm_addHaar (volume : Measure X) (kernel k n c b)]
  simp only [rank,nsmul_eq_mul,smul_eq_mul]
  have integrands (r : ℝ) : r^(d₂-1)*kernel k n c b r=r^p*Real.exp (-(c*n*r*(min r b)^k)) := by
    dsimp [p,kernel]; rw [pow_add]; ring
  simp_rw [integrands]
  have h := mul_le_mul_of_nonneg_left scale (mul_nonneg (show 0 ≤ (d₂:ℝ) by positivity) hB.le)
  simpa only [B,mul_assoc,mul_comm,mul_left_comm] using h

end Crossings.VolumeDisplacements
