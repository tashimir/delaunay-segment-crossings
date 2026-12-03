-- Used in linear growth across families of parallel slices.
import Crossings.SliceWitnessPatches
import Crossings.SliceFrame

noncomputable section

namespace Crossings.SliceWitnessFamily

open Set Metric MeasureTheory Crossings.ChartMass Crossings.SliceEnclosure
open scoped Topology ENNReal

theorem finite_floor {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0<f i) :
    ∃ r > (0:ℝ), ∀ i, r≤f i := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ r>(0:ℝ), ∀ i∈s, r≤f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | insert i s hn ih =>
      obtain ⟨r,hr,le⟩ := ih
      exact ⟨min (f i) r,lt_min (hf i) hr,by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact min_le_left ..
        · exact (min_le_right ..).trans (le j hj)⟩
  obtain ⟨r,hr,h⟩ := aux Finset.univ
  exact ⟨r,hr,fun i => h _ (Finset.mem_univ i)⟩

variable {W U E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "H" => μH[(Module.finrank ℝ (ℝ × W):ℝ)]

theorem local_family {V : Set E} (q₀ : E) (x : E →L[ℝ] ℝ) (y : E →L[ℝ] U)
    (F : Finset U) (physical : ∀ w∈F, ∃ p:V, x p=x q₀ ∧ y p-y q₀=w)
    (charts : ∀ p:V, x p=x q₀ → ∃ c : PatchChart (ℝ×W) V,
      p ∈ c.parametrization.target ∧ ∀ z ∈ c.parametrization.source, x (c.parametrization z:E)=z.1)
    {I : Set ℝ} (openI : IsOpen I) (inside : x q₀ ∈ I)
    {ε : ℝ} (he : 0<ε) (e1 : ε≤1) :
    ∃ N : Set E, IsOpen N ∧ q₀∈N ∧ ∃ τ > (0:ℝ), ∃ c > (0:ℝ), ∀ q∈N,
      ∀ t : ℝ, 0<t → t≤τ →
      ∃ P : Finset (Set V), P.card ≤ 2*F.card ∧
        (∀ A∈P, MeasurableSet A ∧ c*t ≤ (H : Measure V).real A ∧ ∀ p∈A, x (p:E) ∈ I) ∧
        ∀ S : Set E, (∀ A∈P, ∃ p∈A, (p:E)∈S) →
          ∀ a∈({-1,1}:Set ℝ), ∀ w∈F, ∃ p∈S,
              ‖(a,w)-scaled x.toLinearMap y.toLinearMap q t p‖ ≤ ε := by
  classical
  obtain ⟨η,hη,ballI⟩ := Metric.mem_nhds_iff.mp (openI.mem_nhds inside)
  choose p xp yp using fun w : F => physical w w.property
  choose chart chartmem axial using fun w : F => charts (p w) (xp w)
  choose r hr m hm rows using fun w : F =>
    Crossings.SliceWitnessPatches.rows_at_generator (p w) q₀ x y (xp w)
      (chart w) (chartmem w) (axial w) he
  obtain ⟨r₀,hr₀,rle⟩ := finite_floor r hr
  obtain ⟨m₀,hm₀,mle⟩ := finite_floor m hm
  let τ := min (r₀/2) (η/4)
  have hτ : 0<τ := lt_min (half_pos hr₀) (by positivity)
  let N := x ⁻¹' ball (x q₀) τ ∩ y ⁻¹' ball (y q₀) (ε/2)
  refine ⟨N,(isOpen_ball.preimage x.continuous).inter (isOpen_ball.preimage y.continuous),
    ⟨mem_ball_self hτ,mem_ball_self (half_pos he)⟩,τ,hτ,m₀,hm₀,?_⟩
  intro q hq t ht htτ
  have hqx : |x q-x q₀|<τ := hq.1
  have hqy : ‖y q-y q₀‖<ε/2 := by
    simpa only [mem_preimage, mem_ball, dist_eq_norm] using hq.2
  have hsmall : τ < r₀ := (min_le_left ..).trans_lt (half_lt_self hr₀)
  let sgn (j : Bool) : ℝ := if j then 1 else -1
  have signok (j : Bool) : sgn j ∈ ({-1,1}:Set ℝ) := by cases j <;> simp [sgn]
  choose A measurable mass near using fun i : Bool×F =>
    rows i.2 q (hqx.trans_le (hsmall.le.trans (rle _))) hqy t ht
      (htτ.trans_lt (hsmall.trans_le (rle _))) (sgn i.1) (signok _)
  refine ⟨Finset.univ.image A,?_,?_,?_⟩
  · simpa using (Finset.card_image_le (f:=A) (s:=Finset.univ))
  · intro T hT
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hT
    refine ⟨measurable i,(mul_le_mul_of_nonneg_right (mle _) ht.le).trans (mass i),?_⟩
    intro u hu
    apply ballI
    change |x (u:E)-x q₀| < η
    have hz : |sgn i.1-(x (u:E)-x q)/t| ≤ ε := (le_max_left ..).trans (near i u hu)
    have sabs : |sgn i.1|=1 := by cases i.1 <;> simp [sgn]
    have hb : |(x (u:E)-x q)/t| ≤ 2 := by
      have h := abs_sub_le ((x (u:E)-x q)/t) (sgn i.1) 0
      rw [sub_zero,sub_zero,abs_sub_comm _ (sgn i.1),sabs] at h
      linarith
    rw [abs_div,abs_of_pos ht, div_le_iff₀ ht] at hb
    have htη : τ≤η/4 := min_le_right ..
    linarith only [hb,htτ,hqx,htη,abs_sub_le (x (u:E)) (x q) (x q₀),hη]
  · intro S hit a ha w hw
    have aux (j : Bool) : ∃ z∈S, ‖(sgn j,w)-scaled x.toLinearMap y.toLinearMap q t z‖≤ε := by
      let i : Bool×F := (j,⟨w,hw⟩)
      obtain ⟨p',hp',occ⟩ := hit (A i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      refine ⟨p',occ,?_⟩
      simpa only [yp] using near i p' hp'
    rcases ha with ha|ha
    · simpa [ha,sgn] using aux false
    · simpa [show a=1 from ha,sgn] using aux true

end Crossings.SliceWitnessFamily
