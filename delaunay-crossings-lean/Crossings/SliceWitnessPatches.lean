-- Positive-mass witnesses from both sides of a moving regular slice.
import Crossings.SliceSubmersion
import Crossings.SliceProductMass
import Crossings.SliceEnclosure

noncomputable section

namespace Crossings.SliceWitnessPatches

open Set Metric MeasureTheory Crossings.ChartMass Crossings.SliceEnclosure
open scoped Topology ENNReal

variable {W U E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "H" => μH[(Module.finrank ℝ (ℝ × W):ℝ)]

theorem rows_at_generator {V : Set E} (p : V) (q₀ : E) (x : E →L[ℝ] ℝ) (y : E →L[ℝ] U)
    (same : x p=x q₀) (c : PatchChart (ℝ×W) V) (inTarget : p ∈ c.parametrization.target)
    (level : ∀ z ∈ c.parametrization.source, x (c.parametrization z:E)=z.1)
    {ε : ℝ} (he : 0<ε) :
    ∃ r > (0:ℝ), ∃ m > (0:ℝ), ∀ q : E, |x q-x q₀|<r → ‖y q-y q₀‖<ε/2 →
      ∀ t : ℝ, 0<t → t<r → ∀ a ∈ ({-1,1}:Set ℝ),
      ∃ P : Set V, MeasurableSet P ∧ m*t ≤ (H : Measure V).real P ∧
        ∀ u ∈ P, ‖(a,y p-y q₀)-scaled x.toLinearMap y.toLinearMap q t (u:E)‖ ≤ ε := by
  let e := c.parametrization
  let z := e.symm p
  have fit : z ∈ e.source := e.map_target inTarget
  have z1 : z.1=x q₀ := by
    calc
      z.1 = x (e (e.symm p):E) := (level z fit).symm
      _ = x q₀ := by rw [e.right_inv inTarget,same]
  have cont : ContinuousAt (fun b : ℝ×W => y (e b:E)) z :=
    y.continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds fit)))
  have near : (fun b : ℝ×W => y (e b:E)) ⁻¹' ball (y p) (ε/2) ∈ 𝓝 z := by
    apply cont.preimage_mem_nhds
    simpa only [z,e.right_inv inTarget] using (ball_mem_nhds (y p) (half_pos he))
  obtain ⟨σ,hσ,good⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (e.open_source.mem_nhds fit) near)
  let r := σ/4
  let b := min 1 (ε/2)
  have hr : 0<r := by dsimp [r]; positivity
  have hb : 0<b := lt_min zero_lt_one (half_pos he)
  have hb₁ : b≤1 := min_le_left ..
  have hbe : b≤ε := (min_le_right ..).trans (half_le_self he.le)
  obtain ⟨m,hm,_,_,bound⟩ := Crossings.SliceProductMass.rectangle_bounds c hr
  refine ⟨r,hr,m*(2*b),mul_pos hm (mul_pos (by norm_num) hb),?_⟩
  intro q hq hy t ht htr a ha
  have aa : |a|=1 := by rcases ha with h|h <;> simp_all
  let lo := x q+a*t-b*t
  let hi := x q+a*t+b*t
  have order : lo≤hi := by dsimp [lo,hi]; linarith only [mul_pos hb ht]
  let R := Icc lo hi ×ˢ closedBall z.2 r
  have close (u : ℝ×W) (hu : u ∈ R) : u ∈ closedBall z σ := by
    have h₁ : |u.1-(x q+a*t)| ≤ b*t := by
      have lower := hu.1.1; have upper := hu.1.2
      dsimp [lo,hi] at lower upper
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have h₂ : |(x q+a*t)-x q₀| ≤ t + |x q-x q₀| := by
      rw [show x q+a*t-x q₀ = a*t+(x q-x q₀) by ring]
      simpa only [abs_mul,aa,one_mul,abs_of_pos ht] using abs_add_le (a*t) (x q-x q₀)
    have h₃ := abs_sub_le u.1 (x q+a*t) (x q₀)
    rw [mem_closedBall,Prod.dist_eq]
    apply max_le
    · change |u.1-z.1|≤σ
      rw [z1]
      have hb' := mul_le_mul_of_nonneg_right hb₁ ht.le
      dsimp [r] at hq htr
      linarith
    · exact hu.2.trans (by dsimp [r]; linarith)
  have fits : R ⊆ e.source := fun _ hu => (good (close _ hu)).1
  obtain ⟨meas,mass⟩ := (bound lo hi order z.2).1 fits
  refine ⟨e '' R,meas,?_,?_⟩
  · calc
      m * (2*b) * t = m*(hi-lo) := by dsimp [hi,lo]; ring
      _ ≤ _ := mass
  · rintro _ ⟨u,hu,rfl⟩
    have lev := level u (fits hu)
    have h₁ := hu.1.1
    have h₂ := hu.1.2
    dsimp [lo,hi] at h₁ h₂
    apply max_le
    · change |a-(x (e u:E)-x q)/t|≤ε
      rw [lev]
      apply abs_le.mpr
      constructor
      · have hz : (u.1-x q)/t≤a+b := (div_le_iff₀ ht).mpr (by linarith [show (a+b)*t=a*t+b*t by ring])
        linarith
      · have hz : a-b≤(u.1-x q)/t := (le_div_iff₀ ht).mpr (by linarith [show (a-b)*t=a*t-b*t by ring])
        linarith
    · change ‖(y p-y q₀)-(y (e u:E)-y q)‖≤ε
      have hz : ‖y p-y (e u:E)‖ < ε/2 := by
        simpa only [mem_preimage,mem_ball,dist_comm,dist_eq_norm] using (good (close u hu)).2
      rw [show (y p-y q₀)-(y (e u:E)-y q)=(y p-y (e u:E))+(y q-y q₀) by abel]
      exact (norm_add_le ..).trans (by linarith)

end Crossings.SliceWitnessPatches
