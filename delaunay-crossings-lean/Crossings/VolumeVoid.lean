-- Mass inside a crossing circumball when the query has a boundary margin.
import Crossings.ChartMass
import Crossings.Occupancy
import Mathlib.Analysis.Convex.Topology

noncomputable section

namespace Crossings.VolumeVoid

open Metric Set MeasureTheory MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem inscribed_ball (c y : E) {a R : ℝ} (ha : 0 < a) (haR : a ≤ R)
    (hy : dist y c ≤ R) :
    ∃ z : E, dist z y ≤ a ∧ ball z a ⊆ ball c R := by
  let t := a/R
  have hR : 0 < R := ha.trans_le haR
  have h₀ : 0 ≤ t := div_nonneg ha.le hR.le
  have h₁ : t ≤ 1 := (div_le_one hR).2 haR
  have hmul : t*R=a := div_mul_cancel₀ a hR.ne'
  let z := y + t • (c-y)
  have hz : z-y=t • (c-y) := by simp [z]
  have hc : z-c=(1-t) • (y-c) := by dsimp [z]; module
  have hd : dist z c ≤ R-a := by
    rw [dist_eq_norm,hc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    have := mul_le_mul_of_nonneg_left (show ‖y-c‖ ≤ R from (dist_eq_norm y c) ▸ hy) (sub_nonneg.mpr h₁)
    linarith [show (1-t)*R=R-a by linarith [sub_mul 1 t R]]
  refine ⟨z,?_,?_⟩
  · rw [dist_eq_norm,hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀,← dist_eq_norm,dist_comm]
    exact (mul_le_mul_of_nonneg_left hy h₀).trans_eq hmul
  · intro w hw
    exact lt_of_le_of_lt (dist_triangle w z c) (by linarith [mem_ball.mp hw])

abbrev centre (z v : E) (t : ℝ) := z+t • (v-z)

theorem ball_toward_vertex {T : Set E} (conv : Convex ℝ T) {z v : E} {a t : ℝ}
    (hball : ball z a ⊆ T) (hv : v ∈ T) (ha : 0 < a) (ht : 0 ≤ t) (half : t ≤ 1/2) :
    ball (centre z v t) (a/2) ⊆ T := by
  intro w hw
  have ht₁ : 0 < 1-t := by linarith
  let u := z+(1-t)⁻¹ • (w-centre z v t)
  have hu : u ∈ ball z a := by
    rw [mem_ball,dist_eq_norm]
    simp only [u,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht₁)]
    rw [← div_eq_inv_mul,div_lt_iff₀ ht₁,← dist_eq_norm]
    have := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-t by linarith) ha.le
    linarith [mem_ball.mp hw]
  have he : (1-t) • u+t • v=w := by
    dsimp [u]
    rw [smul_add,smul_smul,mul_inv_cancel₀ ht₁.ne',one_smul]
    dsimp [centre]; module
  exact he ▸ conv (hball hu) hv ht₁.le ht (by ring)

private theorem sep_centres (z v : E) {a : ℝ} (ha : 0 < a) (hD : 0 < dist v z)
    {i j : ℕ} (hij : i < j) :
    a ≤ dist (centre z v (i*a/dist v z)) (centre z v (j*a/dist v z)) := by
  rw [dist_eq_norm]
  have he : centre z v (i*a/dist v z)-centre z v (j*a/dist v z) =
       (((i:ℝ)-(j:ℝ))*a/dist v z) • (v-z) := by dsimp [centre]; module
  rw [he,norm_smul,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos ha,abs_of_pos hD,
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij.le)),← dist_eq_norm,div_mul_cancel₀ _ hD.ne']
  have : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-i-1 by linarith) ha.le]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem cone_mass {T : Set E} (conv : Convex ℝ T) (fin : μ T ≠ ⊤)
    {z v : E} {a : ℝ} (ha : 0 < a) (hD : 0 < dist v z) (hb : ball z a ⊆ T) (hv : v ∈ T) :
    (dist v z / (2*a)) * ((a/2)^Module.finrank ℝ E * μ.real (ball (0:E) 1)) ≤ μ.real T := by
  let D := dist v z
  let N := ⌊D/(2*a)⌋₊+1
  let t := fun i : Fin N => (i.val:ℝ)*a/D
  let U := fun i : Fin N => ball (centre z v (t i)) (a/2)
  have ha₂ : 0 < 2*a := by positivity
  have hD' : 0 < D := hD
  have hU (i : Fin N) : U i ⊆ T := by
    apply ball_toward_vertex conv hb hv ha (div_nonneg (by positivity) hD.le)
    have hi : i.val ≤ ⌊D/(2*a)⌋₊ := Nat.lt_succ_iff.mp i.isLt
    have hx := (show (i.val:ℝ) ≤ ⌊D/(2*a)⌋₊ by exact_mod_cast hi).trans
      (Nat.floor_le (div_nonneg hD.le ha₂.le))
    apply (div_le_iff₀ hD').2
    have := (le_div_iff₀ ha₂).1 hx
    linarith
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    intro i j h
    have separate {i j : Fin N} (hij : i.val < j.val) : Disjoint (U i) (U j) := by
      refine disjoint_left.mpr ?_
      intro w hi hj
      have hh := dist_triangle (centre z v (t i)) w (centre z v (t j))
      rw [dist_comm _ w] at hh
      have hh' := sep_centres z v ha hD hij
      change dist w _ < a/2 at hi hj
      change a ≤ dist (centre z v (t i)) (centre z v (t j)) at hh'
      linarith
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => h (Fin.ext he)) with h'|h'
    · exact separate h'
    · exact (separate h').symm
  have mass (i : Fin N) : μ.real (U i) = (a/2)^Module.finrank ℝ E * μ.real (ball (0:E) 1) := by
    rw [measureReal_def,addHaar_ball_of_pos μ _ (by positivity : 0<a/2),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hvol := measureReal_mono (iUnion_subset hU) fin
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_ball),Finset.sum_congr rfl
    (fun i _ => mass i),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hvol
  apply le_trans _ hvol
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) measureReal_nonneg)
  simpa [N,D] using (Nat.lt_floor_add_one (D/(2*a))).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

theorem ball_subset_of_frontier_margin {K : Set E} (hc : IsClosed K) {y : E} (hy : y ∈ K)
    {b : ℝ} (hb : 0 < b) (margin : ∀ w ∈ frontier K, b ≤ dist w y) :
    ball y b ⊆ K := by
  have cover : ball y b ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hin : x ∈ K
    · left
      by_contra ho
      have hf : x ∈ frontier K := ⟨subset_closure hin,ho⟩
      exact (not_lt.mpr (margin x hf)) (mem_ball.mp hx)
    · exact Or.inr hin
  have hd : ball y b ∩ (interior K ∩ Kᶜ) = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ h => h.2.2 (interior_subset h.2.1)
  rcases isPreconnected_iff_subset_of_disjoint.1 (convex_ball y b).isPreconnected
    (interior K) Kᶜ isOpen_interior hc.isOpen_compl cover hd with h|h
  · exact h.trans interior_subset
  · exact (h (mem_ball_self hb) hy).elim

theorem crossing_mass {k : ℕ} (dim : Module.finrank ℝ E = k+1)
    {K : Set E} (closedK : IsClosed K) (conv : Convex ℝ K) (c y v₀ v₁ : E)
    {r R b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hy : y ∈ K) (hcy : y ∈ closedBall c R) (h₀ : v₀ ∈ K ∩ closedBall c R)
    (h₁ : v₁ ∈ K ∩ closedBall c R) (hdiam : r ≤ dist v₀ v₁)
    (margin : ∀ w ∈ frontier K, b ≤ dist w y) :
    (μ.real (ball (0:E) 1) / 8^(k+1)) * r * (min r b)^k ≤ μ.real (K ∩ ball c R) := by
  let a := min r b/4
  have ha : 0 < a := div_pos (lt_min hr hb) (by norm_num)
  have har : 4*a ≤ r := by dsimp [a]; linarith [min_le_left r b]
  have hab : 4*a ≤ b := by dsimp [a]; linarith [min_le_right r b]
  have h₀c := mem_closedBall.mp h₀.2
  have h₁c := mem_closedBall.mp h₁.2
  have hR : r ≤ 2*R := by linarith [dist_triangle_right v₀ v₁ c]
  obtain ⟨z,hzy,hzb⟩ := inscribed_ball c y ha (by linarith) (mem_closedBall.mp hcy)
  obtain ⟨v,hv,hD⟩ : ∃ v ∈ K ∩ closedBall c R, r/2 ≤ dist v z := by
    by_cases h : r/2 ≤ dist v₀ z
    · exact ⟨v₀,h₀,h⟩
    · exact ⟨v₁,h₁,by linarith [dist_triangle_right v₀ v₁ z]⟩
  have hinner := ball_subset_of_frontier_margin closedK hy hb margin
  have hsmall : ball z a ⊆ K ∩ closedBall c R := by
    intro x hx
    exact ⟨hinner (mem_ball.mpr (by linarith [mem_ball.mp hx,dist_triangle x z y])),
      ball_subset_closedBall (hzb hx)⟩
  have hcone := cone_mass μ (conv.inter (convex_closedBall c R))
    (measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne) ha
    (show 0 < dist v z by linarith) hsmall hv
  have hclosed : μ.real (K ∩ closedBall c R) = μ.real (K ∩ ball c R) := by
    apply measureReal_congr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (addHaar_sphere_of_ne_zero μ c (show R ≠ 0 by linarith))] with w hw
    exact propext (and_congr_right fun _ =>
      ⟨fun h => (mem_closedBall.mp h).lt_of_ne (fun e => hw (mem_sphere.mpr e)),
       fun h => ball_subset_closedBall h⟩)
  rw [hclosed,dim] at hcone
  have alg : dist v z / (2*a) * ((a/2)^(k+1) * μ.real (ball (0:E) 1)) =
      (dist v z/4) * (min r b/8)^k * μ.real (ball (0:E) 1) := by
    rw [pow_succ,show min r b/8 = a/2 by dsimp [a]; ring]
    field_simp; ring
  rw [alg] at hcone
  calc
    _ = (r/8) * (min r b/8)^k * μ.real (ball (0:E) 1) := by rw [div_pow,pow_succ]; ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show r/8 ≤ dist v z/4 by linarith) (by positivity))
      measureReal_nonneg) hcone

theorem crossing_void_probability {k : ℕ} (dim : Module.finrank ℝ E = k+1)
    {K : Set E} (closedK : IsClosed K) (conv : Convex ℝ K) (c y v₀ v₁ : E)
    {r R b m : ℝ} (hr : 0 < r) (hb : 0 < b) (hm : 0 ≤ m)
    (hy : y ∈ K) (hcy : y ∈ closedBall c R) (h₀ : v₀ ∈ K ∩ closedBall c R)
    (h₁ : v₁ ∈ K ∩ closedBall c R) (hdiam : r ≤ dist v₀ v₁)
    (margin : ∀ w ∈ frontier K, b ≤ dist w y)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (density : ∀ W ⊆ K, MeasurableSet W → m*μ.real W ≤ ν.real W) (N : ℕ) :
    (Occupancy.sampleLaw ν N).real (Occupancy.missed N (ball c R)) ≤
      Real.exp (-(N:ℝ) * (m * (μ.real (ball (0:E) 1)/8^(k+1) * r * (min r b)^k))) := by
  apply Occupancy.miss_probability_le ν N measurableSet_ball
  calc
    _ ≤ m*μ.real (K ∩ ball c R) := mul_le_mul_of_nonneg_left
      (crossing_mass μ dim closedK conv c y v₀ v₁ hr hb hy hcy h₀ h₁ hdiam margin) hm
    _ ≤ ν.real (K ∩ ball c R) := density _ inter_subset_left (closedK.measurableSet.inter measurableSet_ball)
    _ ≤ _ := measureReal_mono inter_subset_right

end Crossings.VolumeVoid
