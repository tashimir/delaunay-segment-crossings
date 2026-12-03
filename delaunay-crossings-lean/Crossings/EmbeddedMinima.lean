-- Continued minima and the exterior power gap in regular embedded charts.
import Crossings.ContactContinuation
import Crossings.OrdinaryLocus
import Crossings.ChartMass
import Crossings.CompactWalk

noncomputable section

namespace Crossings.EmbeddedMinima

open Filter Set Metric Crossings.OrdinaryPower Crossings.ContactContinuation
open Crossings.SphereSupport Crossings.SupportSlopes Crossings.FiniteContacts Crossings.OrdinaryLocus
open Crossings.ChartMass Crossings.CompactWalk
open scoped Topology

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Set E}

theorem ambient_branch (e : OpenPartialHomeomorph D V) (b₀ : E × ℝ) (p : V)
    (hs : IsSupport V height (powerPlane b₀.1 (b₀.2^2)))
    (hzero : chartPower id (b₀,(p:E)) = 0) (ho : ChartOrdinary e b₀ p)
    (hd : ContDiffAt ℝ 2 (fun x => (e x : E)) (e.symm p))
    (hi : Function.Injective (fderiv ℝ (fun x => (e x : E)) (e.symm p))) :
    ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ b in 𝓝 b₀,
      ∃ z : V, dist z p < r ∧ ∀ y : V, dist y p < 2*r →
        chartPower id (b,(z:E)) + c*(dist y z)^2 ≤ chartPower id (b,(y:E)) ∧
        chartPower id (b,(y:E)) ≤ chartPower id (b,(z:E)) + C*(dist y z)^2 := by
  let f := chartPower (fun x => (e x : E))
  have hlocal : IsLocalMin (fun x => f (b₀,x)) (e.symm p) := by
    apply Filter.Eventually.of_forall
    intro x
    change chartPower id (b₀,(e (e.symm p):E)) ≤ chartPower id (b₀,(e x:E))
    rw [e.right_inv ho.1,hzero]
    change 0 ≤ ‖(e x:E)-b₀.1‖^2-b₀.2^2
    rw [← gap_eq_power]
    exact sub_nonneg.mpr (hs _ (e x).property)
  obtain ⟨v,hv,hvs,_,R,hR,c,hc,C,hC,hq⟩ := continue_ordinary_minimum f b₀ (e.symm p)
    (chartPower_contDiffAt _ _ hd) hlocal ho.2
  obtain ⟨a,ha,he,hin⟩ := regular_parametrization_chart e p ho.1 (hd.of_le (by norm_num)) hi
  let u := a.parametrization
  have eqmap (x : D) : u x = e x := congrFun he x
  have hepre (y : V) (hy : y ∈ u.target) : e.symm y = u.symm y := by
    have hx := e.left_inv (hin (u.map_target hy))
    rwa [← eqmap, u.right_inv hy] at hx
  have hsrc : e.symm p ∈ u.source := hepre p ha ▸ u.map_target ha
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp u.open_target p ha
  let J := (a.inverseConstant : ℝ) + 1
  let L := (a.forwardConstant : ℝ) + 1
  have hJ : 0 < J := by dsimp [J]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let r := min ρ (R/J) / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : 2*r < ρ := by dsimp [r]; linarith [min_le_left ρ (R/J)]
  have hrR : 3*r < R/J := by dsimp [r]; linarith [min_le_right ρ (R/J), div_pos hR hJ]
  have hvlim : Tendsto v (𝓝 b₀) (𝓝 (e.symm p)) := hv ▸ hvs.continuousAt
  have hclim : Tendsto (fun b => u (v b)) (𝓝 b₀) (𝓝 p) := by
    have hh := (u.continuousAt hsrc).tendsto.comp hvlim
    simpa only [Function.comp_def,eqmap,e.right_inv ho.1] using hh
  refine ⟨r,hr,c/L^2,div_pos hc (sq_pos_of_pos hL),C*J^2,mul_pos hC (sq_pos_of_pos hJ),?_⟩
  filter_upwards [hq,hvlim.eventually (u.open_source.mem_nhds hsrc),
    hclim.eventually (ball_mem_nhds p hr)] with b hb hbv hbz
  let z := u (v b)
  have hz : dist z p < r := hbz
  refine ⟨z,hz,?_⟩
  intro y hy
  have hyt : y ∈ u.target := hball (hy.trans hrρ)
  have hzt : z ∈ u.target := u.map_source hbv
  let x := u.symm y
  have hyz : dist y z < 3*r := by linarith [dist_triangle y p z, dist_comm p z]
  have hback : dist x (v b) ≤ J*dist y z := by
    have hh := a.backward.dist_le_mul y hyt z hzt
    change dist x (u.symm (u (v b))) ≤ _ at hh
    rw [u.left_inv hbv] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) dist_nonneg)
  have hfwd : dist y z ≤ L*dist x (v b) := by
    have hh := a.forward.dist_le_mul x (u.map_target hyt) (v b) hbv
    change dist (u (u.symm y)) z ≤ _ at hh
    rw [u.right_inv hyt] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) dist_nonneg)
  have hsmall : ‖x-v b‖ < R := by
    rw [← dist_eq_norm]
    exact hback.trans_lt (by simpa [mul_comm] using (lt_div_iff₀ hJ).mp (hyz.trans hrR))
  have hq' := hb.2 x hsmall
  change chartPower id (b,(e (v b):E)) + c*‖x-v b‖^2 ≤ chartPower id (b,(e x:E)) ∧
    chartPower id (b,(e x:E)) ≤ chartPower id (b,(e (v b):E)) + C*‖x-v b‖^2 at hq'
  rw [← eqmap,← eqmap,show u x = y from u.right_inv hyt, ← dist_eq_norm] at hq'
  constructor
  · apply le_trans _ hq'.1
    apply add_le_add_right
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hL)]
    calc
      c * (dist y z)^2 ≤ c * (L*dist x (v b))^2 := by gcongr
      _ = _ := by ring
  · apply hq'.2.trans
    apply add_le_add_right
    calc
      C*(dist x (v b))^2 ≤ C*(J*dist y z)^2 := by gcongr
      _ = _ := by ring

theorem finite_bounds {ι : Type*} [Fintype ι] (r C : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ i, a ≤ r i ∧ C i ≤ B := by
  classical
  have bound (s : Finset ι) : ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ i ∈ s, a ≤ r i ∧ C i ≤ B := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,1,one_pos,by simp⟩
    | insert i s _ ih =>
      obtain ⟨a,ha,B,hB,h⟩ := ih
      refine ⟨min a (r i),lt_min ha (hr i),max B (C i),hB.trans_le (le_max_left ..),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨min_le_right .., le_max_right ..⟩
      · exact ⟨(min_le_left ..).trans (h _ hk).1,(h _ hk).2.trans (le_max_left ..)⟩
  simpa using bound Finset.univ

private def Bounds (V : Set E) (b : E × ℝ) (a C : ℝ) (N : ℕ) : Prop :=
  ∃ k ≤ N, ∃ z : Fin k → V,
    (∀ y : V, chartPower id (b,(y:E)) < a → ∃ i,
      chartPower id (b,(z i:E)) + a*(dist y (z i))^2 ≤ chartPower id (b,(y:E))) ∧
    ∀ i (y : V), dist y (z i) < a →
      chartPower id (b,(y:E)) ≤ chartPower id (b,(z i:E)) + C*(dist y (z i))^2

private theorem local_bounds {ι : Type*} (hV : IsCompact V) (e : ι → OpenPartialHomeomorph D V)
    (hd : ∀ i, ContDiffOn ℝ 2 (fun x => (e i x:E)) (e i).source)
    (hi : ∀ i x, x ∈ (e i).source → Function.Injective (fderiv ℝ (fun w => (e i w:E)) x))
    (b₀ : E × ℝ) (hs : IsSupport V height (powerPlane b₀.1 (b₀.2^2)))
    (ord : ∀ p : V, (p:E) ∈ ballContacts V b₀ → Ordinary e b₀ p) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∃ N : ℕ, ∀ᶠ b in 𝓝 b₀, Bounds V b a B N := by
  classical
  let P := ballContacts V b₀
  have hfin : P.Finite := finite_ordinary_contacts hV b₀ hs (fun x hx =>
    ordinaryContactChart_of_ordinary e hd (ord ⟨x,(mem_ballContacts.mp hx).1⟩ hx))
  let : Fintype P := hfin.fintype
  let v (p : P) : V := ⟨p,(mem_ballContacts.mp p.property).1⟩
  have branch (p : P) : ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ b in 𝓝 b₀,
      ∃ z : V, dist z (v p) < r ∧ ∀ y : V, dist y (v p) < 2*r →
        chartPower id (b,(z:E)) + c*(dist y z)^2 ≤ chartPower id (b,(y:E)) ∧
        chartPower id (b,(y:E)) ≤ chartPower id (b,(z:E)) + C*(dist y z)^2 := by
    obtain ⟨i,ho⟩ := ord (v p) p.property
    have hx := (e i).map_target ho.1
    exact ambient_branch (e i) _ (v p) hs (mem_ballContacts.mp p.property).2 ho
      ((hd i).contDiffAt ((e i).open_source.mem_nhds hx)) (hi i _ hx)
  choose r hr c hc C _ hq using branch
  let U := ⋃ p : P, ball (p:E) (r p)
  have hopen : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have hcover : P ⊆ U := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,mem_ball_self (hr _)⟩
  obtain ⟨η,hη,hex⟩ := exterior_gap_near_ball hV b₀ hopen hs hcover
  obtain ⟨a,ha,B,hB,hbound⟩ := finite_bounds (fun p => min (r p) (c p)) C (fun p => lt_min (hr p) (hc p))
  let f := Fintype.equivFin P
  refine ⟨min a η,lt_min ha hη,B,hB,Fintype.card P,?_⟩
  filter_upwards [hex, Filter.eventually_all.mpr hq] with b hx h
  choose z hz hest using h
  refine ⟨Fintype.card P,le_rfl,fun i => z (f.symm i),?_,?_⟩
  · intro y hy
    have hyU : (y:E) ∈ U := by
      by_contra hnot
      exact (not_lt_of_ge (min_le_right a η)) ((hx y ⟨y.property,hnot⟩).trans hy)
    obtain ⟨p,hp⟩ := mem_iUnion.mp hyU
    refine ⟨f p,?_⟩
    simp only [Equiv.symm_apply_apply]
    have hy' : dist y (v p) < r p := hp
    apply le_trans _ (hest p y (by linarith [hr p])).1
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      ((min_le_left a η).trans ((hbound p).1.trans (min_le_right ..))) (sq_nonneg _)) _
  · intro i y hy
    let p := f.symm i
    have har := (min_le_left a η).trans ((hbound p).1.trans (min_le_left ..))
    have hdyp : dist y (v p) < 2*r p := by linarith [dist_triangle y (z p) (v p),hz p]
    apply (hest p y hdyp).2.trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right (hbound p).2 (sq_nonneg _)) _

theorem uniform_minima {ι : Type*} (hV : IsCompact V) (e : ι → OpenPartialHomeomorph D V)
    (hd : ∀ i, ContDiffOn ℝ 2 (fun x => (e i x:E)) (e i).source)
    (hi : ∀ i x, x ∈ (e i).source → Function.Injective (fderiv ℝ (fun w => (e i w:E)) x))
    {K : Set (E × ℝ)} (hK : IsCompact K)
    (hs : ∀ b ∈ K, IsSupport V height (powerPlane b.1 (b.2^2)))
    (ord : ∀ b ∈ K, ∀ p : V, (p:E) ∈ ballContacts V b → Ordinary e b p) :
    ∃ a > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ b ∈ K, ∃ k ≤ N, ∃ z : Fin k → V,
      (∀ y : V, chartPower id (b,(y:E)) < a → ∃ i,
        chartPower id (b,(z i:E)) + a*(dist y (z i))^2 ≤ chartPower id (b,(y:E))) ∧
      (∀ i (y : V), dist y (z i) < a →
        chartPower id (b,(y:E)) ≤ chartPower id (b,(z i:E)) + C*(dist y (z i))^2) ∧
      ∀ p : V, (p:E) ∈ ballContacts V b → ∃ i, z i = p := by
  have mono (b : E × ℝ) {a a' C C' : ℝ} {N N' : ℕ} (_ : 0 < a')
      (ha : a' ≤ a) (hC : C ≤ C') (hN : N ≤ N') (H : Bounds V b a C N) : Bounds V b a' C' N' := by
    obtain ⟨k,hk,z,low,up⟩ := H
    refine ⟨k,hk.trans hN,z,?_,?_⟩
    · intro y hy
      obtain ⟨i,hi⟩ := low y (hy.trans_le ha)
      exact ⟨i,(add_le_add_right (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) _).trans hi⟩
    · intro i y hy
      exact (up i y (hy.trans_le ha)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) _)
  obtain ⟨a,ha,C,hC,N,h⟩ := uniform_parameters hK (Bounds V) mono (by
    intro b hb
    obtain ⟨a,ha,C,hC,N,h⟩ := local_bounds hV e hd hi b (hs b hb) (ord b hb)
    exact ⟨_,h,a,ha,C,hC,N,fun _ h' => h'⟩)
  refine ⟨a,ha,C,hC,N,?_⟩
  intro b hb
  obtain ⟨k,hk,z,low,up⟩ := h b hb
  refine ⟨k,hk,z,low,up,?_⟩
  intro p hp
  have hp0 := (mem_ballContacts.mp hp).2
  obtain ⟨i,hl⟩ := low p (hp0 ▸ ha)
  have hnn : 0 ≤ chartPower id (b,(z i:E)) := by
    change 0 ≤ ‖(z i:E)-b.1‖^2-b.2^2
    rw [← gap_eq_power]
    exact sub_nonneg.mpr (hs b hb _ (z i).property)
  refine ⟨i,?_⟩
  by_contra hne
  have hdist : 0 < dist p (z i) := dist_pos.mpr (Ne.symm hne)
  nlinarith [mul_pos ha (sq_pos_of_pos hdist)]

end Crossings.EmbeddedMinima
