-- Used in fourth-order contact on a connected analytic curve.
import Crossings.AnalyticShrinkingPhysical
import Crossings.AnalyticShrinkingConclusion

noncomputable section
namespace Crossings.AnalyticShrinkingCount
open Set Filter Metric Real CircleGeometry HelixGlobal CurveMeasuredGrid AnalyticShrinkingGrid
open PerturbedEmpty CurveQuartetGuards CurveSimultaneousQuartets CurveSimultaneousPhysical
open AnalyticQuartetTheorem AnalyticQuartetGuards CurveSimultaneousContactBalls Occupancy MeasureTheory
open AnalyticShrinkingPhysical CurveSimultaneousRates AnalyticShrinkingConclusion
open scoped Topology

theorem from_germs {M : ℕ} (G : Germs M) {ε : ℝ} (ep : 0<ε) (es : ε<1/3)
    (ord : 2<ε*((M-1:ℕ):ℝ)) (balls : PhaseBalls G.Γ (G.γ 1) (G.γ 2) (G.γ 0))
    (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ] (support : μ G.Γᶜ=0)
    (mass : ∃ r>0, ∃ l>0, ∃ H : ℝ, ∀ i, ArcBounds μ (Icc (-r) r) (G.γ i) l H) :
    ∃ u v : Space, ∃ ρ>0, closure (ball u ρ)⊆interior (convexHull ℝ G.Γ) ∧
      closure (ball v ρ)⊆interior (convexHull ℝ G.Γ) ∧ Disjoint (closure (ball u ρ)) (closure (ball v ρ)) ∧
      Counts G.Γ μ u v ρ ε := by
  classical
  obtain ⟨u,v,ρ,ρp,η,ηp,hu,hv,dis,make⟩ := realizes (X:=Space) _ _ _ balls
  obtain ⟨r,_,C,Cp,n₀,_,four⟩ := proposition_C_1 G ep es ord
  obtain ⟨rM,rMp,l,lp,H,bd⟩ := mass
  obtain ⟨rI,rIp,inject,apart⟩ := chart_separation G
  let T := min (min rM rI) (min η 1) / 4
  let J := Icc (-T) (T+T)
  let D := C+2
  let L := 3*D
  have Tp : 0<T := by dsimp [T]; positivity
  have tM : 4*T≤rM := by dsimp [T]; linarith [(min_le_left (min rM rI) (min η 1)).trans (min_le_left rM rI)]
  have tI : 4*T≤rI := by dsimp [T]; linarith [(min_le_left (min rM rI) (min η 1)).trans (min_le_right rM rI)]
  have tη : 4*T≤η := by dsimp [T]; linarith [(min_le_right (min rM rI) (min η 1)).trans (min_le_left η 1)]
  have small : T≤1/2 := by dsimp [T]; linarith [(min_le_right (min rM rI) (min η 1)).trans (min_le_right η 1)]
  have hD : 2≤D := by dsimp [D]; linarith
  have hL : 2*D<L := by dsimp [L]; linarith
  have Lp : 0<L := by linarith
  have subM : J⊆Icc (-rM) rM := Icc_subset_Icc (by linarith) (by linarith)
  have subI : J⊆Icc (-rI) rI := Icc_subset_Icc (by linarith) (by linarith)
  have near : J⊆ball (0:ℝ) η := by
    intro x hx
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have inj (i) := (inject i).mono subI
  have sep (i j) (ne : i≠j) := (apart i j ne).mono (image_mono (f:=G.γ i) subI) (image_mono (f:=G.γ j) subI)
  have massJ (i) : ArcBounds μ J (G.γ i) l H :=
    fun x y xy inside => bd i x y xy (inside.trans subM)
  have phase (i : Fin 3) (z : ℝ) (hz : z∈J) :
      sitePhase J (G.γ 0) (G.γ 1) (G.γ 2) (G.γ i z)=z := by
    have a := phase_on_arcs (inj 0) (inj 1) (inj 2)
      (sep 0 1 (by decide)) (sep 0 2 (by decide)) (sep 1 2 (by decide)) hz
    fin_cases i <;> first | exact a.1 | exact a.2.1 | exact a.2.2
  have scale : 0<T/(3*L) := by positivity
  have expPos : 0<1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let cells := fun (n : ℕ) (s : Fin n → Space) => commonCells s u v ρ
  have est := grid_conclusion (ε:=ε) (J:=T/(3*L)) (K:=T/(3*L)+1) (A:=4*H*D) μ cells
    ep.le es.le scale (by positivity) (show 0<l/4 by positivity)
    (show 0<(1-exp (-1))*l*(2-3/2)/2 by positivity) (by
    have fits := CurvePhaseGridFit.windows (D:=D) (c₁:=3/2) (c₂:=2) Lp Tp ep.le Tp
    have frontFit := CurvePhaseGrid.front_phases (L:=L) (by norm_num : (1:ℝ)<3/2) (le_refl (2:ℝ))
    filter_upwards [fits,frontFit,eventually_ge_atTop n₀,eventually_ge_atTop 1] with n fit useFront hn₀ hn1
    have hn : 0<n := by omega
    have pn : 0<(n:ℝ) := by exact_mod_cast hn
    have hPhase : (1/(n:ℝ))^(2/3:ℝ)=(n:ℝ)^(-(2/3:ℝ)) := by
      rw [one_div,Real.inv_rpow pn.le,Real.rpow_neg pn.le]
    let N := CurvePhaseGrid.count (T/(3*L)) ε n
    let B := grid J G.γ D L ε T n
    obtain ⟨low,high⟩ := CurvePhaseGrid.size scale.le ep.le hn1
    refine ⟨B,low,high,?_⟩
    apply CurveMeasuredGrid.valid μ J (G.γ 0) (G.γ 1) (G.γ 2)
      (G.smooth 0).continuous.continuousOn (G.smooth 1).continuous.continuousOn (G.smooth 2).continuous.continuousOn
      (inj 1) (inj 2) (sep 0 1 (by decide)) (sep 0 2 (by decide)) (sep 1 2 (by decide))
      hD hL (by norm_num : (3/2:ℝ)<2) (massJ 0) (massJ 1) (massJ 2) hn
      (fun i => (fit i).1) (fun i => (fit i).2)
    change ∀ᵐ s ∂sampleLaw μ n, Realizes s B.plus B.minus B.guard B.front (B.phase s) (cells n s)
    filter_upwards [WindowWalk.ae_samplesIn μ support n,CurveSampleDistinct.sample_injective μ n] with s supp unique
    have pp (i : Fin N) := (targets_in_guard (j:=i.val) (L:=L) hn hD).1.trans (fit i).1
    have nn (i : Fin N) := (targets_in_guard (j:=i.val) (L:=L) hn hD).2.trans (fit i).1
    have ff (i : Fin N) := (fit i).2
    have recover (i : Fin 3) {S : Set ℝ} (inside : S⊆J) (k) (hs : s k∈G.γ i '' S) :
        B.phase s k∈S ∧ s k=G.γ i (B.phase s k) := by
      obtain ⟨z,hz,eq⟩ := hs
      have pe : B.phase s k=z := by
        change sitePhase J _ _ _ (s k)=z
        rw [←eq,phase i z (inside hz)]
      exact ⟨pe ▸ hz,pe ▸ eq.symm⟩
    apply make s id (B.phase s) B.plus B.minus B.guard B.front
    · intro i k hk j hj same
      exact unique ((recover 0 (ff i) k hk).2.trans (same ▸ (recover 0 (ff i) j hj).2.symm))
    · intro i
      exact ⟨fun k hk => (recover 1 (pp i) k hk).2,fun k hk => (recover 2 (nn i) k hk).2,
        fun k hk => (recover 0 (ff i) k hk).2⟩
    · intro i p rear j k hj hk hjk
      have ne := (Finset.mem_offDiag.mp p.property).2.2
      have hP : s p.val.1 ∈ B.plus i := by simpa [coordinate] using rear _ (mem_univ p.val.1)
      have hN : s p.val.2 ∈ B.minus i := by simpa [coordinate,ne.symm] using rear _ (mem_univ p.val.2)
      obtain ⟨hp,eqP⟩ := recover 1 (pp i) _ hP
      obtain ⟨hm,eqM⟩ := recover 2 (nn i) _ hN
      obtain ⟨hf,eqF⟩ := recover 0 (ff i) _ hj
      obtain ⟨hg,eqG⟩ := recover 0 (ff i) _ hk
      obtain ⟨e,he,rEq⟩ := CurvePhaseGrid.rear_phases hn hp hm
      rw [div_eq_mul_one_div] at rEq
      have mark := four n hn₀ _ (sampled_phase Tp small Lp (by linarith : ε≤1) hn1 i hp) e he
        _ (by simpa only [hPhase,one_mul] using useFront i.val _ hp _ hf) _ (by simpa only [hPhase,one_mul] using useFront i.val _ hp _ hg) hjk
      rw [←rEq] at mark
      obtain ⟨_,ind,o,R,loc,_⟩ := mark
      exact physical_grid (J:=J) hn (show C+2≤D from le_rfl) s supp i p hp hm hf hg
        (fun z hz => phase 0 z (ff i hz)) ⟨eqP,eqM,eqF,eqG⟩ ind loc
    · intro i k site
      rcases site with (hp|hm)|hf
      · exact near (pp i (recover 1 (pp i) k hp).1)
      · exact near (nn i (recover 2 (nn i) k hm).1)
      · exact near (ff i (recover 0 (ff i) k hf).1))
  obtain ⟨q,qp,c,cp,tail,ae⟩ := est
  exact ⟨u,v,ρ,ρp,hu,hv,dis,counts μ G.compact.measurableSet support ρp qp cp tail ae⟩

end Crossings.AnalyticShrinkingCount
