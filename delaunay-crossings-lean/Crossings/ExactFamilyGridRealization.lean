-- A translated grid for an arbitrary exact three-contact family.
import Crossings.ExactFamilyGridWindows
import Crossings.ExactFamilyGridSpheres
import Crossings.CurvePhaseGridFit
import Crossings.WindowWalk
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section
namespace Crossings.ExactFamilyGridRealization
open Set Metric Filter MeasureTheory CircleGeometry ExactFamilyCharts ExactFamilyGridWindows
open CurveSimultaneousPhysical CurveSimultaneousContactBalls CurveSimultaneousQuartets
open CurveQuartetGuards Occupancy
open scoped Topology

private theorem fit_rear {n j : ℕ} {D L : ℝ} (hn : 0<n) (hD : 2≤D) :
    CurvePhaseGrid.plus L n j ⊆ CurvePhaseGrid.guard D L n j ∧
    CurvePhaseGrid.minus L n j ⊆ CurvePhaseGrid.guard D L n j := by
  have pos : 0≤(n:ℝ) := by exact_mod_cast hn.le
  have ine : (0:ℝ)≤D := by linarith
  constructor
  · apply Icc_subset_Icc
    · linarith [div_nonneg ine pos]
    · exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) pos) _
  · apply Icc_subset_Icc
    · exact (sub_le_self _ (div_nonneg ine pos)).trans (le_add_of_nonneg_right (div_nonneg (by norm_num) pos))
    · exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) pos) _

theorem realized_grid {g : Charts} (h : Hyp g) :
    ∃ (orient : Bool) (a : ℝ) (u v : Space), ∃ R> (0:ℝ), closure (ball u R)⊆interior (convexHull ℝ g.Γ) ∧
      closure (ball v R)⊆interior (convexHull ℝ g.Γ) ∧ Disjoint (closure (ball u R)) (closure (ball v R)) ∧
      ∃ T>0, ∃ b>0, ∃ D L c₂ c₃ : ℝ, 2≤D ∧ 2*D<L ∧ c₂<c₃ ∧ Icc (a-b) (a+T+b)⊆g.T ∧
      ∀ (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ], μ g.Γᶜ=0 →
      ∀ᶠ n : ℕ in atTop, let B := grid g orient a b T D L c₂ c₃ n (CurvePhaseGrid.count (T/(3*L)) 0 n)
        ∀ᵐ s ∂sampleLaw μ n, Realizes s B.plus B.minus B.guard B.front (B.phase s) (commonCells s u v R) := by
  let a := g.T₀/2
  let K := Icc (g.T₀/4) (3*g.T₀/4)
  have ha : a∈g.T := ⟨by dsimp [a]; linarith [h.Tpos],by dsimp [a]; linarith [h.Tpos]⟩
  have Ks : K ⊆ interior g.T := by
    rw [Charts.T,interior_Icc]
    apply Icc_subset_Ioo <;> linarith [h.Tpos]
  obtain ⟨orient,localize⟩ := h.localized
  obtain ⟨D₀,hD₀,c₂,c₃,cs,marks⟩ := ExactFamilyGridSpheres.sampled_spheres
    (localize (K:=K) isCompact_Icc (nonempty_Icc.mpr (by linarith [h.Tpos])) Ks)
  have crossed : PhaseBalls g.Γ (shifted g orient a 1) (shifted g orient a 2) (shifted g orient a 0) :=
    ExactFamilyGridSpheres.shifted_balls h orient ha
  obtain ⟨u,v,R,hR,η,hη,hu,hv,dis,make⟩ := CurveSimultaneousPhysical.realizes (X:=Space) _ _ _ crossed
  let b := min (η/4) (g.T₀/16)
  let T : ℝ := b
  let D := D₀+2
  let L := 3*D
  have hb : 0<b := lt_min (by linarith) (by linarith [h.Tpos])
  have hd : 2≤D := by dsimp [D]; linarith
  have hl : 2*D<L := by dsimp [L]; linarith
  have hL : 0<L := by linarith
  have roomBand : Icc (a-b) (a+T+b)⊆K := by
    apply Icc_subset_Icc
    · dsimp [a]
      linarith [show b≤g.T₀/16 from min_le_right _ _,h.Tpos]
    · dsimp [a,T]
      linarith [show b≤g.T₀/16 from min_le_right _ _,h.Tpos]
  have room : Icc (a-b) (a+T+b)⊆g.T := roomBand.trans (Ks.trans interior_subset)
  have near : Icc (-b) (T+b) ⊆ ball (0:ℝ) η := by
    intro z hz
    have bound : b≤η/4 := min_le_left _ _
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    dsimp [T] at hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  refine ⟨orient,a,u,v,R,hR,hu,hv,dis,T,hb,b,hb,D,L,c₂,c₃,hd,hl,cs,room,?_⟩
  intro μ _ _ support
  have fits := CurvePhaseGridFit.windows (D:=D) (c₁:=c₂) (c₂:=c₃) hL (show 0<T from hb) (le_refl (0:ℝ)) hb
  filter_upwards [fits,marks L,eventually_ge_atTop 1] with n fit mark hn
  have hn' : 0<n := by omega
  let N := CurvePhaseGrid.count (T/(3*L)) 0 n
  let B := grid g orient a b T D L c₂ c₃ n N
  change ∀ᵐ s ∂sampleLaw μ n, Realizes s B.plus B.minus B.guard B.front (B.phase s) (commonCells s u v R)
  filter_upwards [WindowWalk.ae_samplesIn μ support n,CurveSampleDistinct.sample_injective μ n] with s supp injective
  let J := Icc (-b) (T+b)
  have pp (i : Fin N) := (fit_rear (j:=i.val) (L:=L) hn' hd).1.trans (fit i).1
  have nn (i : Fin N) := (fit_rear (j:=i.val) (L:=L) hn' hd).2.trans (fit i).1
  have ff (i : Fin N) := (fit i).2
  have recover (j : Fin 3) {S : Set ℝ} (within : S ⊆ J) (k : Fin n) (hs : s k∈shifted g orient a j '' S) :
      B.phase s k∈S ∧ s k=shifted g orient a j (B.phase s k) := by
    obtain ⟨t,ht,eq⟩ := hs
    have ph : B.phase s k=t := by
      change CurveMeasuredGrid.sitePhase _ _ _ _ (s k)=t
      rw [←eq,phase_shift h room (within ht) j]
    exact ⟨ph ▸ ht,ph ▸ eq.symm⟩
  apply make s id (B.phase s) B.plus B.minus B.guard B.front
  · intro i k hk l hl' eqn
    exact injective ((recover 0 (ff i) k hk).2.trans (eqn ▸ (recover 0 (ff i) l hl').2.symm))
  · intro i
    exact ⟨fun k hk => (recover 1 (pp i) k hk).2,fun k hk => (recover 2 (nn i) k hk).2,
      fun k hk => (recover 0 (ff i) k hk).2⟩
  · intro i p rear f g hf hg hfg
    have ne := (Finset.mem_offDiag.mp p.property).2.2
    have hP : s p.val.1 ∈ B.plus i := by simpa [coordinate] using rear _ (mem_univ p.val.1)
    have hN : s p.val.2 ∈ B.minus i := by simpa [coordinate,ne.symm] using rear _ (mem_univ p.val.2)
    obtain ⟨hp,ep⟩ := recover 1 (pp i) _ hP
    obtain ⟨hr,er⟩ := recover 2 (nn i) _ hN
    obtain ⟨hf',ef⟩ := recover 0 (ff i) _ hf
    obtain ⟨hg',eg⟩ := recover 0 (ff i) _ hg
    have pJ := pp i hp
    have absBand : a+B.phase s p.val.1∈K :=
      roomBand ⟨by linarith [pJ.1],by linarith [pJ.2]⟩
    exact physical_grid h orient hn' (D:=D) (by dsimp [D]; linarith) room s supp i p hp hf' hg' (ff i)
      ⟨ep,er,ef,eg⟩ (mark i _ hp _ hr _ hf' _ hg' hfg a absBand)
  · intro i k site
    rcases site with (hp|hn)|hf
    · exact near (pp i (recover 1 (pp i) k hp).1)
    · exact near (nn i (recover 2 (nn i) k hn).1)
    · exact near (ff i (recover 0 (ff i) k hf).1)

end Crossings.ExactFamilyGridRealization
