-- Used in fourth-order contact on a connected analytic curve.
import Crossings.AnalyticShrinkingGrid
import Crossings.CurveSimultaneousPhysical
import Crossings.CurveSampleDistinct
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section
namespace Crossings.AnalyticShrinkingPhysical
open Set Filter Metric Real CircleGeometry HelixGlobal CurveMeasuredGrid AnalyticShrinkingGrid
open PerturbedEmpty CurveQuartetGuards CurveSimultaneousQuartets CurveSimultaneousPhysical
open AnalyticQuartetTheorem CurveSimultaneousContactBalls Occupancy MeasureTheory
open scoped Topology

def grid (J : Set ℝ) (γ : Fin 3 → ℝ → Space) (D L ε T : ℝ) (n : ℕ) :=
  ofArcs J (γ 0) (γ 1) (γ 2) D L (3/2) 2 n (CurvePhaseGrid.count (T/(3*L)) ε n)

theorem physical_grid {Γ : Set Space} {γ : Fin 3 → ℝ → Space} {I J : Set ℝ} {n N : ℕ}
    {D C L c₂ c₃ : ℝ} (hn : 0<n) (hd : C+2≤D)
    (s : Fin n → Space) (supp : ∀ i, s i∈Γ)
    (i : Fin N) (p : Pair n) {v w : Fin n}
    {t r f g : ℝ} (ht : t∈CurvePhaseGrid.plus L n i.val) (hr : r∈CurvePhaseGrid.minus L n i.val)
    (hf : f∈CurvePhaseGrid.front c₂ c₃ L n i.val) (hg : g∈CurvePhaseGrid.front c₂ c₃ L n i.val)
    (phase : ∀ z∈CurvePhaseGrid.front c₂ c₃ L n i.val, sitePhase J (γ 0) (γ 1) (γ 2) (γ 0 z)=z)
    (sites : s p.val.1=γ 1 t ∧ s p.val.2=γ 2 r ∧ s v=γ 0 f ∧ s w=γ 0 g)
    (ind : AffineIndependent ℝ (![γ 1 t, γ 2 r, γ 0 f, γ 0 g] : Fin 4 → Space))
    {o : Space} {R : ℝ} (loc : Localized Γ (γ 0) (fun b => γ (rearIndex b)) I t r f g (C*(1/n)) o R) :
    let B := ofArcs J (γ 0) (γ 1) (γ 2) D L c₂ c₃ n N
    let e : Fin 4 → Fin n := ![p.val.1,p.val.2,v,w]
    AffineIndependent ℝ (s ∘ e) ∧ ∃ c : Space, ∃ R'> (0:ℝ),
      (∀ k∈quartet p.val.1 p.val.2 v w, s k∈sphere c R') ∧
      (∀ k, s k∈closedBall c R' → s k∈B.guard i ∨
        (s k∈B.front i ∧ B.phase s v≤B.phase s k ∧ B.phase s k≤B.phase s w)) := by
  intro B e
  obtain ⟨pEq,nEq,fEq,gEq⟩ := sites
  have eqn : s ∘ e = ![γ 1 t,γ 2 r,γ 0 f,γ 0 g] := by
    funext k
    fin_cases k <;> first | exact pEq | exact nEq | exact fEq | exact gEq
  refine ⟨eqn ▸ ind,o,R,loc.1,?_,?_⟩
  · intro k hk
    apply loc.2.1
    simp only [quartet,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> simp [vertices,rearIndex,pEq,nEq,fEq,gEq]
  · intro k hk
    rcases loc.2.2.1 ⟨supp k,hk⟩ with ⟨z,hz,pz⟩ | (⟨z,hz,pz⟩ | ⟨z,hz,pz⟩)
    · right
      have zw := Icc_subset_Icc hf.1 hg.2 hz.2
      refine ⟨⟨z,zw,pz⟩,?_,?_⟩
      · change sitePhase _ _ _ _ (s v)≤sitePhase _ _ _ _ (s k)
        rw [fEq,←pz,phase f hf,phase z zw]; exact hz.2.1
      · change sitePhase _ _ _ _ (s k)≤sitePhase _ _ _ _ (s w)
        rw [gEq,←pz,phase g hg,phase z zw]; exact hz.2.2
    · left; left; exact ⟨z,guarded_phase hn hd (Or.inl ht) hz.2,pz⟩
    · left; right; exact ⟨z,guarded_phase hn hd (Or.inr hr) hz.2,pz⟩

end Crossings.AnalyticShrinkingPhysical
