-- Transfer localized four-site spheres to the guards of a translated grid.
import Crossings.AnalyticLinkCount
import Crossings.CurveSimultaneousPhysical

noncomputable section
namespace Crossings.AnalyticLinkShiftedWindows

open Set Filter Metric MeasureTheory CircleGeometry AnalyticLinkStereography AnalyticLinkHeights
open AnalyticLinkProjection AnalyticLinkExterior AnalyticLinkArcCharts AnalyticLinkEmbedding
open AnalyticLinkSampling AnalyticLinkMeasuredGrid CurveMeasuredGrid CurveQuartetGuards Occupancy
open CurveSimultaneousContactBalls CurveSimultaneousPhysical CurveSimultaneousQuartets
open scoped Topology ENNReal

def shifted (a : ℝ) (i : Fin 3) (w : ℝ) : Space := arcPoint i (a+w)

def Marked (t r f g D h : ℝ) : Prop :=
  let P := rho t
  let N := rho (r+phase)
  let F := beta f
  let G := beta g
  AffineIndependent ℝ (![P,N,F,G] : Fin 4 → Space) ∧
    ∃ c : Space, ∃ R> (0:ℝ), ({P,N,F,G}:Set Space) ⊆ sphere c R ∧
    link ∩ closedBall c R ⊆ beta '' Icc f g ∪ (rho '' Icc (t-D*h) (t+D*h) ∪
      (fun u => rho (u+phase)) '' Icc (t-D*h) (t+D*h))

def grid (a b T D L c₂ c₃ : ℝ) (n N : ℕ) :=
  ofArcs (Icc (-b) (T+b)) (shifted a 0) (shifted a 1) (shifted a 2) D L c₂ c₃ n N

theorem sample_on_link (n : ℕ) : ∀ᵐ s ∂sampleLaw sampling n, ∀ i, s i∈link := by
  have cm (i : Bool) : Measurable (curve i) :=
    (continuous_iff_continuousAt.mpr (fun t => (analytic_curve i t).continuousAt)).measurable
  have ms (i : Bool) : MeasurableSet (range (curve i)) := by
    rw [←image_fundamental]
    exact measurableSet_Ico.image_of_measurable_injOn (cm i) (fundamental_inj i)
  have m : MeasurableSet link := (ms true).union (ms false)
  have vanish (i : Bool) : raw i linkᶜ=0 := by
    rw [raw,Measure.map_apply (cm i) m.compl]
    have pre : curve i ⁻¹' linkᶜ = ∅ := by
      ext t
      cases i <;> simp [curve,link]
    simp [pre]
  have ae : ∀ᵐ z ∂sampling, z∈link := by
    rw [ae_iff,show {x | x∉link}=linkᶜ by rfl,sampling,Measure.smul_apply,Measure.add_apply,vanish,vanish]
    simp
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => sampling) i).quasiMeasurePreserving.ae ae

theorem absorb_rear {a D D₀ L t z : ℝ} {n j : ℕ} (hn : 0<n) (hD : D₀+1/4≤D)
    (ht : t∈CurvePhaseGrid.plus L n j)
    (hz : z ∈ Icc ((a+t)-D₀*(1/n)) ((a+t)+D₀*(1/n))) :
    z-a ∈ CurvePhaseGrid.guard D L n j := by
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨tl,tu⟩ := ht
  obtain ⟨zl,zu⟩ := hz
  dsimp [CurvePhaseGrid.guard]
  have d : D₀/(n:ℝ)+(1/4:ℝ)/n≤D/n := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right hD pos.le
  have offset : 0≤(1/4:ℝ)/n := by positivity
  rw [mul_one_div] at zl zu
  constructor <;> linarith

theorem phase_shift {a b T : ℝ} (room : Icc (a-b) (a+T+b) ⊆ window)
    {u : ℝ} (hu : u∈Icc (-b) (T+b)) (i : Fin 3) :
    sitePhase (Icc (-b) (T+b)) (shifted a 0) (shifted a 1) (shifted a 2) (shifted a i u)=u := by
  let J := Icc (-b) (T+b)
  have inW (v) (hv : v∈J) : a+v∈window := room ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have incl (i : Fin 3) : shifted a i '' J ⊆ arcPoint i '' window := by
    rintro _ ⟨v,hv,rfl⟩
    exact mem_image_of_mem _ (inW v hv)
  have inj (i : Fin 3) : J.InjOn (shifted a i) :=
    fun x hx y hy eqn => add_left_cancel (injective_chart i (inW x hx) (inW y hy) eqn)
  have dis (i j : Fin 3) (ne : i≠j) := (disjoint_charts ne).mono (incl i) (incl j)
  have out := phase_on_arcs (inj 0) (inj 1) (inj 2)
    (dis 0 1 (by decide)) (dis 0 2 (by decide)) (dis 1 2 (by decide)) hu
  fin_cases i <;> first | exact out.1 | exact out.2.1 | exact out.2.2

theorem physical_grid {a b T D D₀ L c₂ c₃ : ℝ} {n N : ℕ} (hn : 0<n) (hd : D₀+1/4≤D)
    (room : Icc (a-b) (a+T+b) ⊆ window) (s : Fin n → Space) (supp : ∀ i, s i∈link)
    (i : Fin N) (p : Pair n) {v w : Fin n}
    {t r f g : ℝ} (ht : t∈CurvePhaseGrid.plus L n i.val)
    (hf : f∈CurvePhaseGrid.front c₂ c₃ L n i.val) (hg : g∈CurvePhaseGrid.front c₂ c₃ L n i.val)
    (fit : CurvePhaseGrid.front c₂ c₃ L n i.val ⊆ Icc (-b) (T+b))
    (sites : s p.val.1=shifted a 1 t ∧ s p.val.2=shifted a 2 r ∧
      s v=shifted a 0 f ∧ s w=shifted a 0 g)
    (mark : Marked (a+t) (a+r) (a+f) (a+g) D₀ (1/n)) :
    let B := grid a b T D L c₂ c₃ n N
    let e : Fin 4 → Fin n := ![p.val.1,p.val.2,v,w]
    AffineIndependent ℝ (s ∘ e) ∧ ∃ c : Space, ∃ R> (0:ℝ),
      (∀ k∈quartet p.val.1 p.val.2 v w, s k∈sphere c R) ∧
      (∀ k, s k∈closedBall c R → s k∈B.guard i ∨
        (s k∈B.front i ∧ B.phase s v≤B.phase s k ∧ B.phase s k≤B.phase s w)) := by
  classical
  intro B e
  obtain ⟨ind,c,R,hr,onS,loc⟩ := mark
  obtain ⟨pEq,nEq,fEq,gEq⟩ := sites
  have eqn : s ∘ e = ![rho (a+t),rho ((a+r)+phase),beta (a+f),beta (a+g)] := by
    funext k
    fin_cases k <;> first | exact pEq | exact nEq | exact fEq | exact gEq
  refine ⟨eqn ▸ ind,c,R,hr,?_,?_⟩
  · intro k hk
    apply onS
    simp only [quartet,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> simp [pEq,nEq,fEq,gEq,shifted,arcPoint]
  · intro k hk
    rcases loc ⟨supp k,hk⟩ with ⟨z,hz,pz⟩ | (⟨z,hz,pz⟩ | ⟨z,hz,pz⟩)
    · right
      have lo : f≤z-a := by linarith [hz.1]
      have hi : z-a≤g := by linarith [hz.2]
      have zw := Icc_subset_Icc hf.1 hg.2 (show z-a∈Icc f g from ⟨lo,hi⟩)
      have sk : s k=shifted a 0 (z-a) := by simpa [shifted,arcPoint] using pz.symm
      refine ⟨⟨z-a,zw,sk.symm⟩,?_,?_⟩
      · change sitePhase _ _ _ _ (s v)≤sitePhase _ _ _ _ (s k)
        rw [fEq,sk,phase_shift room (fit hf) 0,phase_shift room (fit zw) 0]
        exact lo
      · change sitePhase _ _ _ _ (s k)≤sitePhase _ _ _ _ (s w)
        rw [gEq,sk,phase_shift room (fit hg) 0,phase_shift room (fit zw) 0]
        exact hi
    · left; left
      exact ⟨z-a,absorb_rear hn hd ht hz,by simpa [shifted,arcPoint] using pz⟩
    · left; right
      exact ⟨z-a,absorb_rear hn hd ht hz,by simpa [shifted,arcPoint] using pz⟩

end Crossings.AnalyticLinkShiftedWindows
