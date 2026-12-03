-- Recovery of the phases of all three sampled arcs from the sphere powers.
import Crossings.ExactFamilyChartsGeometry
import Crossings.CurveMeasuredGrid
import Crossings.CurveSimultaneousPhysical

noncomputable section
namespace Crossings.ExactFamilyGridWindows
open Set Filter Metric MeasureTheory CircleGeometry CurveMeasuredGrid CurveSimultaneousPhysical
open CurveQuartetGuards CurveSimultaneousQuartets ExactFamilyCharts Occupancy
open scoped Topology

def arc (g : Charts) (p : Bool) (i : Fin 3) : ℝ→Space := ![g.front,g.rear p,g.rear (!p)] i
def shifted (g : Charts) (p : Bool) (a : ℝ) (i : Fin 3) (w : ℝ) : Space := arc g p i (a+w)
def grid (g : Charts) (p : Bool) (a b T D L c₂ c₃ : ℝ) (n N : ℕ) :=
  ofArcs (Icc (-b) (T+b)) (shifted g p a 0) (shifted g p a 1) (shifted g p a 2) D L c₂ c₃ n N

theorem phase_zero {g : Charts} (h : Hyp g) (p : Bool) (i : Fin 3) {t v : ℝ}
    (ht : t∈g.T) (hv : v∈g.J) : g.P t (arc g p i v)=0 ↔ v=t := by
  have Q : (v,t)∈g.J ×ˢ g.T := ⟨hv,ht⟩
  fin_cases i
  · change g.P t (g.front v)=0 ↔ v=t
    rw [h.factorF t ht v hv]
    simp [(h.positiveF _ Q).ne',sub_eq_zero]
  · change g.P t (g.rear p v)=0 ↔ v=t
    rw [h.factorR p t ht v hv]
    simp [(h.positiveR p _ Q).ne',sub_eq_zero]
  · change g.P t (g.rear (!p) v)=0 ↔ v=t
    rw [h.factorR (!p) t ht v hv]
    simp [(h.positiveR (!p) _ Q).ne',sub_eq_zero]

theorem same_phase {g : Charts} (h : Hyp g) (p : Bool) (i j : Fin 3) {t v : ℝ}
    (ht : t∈g.T) (hv : v∈g.J) (eq : arc g p i t=arc g p j v) : v=t :=
  (phase_zero h p j ht hv).mp (eq ▸ (phase_zero h p i ht (h.time_chart ht)).mpr rfl)

theorem separated {g : Charts} (h : Hyp g) (p : Bool) : (∀ i, g.T.InjOn (arc g p i)) ∧
    ∀ i j, i≠j → Disjoint (arc g p i '' g.T) (arc g p j '' g.T) := by
  constructor
  · exact fun i _ ht _ hv e => (same_phase h p i i ht (h.time_chart hv) e).symm
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    have same := same_phase h p i j hu (h.time_chart hv) eq.symm
    subst v
    have d := h.distinct u hu
    cases p <;> fin_cases i <;> fin_cases j <;>
      simp [arc] at eq ne <;> tauto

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

theorem phase_shift {g : Charts} (h : Hyp g) {p : Bool} {a b T : ℝ}
    (room : Icc (a-b) (a+T+b) ⊆ g.T) {u : ℝ} (hu : u∈Icc (-b) (T+b)) (i : Fin 3) :
    sitePhase (Icc (-b) (T+b)) (shifted g p a 0) (shifted g p a 1) (shifted g p a 2) (shifted g p a i u)=u := by
  let J := Icc (-b) (T+b)
  have inW (v) (hv : v∈J) : a+v∈g.T := room ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have incl (i : Fin 3) : shifted g p a i '' J ⊆ arc g p i '' g.T := by
    rintro _ ⟨v,hv,rfl⟩
    exact mem_image_of_mem _ (inW v hv)
  obtain ⟨inject,apart⟩ := separated h p
  have inj (i : Fin 3) : J.InjOn (shifted g p a i) :=
    fun x hx y hy eqn => add_left_cancel (inject i (inW x hx) (inW y hy) eqn)
  have dis (i j : Fin 3) (ne : i≠j) := (apart i j ne).mono (incl i) (incl j)
  have out := phase_on_arcs (inj 0) (inj 1) (inj 2)
    (dis 0 1 (by decide)) (dis 0 2 (by decide)) (dis 1 2 (by decide)) hu
  fin_cases i <;> first | exact out.1 | exact out.2.1 | exact out.2.2

theorem physical_grid {g₀ : Charts} (hyp : Hyp g₀) (rear : Bool) {a b T D D₀ L c₂ c₃ : ℝ} {n N : ℕ} (hn : 0<n) (hd : D₀+1/4≤D)
    (room : Icc (a-b) (a+T+b) ⊆ g₀.T) (s : Fin n → Space) (supp : ∀ i, s i∈g₀.Γ)
    (i : Fin N) (p : Pair n) {v w : Fin n}
    {t r f g : ℝ} (ht : t∈CurvePhaseGrid.plus L n i.val)
    (hf : f∈CurvePhaseGrid.front c₂ c₃ L n i.val) (hg : g∈CurvePhaseGrid.front c₂ c₃ L n i.val)
    (fit : CurvePhaseGrid.front c₂ c₃ L n i.val ⊆ Icc (-b) (T+b))
    (sites : s p.val.1=shifted g₀ rear a 1 t ∧ s p.val.2=shifted g₀ rear a 2 r ∧
      s v=shifted g₀ rear a 0 f ∧ s w=shifted g₀ rear a 0 g)
    (mark : AffineIndependent ℝ (![g₀.rear rear (a+t),g₀.rear (!rear) (a+r),g₀.front (a+f),g₀.front (a+g)] : Fin 4→Space) ∧
      ∃ c : Space, ∃ R> (0:ℝ), ({g₀.rear rear (a+t),g₀.rear (!rear) (a+r),g₀.front (a+f),g₀.front (a+g)}:Set Space) ⊆ sphere c R ∧
        g₀.Γ ∩ closedBall c R ⊆ ExactFamilyEnclosure.allowed (g₀.H rear) (a+t) D₀ (1/n) (a+f) (a+g)) :
    let B := grid g₀ rear a b T D L c₂ c₃ n N
    let e : Fin 4 → Fin n := ![p.val.1,p.val.2,v,w]
    AffineIndependent ℝ (s ∘ e) ∧ ∃ c : Space, ∃ R> (0:ℝ),
      (∀ k∈quartet p.val.1 p.val.2 v w, s k∈sphere c R) ∧
      (∀ k, s k∈closedBall c R → s k∈B.guard i ∨
        (s k∈B.front i ∧ B.phase s v≤B.phase s k ∧ B.phase s k≤B.phase s w)) := by
  classical
  intro B e
  obtain ⟨ind,c,R,hr,onS,loc⟩ := mark
  obtain ⟨pEq,nEq,fEq,gEq⟩ := sites
  have eqn : s ∘ e = ![g₀.rear rear (a+t),g₀.rear (!rear) (a+r),g₀.front (a+f),g₀.front (a+g)] := by
    funext k
    fin_cases k <;> first | exact pEq | exact nEq | exact fEq | exact gEq
  refine ⟨eqn ▸ ind,c,R,hr,?_,?_⟩
  · intro k hk
    apply onS
    simp only [quartet,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> simp [pEq,nEq,fEq,gEq,shifted,arc]
  · intro k hk
    rcases loc ⟨supp k,hk⟩ with ⟨z,hz,pz⟩ | (⟨z,hz,pz⟩ | ⟨z,hz,pz⟩)
    · right
      have lo : f≤z-a := by linarith [hz.1]
      have hi : z-a≤g := by linarith [hz.2]
      have zw := Icc_subset_Icc hf.1 hg.2 (show z-a∈Icc f g from ⟨lo,hi⟩)
      have sk : s k=shifted g₀ rear a 0 (z-a) := by simpa [shifted,arc,Charts.H] using pz.symm
      refine ⟨⟨z-a,zw,sk.symm⟩,?_,?_⟩
      · change sitePhase _ _ _ _ (s v)≤sitePhase _ _ _ _ (s k)
        rw [fEq,sk,phase_shift hyp room (fit hf) 0,phase_shift hyp room (fit zw) 0]
        exact lo
      · change sitePhase _ _ _ _ (s k)≤sitePhase _ _ _ _ (s w)
        rw [gEq,sk,phase_shift hyp room (fit hg) 0,phase_shift hyp room (fit zw) 0]
        exact hi
    · left; left
      exact ⟨z-a,absorb_rear hn hd ht hz,by simpa [shifted,arc,Charts.H] using pz⟩
    · left; right
      exact ⟨z-a,absorb_rear hn hd ht hz,by simpa [shifted,arc,Charts.H] using pz⟩

end Crossings.ExactFamilyGridWindows
