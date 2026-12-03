-- The two physical ellipsoid queries in the dimension and length experiments.
import Crossings.SoCG.ELL

noncomputable section
namespace Crossings.SoCG.ExperimentalEllipsoids
open Set MeasureTheory Secant SegmentCount Occupancy WindowWalk SliceWalkUpper SliceWalkLower
open scoped Pointwise

abbrev Space := EuclideanSpace ℝ (Fin 3)
def line (t : ℝ) : Space := WithLp.toLp 2 ![71/1000,0,t]
def axialLine (t : ℝ) : Space := WithLp.toLp 2 ![t,71/1000,0]
def longT : Set ℝ := Icc (-(247/500):ℝ) (353/500)
def triaxialAxes : Fin 3 → ℝ := ![1,3/2,2]
def Q : Set Space := line '' longT

theorem query_parameters :
    (53/500:ℝ)-(3/5)= -(247/500:ℝ) ∧ (53/500:ℝ)+(3/5)=353/500 ∧
    (53/500:ℝ)-(3/20) ∈ longT ∧ (53/500:ℝ)+(3/20) ∈ longT := by
  norm_num [longT]

private theorem segment_param (u v : ℝ) (hu : u ∈ longT) (hv : v ∈ longT) :
    segment ℝ (line u) (line v) ⊆ Q ∧
    segment ℝ (axialLine u) (axialLine v) ⊆ axialLine '' longT := by
  have mem (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) : a*u+b*v ∈ longT := by
    exact (convex_Icc _ _) hu hv ha hb hs
  constructor
  · rintro p ⟨a,b,ha,hb,hs,rfl⟩
    refine ⟨a*u+b*v,mem a b ha hb hs,?_⟩
    ext i
    fin_cases i <;> simp [line]
    linarith only [hs]
  · rintro p ⟨a,b,ha,hb,hs,rfl⟩
    refine ⟨a*u+b*v,mem a b ha hb hs,?_⟩
    ext i
    fin_cases i <;> simp [axialLine]
    linarith only [hs]

private theorem inside {t : ℝ} (ht : t ∈ longT) : (71/1000:ℝ)^2+(t/2)^2 < (1/2:ℝ)^2 := by
  rcases ht with ⟨lo,hi⟩
  nlinarith [mul_nonneg (show 0 ≤ t+247/500 by linarith) (show 0≤353/500-t by linarith)]

def prolateShell : Set Space := {p | AxialSpheroidTheorem.quadratic 2 1 p=1}

theorem prolate_D3 :
    ∃ c>(0:ℝ), ∃ C>(0:ℝ), ∃ N : ℕ,
      ∀ (rule : Selection prolateShell (fun p => ‖p‖^2) 3) (n : ℕ), N≤n → CoversHull rule n →
      ∀ u ∈ longT, ∀ v ∈ longT,
        let Z := ∫ w, ((hits (rule.cells n w) (fun i => interior (region w i))
          (segment ℝ (axialLine u) (axialLine v))).card : ℝ)
            ∂sampleLaw (ChartMass.normalizedIntrinsic prolateShell 2) n
        c*(1+n*(|v-u|/2)) ≤ Z ∧ Z ≤ C*(1+n*(|v-u|/2)) := by
  obtain ⟨c,hc,C,hC,N,H⟩ := ELL.spheroid_bounds_of_eq 1 (κ:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have shell : AxialSpheroid.stretch 2 2 1 (by norm_num) (by norm_num) '' AxialSpheroid.unit 2=prolateShell :=
    AxialSpheroidTheorem.physical_shell (k:=2) (by norm_num) (by norm_num)
  obtain ⟨_,bounds⟩ := H 1 2 (by norm_num) (by norm_num) prolateShell shell
  refine ⟨c,hc,C,hC,N,?_⟩
  intro rule n hn cover u hu v hv
  apply bounds rule n hn cover (axialLine u) (axialLine v)
  intro p hp
  obtain ⟨t,ht,rfl⟩ := (segment_param _ _ hu hv).2 hp
  have hi := (inside ht).le
  simpa [AxialSpheroidTheorem.quadratic,Fin.sum_univ_two,axialLine,add_comm] using hi

def triaxialShell : Set Space :=
  (AffineIsometryEquiv.refl ℝ Space) '' {p : Space | ∑ i,(p i/triaxialAxes i)^2=1}

theorem mem_triaxialShell (p : Space) : p ∈ triaxialShell ↔ ∑ i,(p i/triaxialAxes i)^2=1 := by
  simp [triaxialShell]

theorem triaxial_D4 :
    let μ : Measure Space := (ChartMass.normalizedIntrinsic triaxialShell 2).map Subtype.val
    ∃ C>(0:ℝ), ∃ N : ℕ, ∀ (rule : RegularTheorem.Selection triaxialShell 3) (n : ℕ), N≤n →
      ∀ u ∈ longT, ∀ v ∈ longT, RegularTheorem.expected rule μ n (line u) (line v) ≤
        C*(1+dist (line u) (line v)*(n:ℝ)^(1/(2:ℝ))) := by
  intro μ
  have ha (i : Fin 3) : 0<triaxialAxes i := by fin_cases i <;> norm_num [triaxialAxes]
  have short (i : Fin 2) : triaxialAxes 0<triaxialAxes i.succ := by
    fin_cases i <;> norm_num [triaxialAxes]
  let T := AffineIsometryEquiv.refl ℝ Space
  have h := proposition_D_4 (k:=2) (by norm_num) triaxialAxes ha short T
  simp only [T,AffineIsometryEquiv.coe_refl,Set.image_id_eq,id_eq] at h
  have sub : Q ⊆ interior {p : Space | ∑ i,(p i/triaxialAxes i)^2≤1} := by
    rw [EllipsoidBody.interior_solid triaxialAxes ha]
    rintro p ⟨t,ht,rfl⟩
    change (∑ i : Fin 3,(line t i/triaxialAxes i)^2)<1
    have hi := inside ht
    simpa [Fin.sum_univ_three,line,triaxialAxes] using hi.trans (show (1/2:ℝ)^2<1 by norm_num)
  have co : Continuous line := (PiLp.continuous_toLp 2 _).comp (continuous_pi (by intro i; fin_cases i <;> simp <;> fun_prop) : Continuous (fun t : ℝ => ![(71/1000:ℝ),0,t]))
  have comp : IsCompact Q := isCompact_Icc.image co
  obtain ⟨C,hC,N,H⟩ := h.2.2.2 Q sub comp
  exact ⟨C,hC,N,fun rule n hn u hu v hv =>
    (H rule n hn (line u) (line v) (segment_param _ _ hu hv).1).2.1⟩
end Crossings.SoCG.ExperimentalEllipsoids
