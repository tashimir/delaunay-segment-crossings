-- Counting the same crossed tetrahedra across a fixed band of any three regular arcs.
import Crossings.CurveArcSampling
import Crossings.CurvePhaseGridFit
import Crossings.CurveSimultaneousPhysical
import Crossings.CurveSelectionExpectation

noncomputable section
namespace Crossings.ExactFamilyRates
open Set Filter Metric MeasureTheory MeasureTheory.Measure Real CircleGeometry Occupancy
open CurveMeasuredGrid CurveSimultaneousRates CurveSimultaneousQuartets

def grid (F : Fin 3 → ℝ → Space) (a T b D L c₂ c₃ : ℝ) (n : ℕ) :=
  ofArcs (Icc (-b) (T+b)) (fun v => F 0 (a+v)) (fun v => F 1 (a+v)) (fun v => F 2 (a+v))
    D L c₂ c₃ n (CurvePhaseGrid.count (T/(3*L)) 0 n)

def Realization (μ : Measure Space) (F : Fin 3 → ℝ → Space) (a T b D L c₂ c₃ : ℝ)
    (cells : (n : ℕ) → (Fin n → Space) → Finset (Finset (Fin n))) := ∀ᶠ n : ℕ in atTop,
  ∀ᵐ s ∂sampleLaw μ n, let B := grid F a T b D L c₂ c₃ n
    Realizes s B.plus B.minus B.guard B.front (B.phase s) (cells n s)

theorem tail (μ : Measure Space) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (J : Set ℝ) (F : Fin 3 → ℝ → Space) {a T b D L c₂ c₃ l H : ℝ}
    (ct : ∀ i, ContinuousOn (F i) J) (inj : ∀ i, J.InjOn (F i))
    (sep : ∀ i j : Fin 3, i≠j → Disjoint (F i '' J) (F j '' J))
    (mass : ∀ i, ArcBounds μ J (F i) l H) (lp : 0<l)
    (hT : 0<T) (hb : 0<b) (room : Icc (a-b) (a+T+b)⊆J)
    (hd : 2≤D) (hl : 2*D<L) (cs : c₂<c₃)
    (cells : (n : ℕ) → (Fin n → Space) → Finset (Finset (Fin n)))
    (phys : Realization μ F a T b D L c₂ c₃ cells) :
    ∃ q>0, ∃ c>0,
      (∀ᶠ n : ℕ in atTop, (sampleLaw μ n).real {x | ((cells n x).card:ℝ)<q*(n:ℝ)^(4/3:ℝ)} ≤
        exp (-c*(n:ℝ)^(1/3:ℝ))) ∧
      (∀ᵐ stream ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
        q*(n:ℝ)^(4/3:ℝ) ≤ ((cells n (fun i : Fin n => stream i)).card:ℝ)) := by
  let I:=Icc (-b) (T+b)
  let f (i : Fin 3) (v : ℝ) := F i (a+v)
  have into : MapsTo (fun v => a+v) I J := fun u hu => room ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have im (i : Fin 3) : f i '' I ⊆ F i '' J := by
    rintro _ ⟨u,hu,rfl⟩
    exact mem_image_of_mem _ (into hu)
  have ii (i : Fin 3) : I.InjOn (f i) := fun _ hx _ hy eq => add_left_cancel (inj i (into hx) (into hy) eq)
  have co (i : Fin 3) : ContinuousOn (f i) I := (ct i).comp (continuous_const.add continuous_id).continuousOn into
  have dis (i j : Fin 3) (ne : i≠j) := (sep i j ne).mono (im i) (im j)
  have bd (i : Fin 3) : ArcBounds μ I (f i) l H := by
    intro u v uv sub
    have inc : Icc (a+u) (a+v) ⊆ J := by
      intro z hz
      have w : z-a∈Icc u v := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      simpa using into (sub w)
    have eq : f i '' Icc u v = F i '' Icc (a+u) (a+v) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨a+y,⟨by linarith [hy.1],by linarith [hy.2]⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y-a,⟨by linarith [hy.1],by linarith [hy.2]⟩,by simp [f]⟩
    rw [eq]
    simpa using mass i (a+u) (a+v) (by linarith) inc
  have hL : 0<L := by linarith
  have j : 0<T/(3*L) := by positivity
  have pp : 0<1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have gap := sub_pos.mpr cs
  have est := grid_conclusion (ε:=0) (J:=T/(3*L)) (K:=T/(3*L)+1) (A:=4*H*D)
    μ cells le_rfl (by norm_num) j (by positivity) (show 0<l/4 by positivity)
    (show 0<(1-exp (-1))*l*(c₃-c₂)/2 by positivity) (by
      filter_upwards [phys,CurvePhaseGridFit.windows (D:=D) (c₁:=c₂) (c₂:=c₃) hL hT (le_rfl : (0:ℝ)≤0) hb,
        eventually_ge_atTop 1] with n real fit hn
      obtain ⟨lo,hi⟩ := CurvePhaseGrid.size j.le (le_refl (0:ℝ)) hn
      exact ⟨grid F a T b D L c₂ c₃ n,lo,hi,CurveMeasuredGrid.valid μ I (f 0) (f 1) (f 2)
        (co 0) (co 1) (co 2) (ii 1) (ii 2) (dis 0 1 (by decide)) (dis 0 2 (by decide))
        (dis 1 2 (by decide)) hd hl cs (bd 0) (bd 1) (bd 2) (by omega)
        (fun i => (fit i).1) (fun i => (fit i).2) (cells n) real⟩)
  simpa using est

end Crossings.ExactFamilyRates
