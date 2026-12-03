-- Counting the tetrahedra of the two analytic circles from local quartet isolation.
import Crossings.AnalyticLinkMeasuredGrid

noncomputable section
namespace Crossings.AnalyticLinkCount
open Set Filter Metric MeasureTheory MeasureTheory.Measure Real CircleGeometry Occupancy
open CurveMeasuredGrid AnalyticLinkExterior AnalyticLinkArcCharts
open CurveSimultaneousRates AnalyticLinkSampling AnalyticLinkMeasuredGrid

theorem tail {D L c₂ c₃ : ℝ} (hd : 2≤D) (hl : 2*D<L) (cs : c₂<c₃)
    (cells : (n : ℕ) → (Fin n → Space) → Finset (Finset (Fin n)))
    (physical : ∀ᶠ n : ℕ in atTop, Realized (grid D L c₂ c₃ n (CurvePhaseGrid.count (1/(3*L)) 0 n)) (cells n)) :
    ∃ b>0, ∃ c>0,
      (∀ᶠ n : ℕ in atTop, (sampleLaw sampling n).real {x | ((cells n x).card:ℝ) < b*(n:ℝ)^(4/3:ℝ)} ≤
        exp (-c*(n:ℝ)^(1/3:ℝ))) ∧
      (∀ᵐ stream ∂Measure.infinitePi (fun _ : ℕ => sampling), ∀ᶠ n : ℕ in atTop,
        b*(n:ℝ)^(4/3:ℝ) ≤ ((cells n (fun i : Fin n => stream i)).card:ℝ)) := by
  have lp : 0<L := by linarith
  have j : 0<1/(3*L) := by positivity
  have pp := bounds.lower_pos
  have pp' : 0<1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have gap := sub_pos.mpr cs
  have w : 0<(1-exp (-1))*bounds.lower*(c₃-c₂)/2 := by positivity
  have est := grid_conclusion (ε:=0) (J:=1/(3*L)) (K:=1/(3*L)+1) (A:=4*bounds.upper*D)
    sampling cells le_rfl (by norm_num) j (by positivity) (show 0<bounds.lower/4 by positivity) w (by
      filter_upwards [eventually_valid hd hl cs (le_refl (0:ℝ)), physical,eventually_ge_atTop 1] with n valid geom hn
      obtain ⟨lo,hi⟩ := CurvePhaseGrid.size j.le (le_refl (0:ℝ)) hn
      exact ⟨_,lo,hi,valid _ geom⟩)
  simpa using est

theorem shifted_valid {a T b D L c₂ c₃ : ℝ}
    (hT : 0<T) (hb : 0<b) (room : Icc (a-b) (a+T+b) ⊆ window)
    (hd : 2≤D) (hl : 2*D<L) (cs : c₂<c₃) :
    let J := Icc (-b) (T+b)
    let F := fun (i : Fin 3) v => arcPoint i (a+v)
    ∀ᶠ n : ℕ in atTop, let B := ofArcs J (F 0) (F 1) (F 2) D L c₂ c₃ n (CurvePhaseGrid.count (T/(3*L)) 0 n)
      ∀ cells : (Fin n → Space) → Finset (Finset (Fin n)), Realized B cells →
        B.Valid sampling cells (bounds.lower/4) (4*bounds.upper*D) ((1-exp (-1))*bounds.lower*(c₃-c₂)/2) := by
  let J := Icc (-b) (T+b)
  let F := fun (i : Fin 3) v => arcPoint i (a+v)
  have into : MapsTo (fun v => a+v) J window := fun u hu => room ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have incl (i : Fin 3) : F i '' J ⊆ arcPoint i '' window := by
    rintro _ ⟨u,hu,rfl⟩
    exact mem_image_of_mem _ (into hu)
  have inj (i : Fin 3) : J.InjOn (F i) := fun _ hx _ hy eq =>
    add_left_cancel (injective_chart i (into hx) (into hy) eq)
  have cont (i : Fin 3) : ContinuousOn (F i) J := by
    have eq : F i=fun u => AnalyticLinkEmbedding.curve (branch i) (a+u+offset i) := funext fun _ => param i _
    rw [eq]
    exact ((continuous_iff_continuousAt.mpr (fun x => (AnalyticLinkEmbedding.analytic_curve (branch i) x).continuousAt)).comp
      ((continuous_const.add continuous_id).add continuous_const)).continuousOn
  have bound (i : Fin 3) : ArcBounds sampling J (F i) bounds.lower bounds.upper := by
    intro u v uv sj
    have au : a+u∈window := into (sj (left_mem_Icc.mpr uv))
    have av : a+v∈window := into (sj (right_mem_Icc.mpr uv))
    have bw := bounds.charts i (a+u) (a+v) (by linarith) (Icc_subset_Icc au.1 av.2)
    have eq : F i '' Icc u v=arcPoint i '' Icc (a+u) (a+v) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨a+y,⟨by linarith [hy.1],by linarith [hy.2]⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y-a,⟨by linarith [hy.1],by linarith [hy.2]⟩,by simp [F]⟩
    rw [eq]
    simpa using bw
  have apart (i j : Fin 3) (ne : i≠j) := (disjoint_charts ne).mono (incl i) (incl j)
  have fit := CurvePhaseGridFit.windows (D:=D) (c₁:=c₂) (c₂:=c₃)
    (show 0<L by linarith) hT (le_rfl : (0:ℝ)≤0) hb
  filter_upwards [fit,eventually_ge_atTop 1] with n hf hn
  dsimp only
  intro cells hyp
  exact CurveMeasuredGrid.valid sampling J (F 0) (F 1) (F 2) (cont 0) (cont 1) (cont 2)
    (inj 1) (inj 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide)) hd hl cs
    (bound 0) (bound 1) (bound 2) (by omega) (fun i => (hf i).1) (fun i => (hf i).2) cells hyp

end Crossings.AnalyticLinkCount
