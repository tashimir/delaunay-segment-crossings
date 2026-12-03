-- The upper bound on a lifted walk with axial height.
import Crossings.SliceWindowTheorem
import Crossings.SliceSegmentCover
import Crossings.MeasurableSimplices

noncomputable section

namespace Crossings.SliceWalkUpper

open Set Metric MeasureTheory Crossings.SupportSlopes Crossings.SegmentCount Crossings.Occupancy
open Crossings.SliceWindowLemma Crossings.SliceSegmentCover Crossings.WindowWalk Crossings.MeasurableSimplices

variable {E U : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

def points {V : Set E} {n : ℕ} (ω : Fin n → V) (i : Fin n) : E := ω i

def region {V : Set E} {n : ℕ} (ω : Fin n → V) (i : Finset (Fin n)) : Set E :=
  simplex (sampledVertices i (points ω))

structure Selection (V : Set E) (H : E→ℝ) (d : ℕ) where
  cells (n : ℕ) (ω : Fin n → V) : Finset (Finset (Fin n))
  decision : ∀ n i, MeasurableSet {ω | i∈cells n ω}
  size : ∀ n ω i, i∈cells n ω → i.card=d+1
  lower : ∀ n ω i, i∈cells n ω → ∃ φ : Plane E, IsSupport (range (points ω)) H φ ∧
    ∀ j∈i, points ω j ∈ contacts (range (points ω)) H φ

omit [BorelSpace E] in
private theorem measurable_hits {V : Set E} {H : E→ℝ} {d n : ℕ} (rule : Selection V H d)
    (A : (Fin n→V) → Finset (Fin n) → Set E) (T : Set E)
    (test : ∀ i, MeasurableSet {ω | (A ω i ∩ T).Nonempty}) :
    Measurable (fun ω => ((hits (rule.cells n ω) (A ω) T).card:ℝ)) := by
  classical
  let B (i : Finset (Fin n)) := {ω | i∈rule.cells n ω ∧ (A ω i ∩ T).Nonempty}
  have meas i : MeasurableSet (B i) := (rule.decision _ _).inter (test i)
  have eqn (ω) : ((hits (rule.cells n ω) (A ω) T).card:ℝ) =
      ∑ i : Finset (Fin n), (B i).indicator (fun _=> (1:ℝ)) ω := by
    have h : hits (rule.cells n ω) (A ω) T = Finset.univ.filter (fun i => ω∈B i) := by
      ext i; simp [hits,B]
    rw [h]
    simpa only [indicator] using Finset.natCast_card_filter (R:=ℝ) (fun i => ω∈B i) Finset.univ
  simpa only [eqn] using Finset.measurable_fun_sum Finset.univ (fun i _ => measurable_const.indicator (meas i))

variable [SecondCountableTopology E]

private theorem closed_count_meas {V : Set E} {H : E→ℝ} {d n : ℕ} (rule : Selection V H d)
    {T : Set E} (op : IsOpen T) :
    Measurable (fun ω => ((hits (rule.cells n ω) (region ω) T).card:ℝ)) := by
  apply measurable_hits
  intro i
  apply (isOpen_closed_simplex_hits i op).measurableSet.preimage
    (show Measurable (points (V:=V) (n:=n)) from Measurable.of_eval (fun j =>
      measurable_subtype_coe.comp (measurable_pi_apply j)))

theorem interior_count_meas {V : Set E} {H : E→ℝ} {d n : ℕ} (rule : Selection V H d) (T : Set E) :
    Measurable (fun ω => ((hits (rule.cells n ω) (fun i => interior (region ω i)) T).card:ℝ)) := by
  apply measurable_hits
  intro i
  apply (isOpen_interior_simplex_hits i T).measurableSet.preimage
    (show Measurable (points (V:=V) (n:=n)) from Measurable.of_eval (fun j =>
      measurable_subtype_coe.comp (measurable_pi_apply j)))

def Belt {V : Set E} (x : E →L[ℝ] ℝ) (q : E) (r : ℝ) : Set V := {p | |x (p:E)-x q|≤r}

theorem local_moment_uniform {V Q : Set E} {I : Set ℝ} (x : E →L[ℝ] ℝ) (y : E →L[ℝ] U)
    (d : ℕ)
    {ρ D τ c C : ℝ} {J : ℕ} (hr : 0<ρ) (hτ : 0<τ) (hc : 0<c) (hC : 0<C)
    : ∃ L > (0:ℝ), ∀ (H : E→ℝ) (ν : Measure V) [IsProbabilityMeasure ν],
    (∀ q∈Q, ∀ t : ℝ, 0<t → t≤τ → Good x y H V ν I q t ρ D c J ∧ ν.real (Belt x q (D*t)) ≤ C*t) →
    ∀ (rule : Selection V H d) (q : E), q∈Q → ∀ n : ℕ, 0<n →
      let target := openBox x.toLinearMap y.toLinearMap q ρ (1/n)
      let F := fun ω => ((hits (rule.cells n ω) (region ω) target).card:ℝ)
      Integrable F (sampleLaw ν n) ∧ (∫ ω, F ω ∂sampleLaw ν n) ≤ L := by
  classical
  obtain ⟨L,M⟩ := window_count_uniform_moment d J hc hC hτ (p:=1) (by norm_num)
  refine ⟨max 1 L,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro H ν _ windows rule q hq n hn
  have npos : 0<(n:ℝ) := by exact_mod_cast hn
  let target := openBox x.toLinearMap y.toLinearMap q ρ (1/n)
  let cs := fun ω => hits (rule.cells n ω) (region ω) target
  have op : IsOpen target :=
    (isOpen_lt (x.continuous.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (y.continuous.sub continuous_const).norm continuous_const)
  have meas := closed_count_meas (n:=n) rule op
  have wp : WindowPatches ν cs c C τ J := by
    intro t lower upper
    have ht := (one_div_pos.mpr npos).trans_le lower
    obtain ⟨⟨P,card,mass,geo⟩,collect⟩ := windows q hq t ht upper
    let f : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨P.card,card,fun i => (f i).val,Belt x q (D*t),fun i => ⟨(mass _ (f i).property).1,
      (mass _ (f i).property).2.1⟩,(isClosed_le ((x.continuous.comp continuous_subtype_val).sub
        continuous_const).abs continuous_const).measurableSet,collect,?_⟩
    intro ω hit i hi j hj
    obtain ⟨sel,p,interiorHit,atq⟩ := Finset.mem_filter.mp hi
    have occ (A : Set V) (hA : A∈P) : ∃ z∈A, (z:E)∈range (points ω) := by
      let e := f.symm ⟨A,hA⟩
      have existsSite : ∃ i, ω i∈(f e).val := by
        by_contra! h; exact hit e (fun i _ => h i)
      obtain ⟨k,hk⟩ := existsSite
      exact ⟨ω k,by simpa [e] using hk,mem_range_self k⟩
    have conf := (geo _ (finite_range (points ω)) (by rintro _ ⟨k,rfl⟩; exact (ω k).property) occ).2
    obtain ⟨φ,sup,all⟩ := rule.lower n ω i sel
    have inc : region ω i ⊆ cell (range (points ω)) H φ := by
      apply convexHull_mono
      intro z hz
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
      exact all k hk
    have inBox : p ∈ Crossings.SliceWindow.box x.toLinearMap y.toLinearMap q ρ t :=
      ⟨atq.1.le.trans (mul_le_mul_of_nonneg_left lower hr.le),atq.2.le⟩
    have result := conf φ sup ⟨p,inc interiorHit,inBox⟩ _ (all j hj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,result⟩
  obtain ⟨int,bound⟩ := M ν n hn cs (fun ω i hi => rule.size _ _ _ (Finset.mem_filter.mp hi).1) meas wp
  simp only [Real.rpow_one] at int bound
  exact ⟨int,bound.trans (le_max_right ..)⟩

theorem upper_of_windows_uniform {V Q : Set E} {I : Set ℝ} (x : E →L[ℝ] ℝ) (y : E →L[ℝ] U)
    (d : ℕ) (compact : IsCompact Q)
    {ρ D τ c C : ℝ} {J : ℕ} (hr : 0<ρ) (hτ : 0<τ) (hc : 0<c) (hC : 0<C)
    : ∃ K > (0:ℝ), ∀ (H : E→ℝ) (ν : Measure V) [IsProbabilityMeasure ν],
    (∀ q∈Q, ∀ t : ℝ, 0<t → t≤τ → Good x y H V ν I q t ρ D c J ∧ ν.real (Belt x q (D*t)) ≤ C*t) →
    ∀ (rule : Selection V H d) (n : ℕ), 0<n → ∀ a b, segment ℝ a b ⊆ Q →
      (∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ a b)).card:ℝ)
        ∂sampleLaw ν n) ≤ K*(1+(n:ℝ)*|x b-x a|) := by
  obtain ⟨L,hL,loc⟩ := local_moment_uniform (Q:=Q) (I:=I) (D:=D) (J:=J) (V:=V) x y d hr hτ hc hC
  let f (v:E×E) := ‖y v.1-y v.2‖
  obtain ⟨B,hB⟩ := ((compact.prod compact).image (f:=f) (by dsimp [f]; fun_prop)).bddAbove
  let K := 1 + (1+max 0 B)/ρ
  have Kpos : 0<K := by dsimp [K]; positivity
  refine ⟨K*L,mul_pos Kpos hL,?_⟩
  intro H ν _ windows rule n hn a b hs
  have local' := loc H ν windows
  have positive : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨k,q,card,qin,cover⟩ := segment_cover x.toLinearMap y.toLinearMap a b hr (one_div_pos.mpr positive)
  let X := (n:ℝ)*|x b-x a|
  have Xpos : 0≤X := mul_nonneg positive.le (abs_nonneg _)
  have diam : ‖y b-y a‖ ≤ max 0 B :=
    (hB (mem_image_of_mem f (show (b,a)∈Q×ˢQ from ⟨hs (right_mem_segment ..), hs (left_mem_segment ..)⟩))).trans (le_max_right ..)
  have card' : (k:ℝ) ≤ K*(1+X) := by
    have upper : max (|x b - x a| / (1 / (n:ℝ))) ‖y b-y a‖ ≤ X+max 0 B := by
      apply max_le
      · simp only [one_div,div_inv_eq_mul]
        dsimp [X]; nlinarith only [le_max_left 0 B]
      · linarith
    refine card.trans ((add_le_add_right (div_le_div_of_nonneg_right upper hr.le) 1).trans ?_)
    dsimp [K]
    field_simp
    nlinarith only [hr,Xpos,mul_nonneg Xpos (le_max_left 0 B),le_max_left 0 B,mul_nonneg Xpos hr.le]
  let N := fun ω => ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ a b)).card:ℝ)
  let F (j:Fin k) := fun ω => ((hits (rule.cells n ω) (region ω) (openBox x.toLinearMap y.toLinearMap (q j) ρ (1/n))).card:ℝ)
  have hint j : Integrable (F j) (sampleLaw ν n) := (local' rule (q j) (hs (qin j)) n hn).1
  have hsum := integrable_finsetSum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hint i)
  have upper (ω) : N ω ≤ ∑ i, F i ω := by
    dsimp [N,F]
    exact_mod_cast count_le_sum_of_cover (rule.cells n ω) (region ω) cover
  have hN := hsum.mono' (interior_count_meas (n:=n) rule (segment ℝ a b)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => by simpa [N] using upper ω))
  calc
    _ ≤ ∫ ω, (∑ i, F i ω) ∂sampleLaw ν n := integral_mono hN hsum upper
    _ = ∑ i, ∫ ω, F i ω ∂sampleLaw ν n := integral_finsetSum _ (fun i _ => hint i)
    _ ≤ ∑ _ : Fin k, L := Finset.sum_le_sum (fun i _ => (local' rule (q i) (hs (qin i)) n hn).2)
    _ = (k:ℝ)*L := by simp
    _ ≤ (K*(1+X))*L := mul_le_mul_of_nonneg_right card' hL.le
    _ = _ := by ring

open Crossings.SliceWindowTheorem Crossings.Secant Crossings.RegularManifold
open scoped ENNReal

theorem axial_upper {d k : ℕ} {ι : Type*} {V Q : Set (Site (d+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site (k+1)) V ι) (Vcompact : IsCompact V)
    (Qcompact : IsCompact Q) (inside : Q ⊆ interior (convexHull ℝ V))
    {l r : ℝ} (rangeV : ∀ p∈V, axis p ∈ Icc l r)
    (submersion : ∀ p:V, axis (p:Site (d+1)) ∈ Ioo l r →
      ∃ u∈tangent V (p:Site (d+1)), axis u≠0)
    (fills : ∀ v∈Ioo l r, (convexHull ℝ V) ∩ {p | axis p=v} =
      convexHull ℝ {p∈V | axis p=v})
    {I : Set ℝ} (openI : IsOpen I) (QI : (axis (d:=d)) '' Q ⊆ I) (levels : I⊆Ioo l r)
    {m M densityLo densityHi : ℝ} (hm : 0<m) (lo : 0<densityLo) (hi : 0<densityHi) :
    ∃ K > (0:ℝ),
      ∀ (h : ℝ→ℝ), ContDiffOn ℝ 2 h (Icc l r) →
      (∀ z∈Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M) →
      ∀ (ν : Measure V) [IsProbabilityMeasure ν], (∀ A : Set V, MeasurableSet A → (∀ p∈A, axis (p:Site (d+1))∈I) →
        let H := (μH[((k+1:ℕ):ℝ)] : Measure V)
        densityLo*(H.real A/H.real univ) ≤ ν.real A ∧ ν.real A ≤ densityHi*(H.real A/H.real univ)) →
      ∀ (rule : Selection V (fun p => h (axis p)) (d+1)) (n : ℕ), 0<n → ∀ a b, segment ℝ a b ⊆ Q →
        (∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ a b)).card:ℝ)
          ∂sampleLaw ν n) ≤ K*(1+(n:ℝ)*|axis b-axis a|) := by
  obtain ⟨ρ,hρ,D,_,τ,hτ,c,hc,C,hC,J,window⟩ := slice_window_uniform atlas Vcompact Qcompact inside
    rangeV submersion fills openI QI levels (M:=M) hm lo hi
  obtain ⟨K,hK,upper⟩ := upper_of_windows_uniform (V:=V) (Q:=Q) (I:=I) (D:=D) (J:=J)
    axis transverse (d+1) Qcompact hρ hτ hc hC
  refine ⟨K,hK,?_⟩
  intro h hs bounds ν _ law
  apply upper (fun p => h (axis p)) ν
  intro q hq t ht ht₀
  obtain ⟨patches,_,belt⟩ := window h hs bounds ν law q hq t ht ht₀
  exact ⟨patches,belt⟩

end Crossings.SliceWalkUpper
