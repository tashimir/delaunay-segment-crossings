-- Mass and separation of the deterministic sampling windows on three marked arcs.
import Crossings.CurveSimultaneousRates
import Crossings.CurvePhaseGrid
import Crossings.CurveSampleDistinct

noncomputable section
namespace Crossings.CurveMeasuredGrid
open Set Filter Function MeasureTheory Occupancy CurveSimultaneousQuartets CurveSimultaneousRates
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

def sitePhase (J : Set ℝ) (F P R : ℝ → X) (x : X) : ℝ := by
  classical
  exact if x∈F '' J then invFunOn F J x else if x∈P '' J then invFunOn P J x else invFunOn R J x

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem phase_on_arcs {J : Set ℝ} {F P R : ℝ → X}
    (fi : J.InjOn F) (pi : J.InjOn P) (ri : J.InjOn R)
    (fp : Disjoint (F '' J) (P '' J)) (fr : Disjoint (F '' J) (R '' J))
    (pr : Disjoint (P '' J) (R '' J)) {v : ℝ} (hv : v∈J) :
    sitePhase J F P R (F v)=v ∧ sitePhase J F P R (P v)=v ∧ sitePhase J F P R (R v)=v := by
  classical
  have f := mem_image_of_mem F hv
  have p := mem_image_of_mem P hv
  have r := mem_image_of_mem R hv
  simp only [sitePhase,ite_eq_left f,ite_eq_left p,ite_eq_right (disjoint_right.mp fp p),
    ite_eq_right (disjoint_right.mp fr r),ite_eq_right (disjoint_right.mp pr r)]
  exact ⟨fi.leftInvOn_invFunOn hv,pi.leftInvOn_invFunOn hv,ri.leftInvOn_invFunOn hv⟩

def ofArcs (J : Set ℝ) (F P R : ℝ → X) (D L c₂ c₃ : ℝ) (n N : ℕ) : GuardGrid X n where
  count := N
  plus i := P '' CurvePhaseGrid.plus L n i.val
  minus i := R '' CurvePhaseGrid.minus L n i.val
  guard i := P '' CurvePhaseGrid.guard D L n i.val ∪ R '' CurvePhaseGrid.guard D L n i.val
  front i := F '' CurvePhaseGrid.front c₂ c₃ L n i.val
  phase x i := sitePhase J F P R (x i)

def ArcBounds (μ : Measure X) (J : Set ℝ) (f : ℝ → X) (l H : ℝ) :=
  ∀ u v : ℝ, u≤v → Icc u v⊆J →
    l*(v-u) ≤ μ.real (f '' Icc u v) ∧ μ.real (f '' Icc u v) ≤ H*(v-u)

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem ij {A B J : Set ℝ} {f : ℝ → X} (inj : J.InjOn f)
    (ha : A⊆J) (hb : B⊆J) (ab : Disjoint A B) : Disjoint (f '' A) (f '' B) := by
  apply disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  exact disjoint_left.mp ab hu (inj (hb hv) (ha hu) eq ▸ hv)

theorem valid [MeasurableEq X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (J : Set ℝ) (F P R : ℝ → X) (cf : ContinuousOn F J) (cp : ContinuousOn P J) (cr : ContinuousOn R J)
    (ip : J.InjOn P) (ir : J.InjOn R)
    (fp : Disjoint (F '' J) (P '' J)) (fr : Disjoint (F '' J) (R '' J)) (pr : Disjoint (P '' J) (R '' J))
    {D L c₂ c₃ l H : ℝ} (hd : 2≤D) (hl : 2*D<L) (cs : c₂<c₃)
    (bf : ArcBounds μ J F l H) (bp : ArcBounds μ J P l H) (br : ArcBounds μ J R l H)
    {n N : ℕ} (hn : 0<n)
    (fit : ∀ i : Fin N, CurvePhaseGrid.guard D L n i.val ⊆ J)
    (frontFit : ∀ i : Fin N, CurvePhaseGrid.front c₂ c₃ L n i.val ⊆ J)
    (cells : (Fin n → X) → Finset (Finset (Fin n)))
    (physical : ∀ᵐ s ∂sampleLaw μ n, let B := ofArcs J F P R D L c₂ c₃ n N
      Realizes s B.plus B.minus B.guard B.front (B.phase s) (cells s)) :
    (ofArcs J F P R D L c₂ c₃ n N).Valid μ cells (l/4) (4*H*D) ((1-Real.exp (-1))*l*(c₃-c₂)/2) := by
  classical
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  let t (i : Fin N) := CurvePhaseGrid.center L n i.val
  let U (i : Fin N) := CurvePhaseGrid.plus L n i.val
  let V (i : Fin N) := CurvePhaseGrid.minus L n i.val
  let G (i : Fin N) := CurvePhaseGrid.guard D L n i.val
  let W (i : Fin N) := CurvePhaseGrid.front c₂ c₃ L n i.val
  have den : 0<(n:ℝ)⁻¹ := inv_pos.mpr pos
  have ine : (0:ℝ)≤D := by linarith
  have subU (i : Fin N) : U i⊆G i := by
    apply Icc_subset_Icc
    · linarith [div_nonneg ine pos.le]
    · exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) pos.le) _
  have subV (i : Fin N) : V i⊆G i := by
    apply Icc_subset_Icc
    · exact (sub_le_self _ (div_nonneg ine pos.le)).trans (le_add_of_nonneg_right (div_nonneg (by norm_num) pos.le))
    · exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) pos.le) _
  have bounds (i : Fin N) : U i⊆J ∧ V i⊆J := ⟨(subU i).trans (fit i),(subV i).trans (fit i)⟩
  have meas (f : ℝ → X) (c : ContinuousOn f J) (u v : ℝ) (h : Icc u v⊆J) :
      MeasurableSet (f '' Icc u v) := (isCompact_Icc.image_of_continuousOn (c.mono h)).measurableSet
  have sepGuard (i j : Fin N) (ne : i≠j) : Disjoint (G i) (G j) :=
    CurvePhaseGrid.separate ine hl hn (fun eq => ne (Fin.ext eq))
  have power : (n:ℝ)^(-(2/3:ℝ))*(n:ℝ)=(n:ℝ)^(1/3:ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add pos]; norm_num
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j ne
    apply Disjoint.union_left
    · exact (ij ip (fit i) (fit j) (sepGuard i j ne)).union_right
        (pr.mono (image_mono (fit i)) (image_mono (fit j)))
    · exact (pr.symm.mono (image_mono (fit i)) (image_mono (fit j))).union_right
        (ij ir (fit i) (fit j) (sepGuard i j ne))
  · intro i
    exact ⟨meas P cp _ _ (bounds i).1,meas R cr _ _ (bounds i).2,
      (meas P cp _ _ (fit i)).union (meas R cr _ _ (fit i)),meas F cf _ _ (frontFit i)⟩
  · intro i
    exact ⟨pr.mono (image_mono (bounds i).1) (image_mono (bounds i).2),
      (image_mono (subU i)).trans subset_union_left,(image_mono (subV i)).trans subset_union_right⟩
  · intro i j
    exact (fp.mono (image_mono (frontFit i)) (image_mono (fit j))).union_right
      (fr.mono (image_mono (frontFit i)) (image_mono (fit j)))
  · intro i
    have scale : 0<(n:ℝ)^(-(2/3:ℝ)) := Real.rpow_pos_of_pos pos _
    have u := (bp _ _ (show t i ≤ t i + (1/4:ℝ)/n from le_add_of_nonneg_right (div_nonneg (by norm_num) pos.le)) (bounds i).1).1
    have v := (br _ _ (show t i+(3/2:ℝ)/n ≤ t i+(7/4:ℝ)/n from
      add_le_add_right (div_le_div_of_nonneg_right (by norm_num) pos.le) _) (bounds i).2).1
    have order : t i-D/n ≤ t i+D/n := by linarith [div_nonneg ine pos.le]
    have gu := (bp _ _ order (fit i)).2
    have gv := (br _ _ order (fit i)).2
    have w := (bf _ _ (show t i+c₂*(n:ℝ)^(-(2/3:ℝ)) ≤ t i+c₃*(n:ℝ)^(-(2/3:ℝ)) from
      add_le_add_right (mul_le_mul_of_nonneg_right cs.le scale.le) _) (frontFit i)).1
    refine ⟨(le_of_eq (by ring)).trans u,(le_of_eq (by ring)).trans v,?_,?_⟩
    · exact (measureReal_union_le _ _).trans <| (add_le_add gu gv).trans_eq (by ring)
    · have he : 0≤1-Real.exp (-1) := by simp
      have bound := mul_le_mul_of_nonneg_left w (mul_nonneg he pos.le)
      apply le_trans _ bound
      ring_nf
      linear_combination (norm := ring_nf) (1-Real.exp (-1))*l*(c₂-c₃)*power
      norm_num
  · filter_upwards [CurveSampleDistinct.sample_injective μ n,physical] with x hi phys
    refine ⟨?_,phys⟩
    intro i u hu v hv eq
    have uJ := image_mono (f:=F) (frontFit i) hu
    have vJ := image_mono (f:=F) (frontFit i) hv
    apply hi
    apply invFunOn_injOn_image F J uJ vJ
    change sitePhase J F P R (x u) = sitePhase J F P R (x v) at eq
    simpa only [sitePhase,ite_eq_left uJ,ite_eq_left vJ] using eq

end Crossings.CurveMeasuredGrid
