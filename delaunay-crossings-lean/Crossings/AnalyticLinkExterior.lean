-- A uniform strictly positive sphere power outside the interiors of the three marked arcs, including their endpoints.
import Crossings.AnalyticLinkEmbedding
import Crossings.AnalyticLinkContactFamily

noncomputable section
namespace Crossings.AnalyticLinkExterior

open Set Function Real Metric CircleGeometry AnalyticLinkHeights AnalyticLinkStereography AnalyticLinkProjection
open AnalyticLinkCircles AnalyticLinkEmbedding Topology
open scoped Topology

def arc (s : ℝ) : Set Angle := ((↑) : ℝ → Angle) '' Ioo (-1/10+s) (11/10+s)

def windows (front : Bool) : Set Angle := if front then arc 0 else arc 0 ∪ arc phase

def interiors : Set Space := circle true '' windows true ∪ circle false '' windows false

def exterior : Set Space := circle true '' (windows true)ᶜ ∪ circle false '' (windows false)ᶜ

theorem open_arcs (s : ℝ) : IsOpen (arc s) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem compact_exterior : IsCompact exterior := by
  let : Fact (0<(2*π : ℝ)) := ⟨by positivity⟩
  let : CompactSpace Angle := inferInstanceAs (CompactSpace (AddCircle (2*π : ℝ)))
  have op (f : Bool) : IsOpen (windows f) := by
    cases f
    · exact (open_arcs _).union (open_arcs _)
    · exact open_arcs _
  exact (((op true).isClosed_compl.isCompact).image (continuous_circle true)).union
    (((op false).isClosed_compl.isCompact).image (continuous_circle false))

theorem complementary : exterior=link \ interiors := by
  have nc (x y : Angle) : circle true x≠circle false y := by
    induction x using Angle.induction_on with | _ x =>
      induction y using Angle.induction_on with | _ y => exact separate x y
  have L : link=range (circle true)∪range (circle false) := by rw [range_circle,range_circle]; rfl
  rw [L]
  ext p
  constructor
  · rintro (⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)
    · refine ⟨Or.inl (mem_range_self x),?_⟩
      rintro (⟨x',hx',eq⟩|⟨y',_,eq⟩)
      · exact hx (circle_injective true eq ▸ hx')
      · exact nc x y' eq.symm
    · refine ⟨Or.inr (mem_range_self y),?_⟩
      rintro (⟨x',_,eq⟩|⟨y',hy',eq⟩)
      · exact nc x' y eq
      · exact hy (circle_injective false eq ▸ hy')
  · rintro ⟨(⟨x,rfl⟩|⟨y,rfl⟩),outside⟩
    · exact Or.inl ⟨x,(fun hx => outside <| Or.inl ⟨x,hx,rfl⟩),rfl⟩
    · exact Or.inr ⟨y,(fun hy => outside <| Or.inr ⟨y,hy,rfl⟩),rfl⟩

private theorem angle_of_orbit {v w : ℝ} (o : orbit (v-w)) : (v : Angle)=(w : Angle) := by
  obtain ⟨n,h⟩ := o
  apply sub_eq_zero.mp
  rw [←Angle.coe_sub,Angle.coe_eq_zero_iff]
  exact ⟨n,by simpa only [zsmul_eq_mul] using h⟩

private theorem at_phase {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (s : ℝ) : ((t+s : ℝ):Angle)∈arc s :=
  ⟨t+s,⟨by linarith [ht.1],by linarith [ht.2]⟩,rfl⟩

theorem positive_on_exterior {t : ℝ} (ht : t∈Icc (0:ℝ) 1) {p : Space} (hp : p∈exterior) :
    0<ballPower t p := by
  rcases hp with ⟨θ,ho,rfl⟩ | ⟨θ,ho,rfl⟩
  · induction θ using Angle.induction_on with | _ u =>
      change 0<ballPower t (beta u)
      rw [(powers ht u).1]
      apply mul_pos (weight_positive _ ht) ((front_nonneg _).lt_of_ne _)
      intro eq
      apply ho
      change (u : Angle)∈arc 0
      rw [angle_of_orbit ((front_contacts _).mp eq.symm)]
      simpa only [add_zero] using at_phase ht 0
  · induction θ using Angle.induction_on with | _ u =>
      change 0<ballPower t (rho u)
      rw [(powers ht u).2]
      apply mul_pos (weight_positive _ ht) ((rear_nonneg _).lt_of_ne _)
      intro eq
      apply ho
      rcases (rear_contacts _).mp eq.symm with h|h
      · apply Or.inl
        rw [angle_of_orbit h]
        simpa only [add_zero] using at_phase ht 0
      · apply Or.inr
        rw [show u-t-phase=u-(t+phase) by ring] at h
        rw [angle_of_orbit h]
        exact at_phase ht phase

theorem continuousAt_power {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (p : Space) :
    ContinuousAt (fun w : ℝ × Space => ballPower w.1 w.2) (t,p) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hc : ContinuousAt ballCenter t := by
    let f (s : ℝ) : Fin 3 → ℝ := ![-(linear s).1/poleValue 3 (linear s),
      -(linear s).2.1/poleValue 3 (linear s),-(linear s).2.2.2/poleValue 3 (linear s)]
    change ContinuousAt (L ∘ f) t
    apply L.continuous.continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    have den : ContinuousAt (fun s : ℝ => poleValue 3 (linear s)) t := by dsimp [poleValue,linear]; fun_prop
    have A : Continuous (fun s : ℝ => linear s) := by dsimp [linear]; fun_prop
    fin_cases i
    · exact (continuous_fst.comp A).continuousAt.neg.div den (pole_positive ht).ne'
    · exact (continuous_fst.comp (continuous_snd.comp A)).continuousAt.neg.div den (pole_positive ht).ne'
    · exact (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp A))).continuousAt.neg.div den (pole_positive ht).ne'
  have hr : ContinuousAt ballRadius t := by
    have num : Continuous (fun s : ℝ => √(quad (linear s)-3^2)) := by dsimp [quad,linear]; fun_prop
    have den : ContinuousAt (fun s : ℝ => poleValue 3 (linear s)) t := by dsimp [poleValue,linear]; fun_prop
    exact num.continuousAt.div den (pole_positive ht).ne'
  exact (((continuousAt_snd.sub (hc.comp_of_eq continuousAt_fst rfl)).norm.pow 2).sub ((hr.comp_of_eq continuousAt_fst rfl).pow 2))

theorem uniform_margin : ∃ c : ℝ, 0<c ∧ ∀ t∈Icc (0:ℝ) 1, ∀ p∈link \ interiors, c≤ballPower t p := by
  let K := Icc (0:ℝ) 1 ×ˢ exterior
  have compact : IsCompact K := isCompact_Icc.prod compact_exterior
  have c : ContinuousOn (fun w : ℝ × Space => ballPower w.1 w.2) K :=
    fun w hw => (continuousAt_power hw.1 w.2).continuousWithinAt
  obtain ⟨c,hc,h⟩ := compact.exists_forall_le' c (fun w hw => positive_on_exterior hw.1 hw.2)
  exact ⟨c,hc,fun t ht p hp => h (t,p) ⟨ht,complementary.symm ▸ hp⟩⟩

theorem relative_openness : IsOpen (((↑) : link → Space) ⁻¹' interiors) := by
  have eq : ((↑) : link → Space) ⁻¹' interiors=(((↑) : link → Space) ⁻¹' exterior)ᶜ := by
    ext p
    change p.val∈interiors ↔ p.val∉exterior
    rw [complementary]
    simp [p.property]
  rw [eq]
  exact (compact_exterior.isClosed.preimage continuous_subtype_val).isOpen_compl

def arcPoint (i : Fin 3) (u : ℝ) : Space := ![beta u,rho u,rho (u+phase)] i

def endpoints : Set Space := range (fun w : Fin 3 × Bool =>
  arcPoint w.1 (if w.2 then (11/10:ℝ) else -(1/10:ℝ)))

theorem endpoint_positive {t : ℝ} (ht : t∈Icc (0:ℝ) 1) {p : Space} (hp : p∈endpoints) :
    0<ballPower t p := by
  obtain ⟨⟨i,b⟩,rfl⟩ := hp
  let u := if b then (11/10:ℝ) else -(1/10:ℝ)
  have h : (t,u)∈AnalyticLinkContactFamily.rectangle := by
    refine ⟨ht,?_⟩
    cases b <;> norm_num [u]
  have ne : u-t≠0 := by cases b <;> dsimp [u] <;> linarith [ht.1,ht.2]
  have sq : 0<(u-t)^2 := sq_pos_of_ne_zero ne
  have qt : 0<(u-t)^4 := by rw [show (u-t)^4=((u-t)^2)^2 by ring]; positivity
  have pos := AnalyticLinkContactFamily.positive h
  obtain ⟨f,r,s⟩ := AnalyticLinkContactFamily.powers_on_arcs (u:=u) ht
  change 0<ballPower t (arcPoint i u)
  fin_cases i
  · change 0<ballPower t (beta u); rw [f]; exact mul_pos (pos 0) qt
  · change 0<ballPower t (rho u); rw [r]; exact mul_pos (pos 1) sq
  · change 0<ballPower t (rho (u+phase)); rw [s]; exact mul_pos (pos 2) sq

theorem margin_with_endpoints : ∃ c : ℝ, 0<c ∧ ∀ t∈Icc (0:ℝ) 1,
    ∀ p∈(link \ interiors) ∪ endpoints, c≤ballPower t p := by
  let K := Icc (0:ℝ) 1 ×ˢ (exterior ∪ endpoints)
  have cEnds : IsCompact endpoints := (finite_range _).isCompact
  have compact : IsCompact K := isCompact_Icc.prod (compact_exterior.union cEnds)
  have cont : ContinuousOn (fun w : ℝ × Space => ballPower w.1 w.2) K :=
    fun w hw => (continuousAt_power hw.1 w.2).continuousWithinAt
  obtain ⟨c,hc,h⟩ := compact.exists_forall_le' cont
    (fun w hw => hw.2.elim (positive_on_exterior hw.1) (endpoint_positive hw.1))
  rw [←complementary]
  exact ⟨c,hc,fun t ht p hp => h (t,p) ⟨ht,hp⟩⟩

end Crossings.AnalyticLinkExterior
