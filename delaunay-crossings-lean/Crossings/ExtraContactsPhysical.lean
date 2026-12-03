-- For almost every endpoint pair, two additional sites cannot touch the same supporting sphere under transversality of the physical tangencies.
import Crossings.ExtraContacts
import Crossings.SubcriticalSecantsPhysical

noncomputable section
namespace Crossings.ExtraContactsPhysical

open Set Metric Function MeasureTheory MeasureTheory.Measure Secant RegularManifold RegularContacts ExtraContacts
open scoped ContDiff InnerProductSpace

variable {k r δ : ℕ} {I : Type*} {V : Set (Site (k+1))}

def patch (A : EmbeddedAtlas (Site δ) V I) (a : I) (u : Site δ) : Site (k+1) := A.chart a u

def incidence (A : EmbeddedAtlas (Site δ) V I) (a : Fin (r+1) → I) (b : Fin 2 → I) :
    Set (Two δ r (k+1)) := {z |
      (∀ i, z.1.1 i∈(A.chart (a i)).source) ∧ (∀ i, z.2.1 i∈(A.chart (b i)).source) ∧
      Injective (fun i => patch A (a i) (z.1.1 i)) ∧
      Injective (fun i => patch A (b i) (z.2.1 i)) ∧
      (∀ i j, patch A (b i) (z.2.1 i) ≠ patch A (a j) (z.1.1 j)) ∧
      twoTests (fun i => patch A (a i)) (fun i => patch A (b i)) z=0}

private theorem zero_at_contact (A : EmbeddedAtlas (Site δ) V I) (a : I) {x : Site δ}
    (hx : x∈(A.chart a).source) {c : Site (k+1)} {R : ℝ} (empty : Disjoint V (ball c R))
    (contact : patch A a x∈sphere c R) : sphereJet (patch A a) x c R=0 := by
  have radiusEq : ‖patch A a x-c‖=R := by simpa [mem_sphere,dist_eq_norm] using contact
  have diff : DifferentiableAt ℝ (patch A a) x :=
    ((A.smooth a).contDiffAt ((A.chart a).open_source.mem_nhds hx)).differentiableAt (by norm_num)
  have hm : IsLocalMin (fun u => ‖patch A a u-c‖^2) x := by
    apply Filter.Eventually.of_forall
    intro u
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [radiusEq]
    by_contra! h
    exact disjoint_left.mp empty (A.chart a u).property (by rw [mem_ball,dist_eq_norm]; exact h)
  have der := hm.fderiv_eq_zero
  rw [((diff.hasFDerivAt.sub_const c).norm_sq).fderiv] at der
  refine Prod.ext (by simp [sphereJet,radiusEq]) (funext fun i => ?_)
  have v := DFunLike.congr_fun der (EuclideanSpace.single i 1)
  change 2 • ⟪patch A a x-c,fderiv ℝ (patch A a) x (EuclideanSpace.single i 1)⟫_ℝ=(0:ℝ) at v
  change 2*⟪patch A a x-c,fderiv ℝ (patch A a) x (EuclideanSpace.single i 1)⟫_ℝ = 0
  simpa only [two_nsmul,two_mul] using v

def bad (r : ℕ) (V : Set (Site (k+1))) : Set (Site (k+1)) := {q |
  ∃ (c : Site (k+1)) (R : ℝ) (F : Finset (Site (k+1))), Disjoint V (ball c R) ∧
    (F : Set (Site (k+1))) ⊆ V ∩ sphere c R ∧ MinimalRep q F ∧ F.card=r+1 ∧
    ((V ∩ sphere c R) \ (F:Set (Site (k+1)))).Nontrivial}

theorem covered (A : EmbeddedAtlas (Site δ) V I) :
    bad r V ⊆ ⋃ a : Fin (r+1) → I, ⋃ b : Fin 2 → I,
      (fun z : Two δ r (k+1) => secantMap (fun i => patch A (a i)) z.1) '' incidence A a b := by
  classical
  rintro q ⟨c,R,F,empty,hF,minrep,card,p,hp,v,hv,ne⟩
  obtain ⟨a,z,hsrc,_,_,himage,_,_,hq⟩ :=
    InterfaceInitial.charts_of_minimal A minrep card (fun p hp => (hF hp).1)
  let P (i) := patch A (a i) (z.1 i)
  change range P=(F:Set (Site (k+1))) at himage
  have hpF (i) : P i∈F := by change P i∈(F:Set _); rw [←himage]; exact mem_range_self i
  let idx (i) : F := ⟨P i,hpF i⟩
  have onto : Surjective idx := by
    intro w
    obtain ⟨i,hi⟩ : w.val∈range P := himage ▸ w.property
    exact ⟨i,Subtype.ext hi⟩
  have inj : Injective P := fun i j h => ((Fintype.bijective_iff_surjective_and_card idx).mpr
    ⟨onto,by simp [card]⟩).1 (Subtype.ext h)
  let Y : Fin 2 → V := ![⟨p,hp.1.1⟩,⟨v,hv.1.1⟩]
  have outside (i) : (Y i:Site (k+1))∈(V ∩ sphere c R) \ (F:Set _) := by
    fin_cases i
    · exact hp
    · exact hv
  have yi : Injective (fun i => (Y i : Site (k+1))) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ne h) | exact False.elim (ne h.symm)
  choose b hb using fun i => A.cover (Y i)
  let y i := (A.chart (b i)).symm (Y i)
  have hy i := (A.chart (b i)).map_target (hb i)
  have restore i : patch A (b i) (y i)=(Y i:Site (k+1)) :=
    congrArg Subtype.val ((A.chart (b i)).right_inv (hb i))
  refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,(z,y,c,R),?_,hq⟩⟩
  refine ⟨hsrc,hy,inj,?_,?_,?_⟩
  · simpa only [restore] using yi
  · intro i j
    rw [restore]
    intro eq
    exact (outside i).2 (eq ▸ hpF j)
  · apply Prod.ext
    · exact funext fun i => zero_at_contact A _ (hsrc i) empty (hF (hpF i)).2
    · exact funext fun i => zero_at_contact A _ (hy i) empty ((restore i).symm ▸ (outside i).1.2)

theorem two_extra_avoided [Countable I] (hk : 0<k) (A : EmbeddedAtlas (Site δ) V I)
    (regular : ∀ (a : Fin (r+1) → I) (b : Fin 2 → I) (z : Two δ r (k+1)), z∈incidence A a b →
      let f := twoTests (fun i => patch A (a i)) (fun i => patch A (b i))
      ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z)) :
    (volume.prod volume) (badEndpoints (bad r V))=0 := by
  let S (a : Fin (r+1) → I) (b : Fin 2 → I) :=
    (fun z : Two δ r (k+1) => secantMap (fun i => patch A (a i)) z.1) '' incidence A a b
  have null (a b) : (volume.prod volume) (badEndpoints (S a b))=0 :=
    two_extra hk _ _ _ (fun z h => h.2.2.2.2.2) (regular a b) (fun z h i =>
      ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
        ((A.chart (a i)).open_source.mem_nhds (h.1 i)))
  apply measure_mono_null (t:=⋃ a, ⋃ b, badEndpoints (S a b))
  · rintro p ⟨t,ht⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp (covered A ht)
    obtain ⟨b,hb⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,t,hb⟩⟩
  · exact measure_iUnion_null_iff.mpr fun a => measure_iUnion_null_iff.mpr (null a)

end Crossings.ExtraContactsPhysical
