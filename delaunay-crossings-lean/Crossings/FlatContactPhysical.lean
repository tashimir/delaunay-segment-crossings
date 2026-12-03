-- Physical nonordinary sphere contacts and their codimension-two query carrier.
import Crossings.IncidenceCarriers
import Crossings.SliceSphereGeometry

noncomputable section
namespace Crossings.FlatContactPhysical

open Set Metric Function Secant RegularManifold RegularContacts
open OrdinaryLocus OrdinaryPower FiniteContacts SphereSupport ExtraContacts ExtraContactsPhysical
open FlatContactIncidence IncidenceCarriers
open scoped ContDiff InnerProductSpace Topology

variable {k δ r : ℕ} {I : Type*} {V : Set (Site (k+1))}

theorem zero_at_contact (A : EmbeddedAtlas (Site δ) V I) (a : I) {x : Site δ}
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

theorem ordinary_zero (A : EmbeddedAtlas (Site δ) V I) (p : V) :
    Ordinary A.chart ((p:Site (k+1)),0) p := by
  obtain ⟨a,ha⟩ := A.cover p
  let e := A.chart a
  let x := e.symm p
  let φ : Site δ → Site (k+1) := fun y => e y
  let g := fun y : Site (k+1) => ‖y‖^2
  let τ := fun y => φ y-(p:Site (k+1))
  have hx : x∈e.source := e.map_target ha
  have hp : φ x=(p:Site (k+1)) := congrArg Subtype.val (e.right_inv ha)
  have ht : τ x=0 := sub_eq_zero.mpr hp
  have hφ : ContDiffAt ℝ 2 φ x := (A.smooth a).contDiffAt (e.open_source.mem_nhds hx)
  have hτ : ContDiffAt ℝ 2 τ x := hφ.sub contDiffAt_const
  have hg : ContDiffAt ℝ 2 g (τ x) := contDiffAt_id.norm_sq ℝ
  have hcrit : fderiv ℝ g (τ x)=0 := by simp [g,ht]
  have eq : (fun y => chartPower φ (((p:Site (k+1)),0),y)) = g ∘ τ := by
    funext y; simp [g,τ,chartPower]
  have dh : fderiv ℝ τ x=fderiv ℝ φ x :=
    ((hφ.differentiableAt (by norm_num)).hasFDerivAt.sub_const _).fderiv
  refine ⟨a,ha,fun u hu => ?_⟩
  change 0<curvature (chartPower φ) (((p:Site (k+1)),0),x) (0,u)
  rw [← ChartInvariance.fibre_curvature (chartPower_contDiffAt _ _ hφ), eq]
  unfold curvature
  rw [ChartInvariance.hessian_comp_at_critical hg hτ hcrit,dh]
  have hu0 : u≠0 := by intro h; simp [h] at hu
  have hn : fderiv ℝ φ x u ≠ 0 := fun hz => hu0
    ((A.immersion a x hx) (hz.trans (map_zero _).symm))
  change 0 < fderiv ℝ (fderiv ℝ (fun y : Site (k+1) => ‖y‖^2)) (τ x) _ _
  rw [fderiv_norm_sq]
  change 0 < fderiv ℝ (fun y : Site (k+1) => (2:ℕ) • innerSL ℝ y) (τ x) _ _
  simp only [two_nsmul]
  have hd : fderiv ℝ (fun y : Site (k+1) => innerSL ℝ y + innerSL ℝ y) (τ x) =
      (innerSL ℝ (E:=Site (k+1))) + innerSL ℝ :=
    ((innerSL ℝ).hasFDerivAt.add (innerSL ℝ).hasFDerivAt).fderiv
  rw [hd]
  change 0 < ⟪fderiv ℝ φ x u,fderiv ℝ φ x u⟫_ℝ + ⟪fderiv ℝ φ x u,fderiv ℝ φ x u⟫_ℝ
  exact add_pos (real_inner_self_pos.mpr hn) (real_inner_self_pos.mpr hn)

abbrev DirIndex (δ : ℕ) := Fin (δ+1) × Bool

def direction (j : DirIndex δ) (t : Site δ) : Site (δ+1) :=
  (SliceSphereGeometry.atlas δ).chart j t

def incidence (A : EmbeddedAtlas (Site (δ+1)) V I) (a : Fin (r+1) → I)
    (m : Fin (r+1)) (j : DirIndex δ) : Set (Config δ r (k+1)) := {z |
  (∀ i, z.1.1 i ∈ (A.chart (a i)).source) ∧
  Injective (fun i => patch A (a i) (z.1.1 i)) ∧
  z.2.2 ∈ ((SliceSphereGeometry.atlas δ).chart j).source ∧ 0<z.2.1.2 ∧
  equations (fun i => patch A (a i)) m (direction j) z=0}

def Transverse (A : EmbeddedAtlas (Site (δ+1)) V I) : Prop :=
  ∀ (r : ℕ), r≤k+2 → ∀ (a : Fin (r+1) → I) (m : Fin (r+1)) (j : DirIndex δ),
    ∀ z∈incidence A a m j, let f := equations (fun i => patch A (a i)) m (direction j)
      ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z)

theorem insert_marked {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Finset E} {q : E} (rep : MinimalRep q F) (p : E) :
    ∃ w : E → ℝ, (∀ x∈insert p F, 0≤w x) ∧
      (p∉F → w p=0) ∧ ∑ x ∈ insert p F,w x=1 ∧ ∑ x ∈ insert p F,w x • x=q := by
  classical
  obtain ⟨u,hn,hs,hq⟩ := Finset.mem_convexHull'.mp rep.1
  let w := fun x => if x∈F then u x else 0
  have hsF : ∑ x ∈ F,w x=1 := (Finset.sum_congr rfl fun x hx => by simp [w,hx]).trans hs
  have hqF : ∑ x ∈ F,w x • x=q := (Finset.sum_congr rfl fun x hx => by simp [w,hx]).trans hq
  refine ⟨w,(fun x _ => by by_cases hx:x∈F <;> simp [w,hx,hn x]),(fun hp => by simp [w,hp]),?_,?_⟩
  · by_cases hp:p∈F
    · simpa [Finset.insert_eq_of_mem hp] using hsF
    · rw [Finset.sum_insert hp,show w p=0 by simp [w,hp],zero_add,hsF]
  · by_cases hp:p∈F
    · simpa [Finset.insert_eq_of_mem hp] using hqF
    · rw [Finset.sum_insert hp,show w p=0 by simp [w,hp],zero_smul,zero_add,hqF]

def chartImage (A : EmbeddedAtlas (Site (δ+1)) V I) (a : Fin (r+1) → I)
    (m : Fin (r+1)) (j : DirIndex δ) : Set (Site (k+1)) :=
  (fun z : Config δ r (k+1) => secantMap (fun i => patch A (a i)) z.1) '' incidence A a m j

theorem covered (A : EmbeddedAtlas (Site (δ+1)) V I)
    (smooth : ∀ a, ContDiffOn ℝ 3 (patch A a) (A.chart a).source)
    (Q : Set (Site (k+1))) :
    exceptional A.chart Q ⊆ ⋃ rr : Fin (k+3), ⋃ a : Fin (rr.val+1) → I,
      ⋃ m : Fin (rr.val+1), ⋃ j : DirIndex δ, chartImage A a m j := by
  classical
  rintro q ⟨c,R,fam,p,touch,flat⟩
  obtain ⟨_,hR,empty,hq⟩ := fam
  change 0≤R at hR
  have pos : 0<R := by
    rcases hR.eq_or_lt with hz|hlt
    · have he : (p:Site (k+1))=c := dist_eq_zero.mp ((show dist (p:Site (k+1)) c=R from touch).trans hz.symm)
      exact False.elim (flat (by rw [← he,← hz]; exact ordinary_zero A p))
    · exact hlt
  obtain ⟨F,hF,rep,ind⟩ := minimal_subset hq
  obtain ⟨w,_,_,hs,hb⟩ := insert_marked rep (p:Site (k+1))
  let L := insert (p:Site (k+1)) F
  have hpL : (p:Site (k+1))∈L := Finset.mem_insert_self ..
  have hLV : (L:Set (Site (k+1))) ⊆ V∩sphere c R := by
    intro y hy; rcases Finset.mem_insert.mp hy with hh|hh
    · exact hh ▸ ⟨p.property,touch⟩
    · exact hF hh
  have nL : 0<L.card := Finset.card_pos.mpr ⟨_,hpL⟩
  let r := L.card-1
  have card : L.card=r+1 := by dsimp [r]; omega
  have hcard : F.card≤k+2 := by
    simpa [finrank_euclideanSpace] using ind.card_le_finrank_succ.trans
      (Nat.succ_le_succ (vectorSpan ℝ (range ((↑) : F → Site (k+1)))).finrank_le)
  have hr : r<k+3 := by
    have : L.card≤F.card+1 := Finset.card_insert_le ..
    omega
  let rr : Fin (k+3) := ⟨r,hr⟩
  let lab : Fin (r+1) ≃ L := Fintype.equivOfCardEq (by simpa using card.symm)
  let P (i) : V := ⟨lab i,(hLV (lab i).property).1⟩
  let m := lab.symm ⟨p.val,hpL⟩
  have hp : P m=p := Subtype.ext (congrArg (fun x : L => (x:Site (k+1))) (lab.apply_symm_apply ⟨p.val,hpL⟩))
  choose a ha using fun i => A.cover (P i)
  let x i := (A.chart (a i)).symm (P i)
  have hx i : x i∈(A.chart (a i)).source := (A.chart (a i)).map_target (ha i)
  have he i : patch A (a i) (x i)=(lab i:Site (k+1)) :=
    congrArg Subtype.val ((A.chart (a i)).right_inv (ha i))
  have hsrc (i) : patch A (a i) (x i)∈sphere c R := (he i) ▸ (hLV (lab i).property).2
  have hinj : Injective (fun i => patch A (a i) (x i)) := by
    intro i t H; exact lab.injective (Subtype.ext ((he i).symm.trans (H.trans (he t))))
  have him : (P m:Site (k+1)) ∈ ballContacts V (c,R) := by
    change (P m:Site (k+1))∈SupportSlopes.contacts V height (powerPlane c (R^2))
    rw [contacts_eq_sphere _ _ pos.le]
    exact hLV (lab m).property
  have h3 := (smooth (a m)).contDiffAt ((A.chart (a m)).open_source.mem_nhds (hx m))
  obtain ⟨_,v,hv,ker,cubic⟩ := MinimumJetWitness.nonordinary_witness (A.chart (a m)) (c,R)
    (P m) (ha m) him ((support_iff_empty_ball V c pos.le).mpr empty) h3
    (fun h => flat (hp ▸ (show Ordinary A.chart (c,R) (P m) from ⟨a m,h⟩)))
  let U := SliceSphereGeometry.atlas δ
  let vv : sphere (0:Site (δ+1)) 1 := ⟨v,by simpa [mem_sphere] using hv⟩
  obtain ⟨j,hj⟩ := U.cover vv
  let t := (U.chart j).symm vv
  have ht : t∈(U.chart j).source := (U.chart j).map_target hj
  have hdir : direction j t=v := congrArg Subtype.val ((U.chart j).right_inv hj)
  let wt i := w (lab i)
  have hws : ∑ i,wt i=1 := by
    change ∑ i,w (lab i)=1
    rw [lab.sum_comp (fun y : L => w y)]
    exact (Finset.sum_attach L w).trans hs
  let z : Config δ r (k+1) := ((x,fun i => wt i.castSucc),((c,R),t))
  refine mem_iUnion.mpr ⟨rr,mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨j,z,?_,?_⟩⟩⟩⟩
  · refine ⟨hx,hinj,ht,pos,?_⟩
    apply Prod.ext
    · exact funext fun i => zero_at_contact A (a i) (hx i) empty (hsrc i)
    · apply Prod.ext
      · funext i
        change fderiv ℝ (fderiv ℝ (fun y => ‖patch A (a m) y-c‖^2-R^2)) (x m) (direction j t)
          (EuclideanSpace.single i 1)=0
        rw [hdir]
        exact DFunLike.congr_fun ker (EuclideanSpace.single i 1)
      · change iteratedFDeriv ℝ 3 (fun y => ‖patch A (a m) y-c‖^2-R^2) (x m)
          (fun _ => direction j t)=0
        rw [hdir]; exact cubic
  · change secantMap (fun i => patch A (a i)) (x,fun i => wt i.castSucc)=q
    rw [secantMap_of_sum_one _ _ wt hws]
    simp_rw [he]
    change ∑ i, w (lab i) • ((lab i):Site (k+1)) = q
    rw [lab.sum_comp (fun y : L => w y • (y:Site (k+1)))]
    exact (Finset.sum_attach L _).trans hb

theorem carrier [Countable I] (hk : 0<k) (A : EmbeddedAtlas (Site (δ+1)) V I)
    (smooth : ∀ a, ContDiffOn ℝ 3 (patch A a) (A.chart a).source) (generic : Transverse A)
    (Q : Set (Site (k+1))) : HasCarrier (exceptional A.chart Q) := by
  classical
  let S := ⋃ rr : Fin (k+3), ⋃ a : Fin (rr.val+1) → I, ⋃ m : Fin (rr.val+1),
    ⋃ j : DirIndex δ, chartImage A a m j
  have hcarrier : HasCarrier S := by
    refine countable fun rr => countable fun a => countable fun m => countable fun j => ?_
    exact IncidenceCarriers.flat hk _ _ _ (incidence A a m j) (fun z hz => hz.2.2.2.2)
      (generic rr.val (by have := rr.isLt; omega) a m j)
      (fun z hz i => ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
        ((A.chart (a i)).open_source.mem_nhds (hz.1 i)))
  exact hcarrier.mono (covered A smooth Q)

end Crossings.FlatContactPhysical
