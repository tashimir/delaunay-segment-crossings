-- Physical extra contacts in the affine hyperplane of a resonant base.
import Crossings.IncidenceCarriers

noncomputable section
namespace Crossings.CoplanarContactPhysical

open Set Metric Function Module MeasureTheory MeasureTheory.Measure
open Secant RegularManifold RegularContacts ExtraContacts
open scoped InnerProductSpace ContDiff ENNReal

variable {k r δ : ℕ} {I : Type*} {V : Set (Site (k+1))}

def bad (r : ℕ) (V : Set (Site (k+1))) : Set (Site (k+1)) := {q |
  ∃ (c : Site (k+1)) (R : ℝ) (F : Finset (Site (k+1))), Disjoint V (ball c R) ∧
    (F : Set (Site (k+1))) ⊆ V ∩ sphere c R ∧ MinimalRep q F ∧ F.card=r+1 ∧
    contactSpan (tangent V) (F : Set (Site (k+1))) ≠ ⊤ ∧
    ∃ p∈F, ∃ y∈(V ∩ sphere c R) \ (F:Set (Site (k+1))),
      y-p∈contactSpan (tangent V) (F:Set (Site (k+1)))}

def normal (j : Fin (k+1)) (t : Site (k+1)) : Site (k+1) :=
  WithLp.toLp 2 fun i => if i=j then 1 else t i

def offset (j : Fin (k+1)) (t : Site (k+1)) : ℝ := t j

theorem normal_charts {ν : Site (k+1)} (hne : ν≠0) (h : ℝ) :
    ∃ j : Fin (k+1), ∃ t : Site (k+1), ∃ l : ℝ, l≠0 ∧ normal j t=l • ν ∧ offset j t=l*h := by
  classical
  obtain ⟨j,hj⟩ : ∃ i, ν i≠0 := by
    by_contra! hz
    exact hne (by ext i; simpa using hz i)
  let l := (ν j)⁻¹
  let t : Site (k+1) := WithLp.toLp 2 fun i => if i=j then l*h else l*ν i
  refine ⟨j,t,l,inv_ne_zero hj,?_,by simp [offset,t]⟩
  ext i
  by_cases hij : i=j <;> simp [normal,t,l,hij,hj,PiLp.smul_apply]

theorem smooth_normal (j : Fin (k+1)) : ContDiff ℝ ∞ (normal j) := by
  apply (contDiff_piLp 2).mpr
  intro i
  by_cases hi : i=j
  · simpa [normal,hi] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Site (k+1) => (1:ℝ)))
  · simpa [normal,hi] using (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff (n:=∞)

theorem smooth_offset (j : Fin (k+1)) : ContDiff ℝ ∞ (offset j) :=
  (EuclideanSpace.proj j : Site (k+1) →L[ℝ] ℝ).contDiff

abbrev patch (A : EmbeddedAtlas (Site δ) V I) (a : I) : Site δ → Site (k+1) :=
  ExtraContactsPhysical.patch A a

def tests (A : EmbeddedAtlas (Site δ) V I) (a : Fin (r+1) → I) (b : I) (j : Fin (k+1)) :=
  planeTests (fun i => patch A (a i)) (patch A b) (normal j) (offset j)

def incidence (A : EmbeddedAtlas (Site δ) V I) (a : Fin (r+1) → I) (b : I) (j : Fin (k+1)) :
    Set (Coplanar δ r (k+1)) := {z |
      (∀ i, z.1.1 i∈(A.chart (a i)).source) ∧ z.2.1∈(A.chart b).source ∧
      Injective (fun i => patch A (a i) (z.1.1 i)) ∧
      (∀ i, patch A b z.2.1 ≠ patch A (a i) (z.1.1 i)) ∧
      tests A a b j z=0}

private theorem sphere_zero (A : EmbeddedAtlas (Site δ) V I) (a : I) {u : Site δ}
    (hu : u∈(A.chart a).source) {c : Site (k+1)} {R : ℝ} (empty : Disjoint V (ball c R))
    (boundary : patch A a u∈sphere c R) : sphereJet (patch A a) u c R=0 := by
  have eq : ‖patch A a u-c‖=R := by simpa [mem_sphere,dist_eq_norm] using boundary
  have smooth : DifferentiableAt ℝ (patch A a) u :=
    ((A.smooth a).contDiffAt ((A.chart a).open_source.mem_nhds hu)).differentiableAt (by norm_num)
  have min : IsLocalMin (fun v => ‖patch A a v-c‖^2) u := by
    apply Filter.Eventually.of_forall
    intro v
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [eq]
    by_contra! h
    exact disjoint_left.mp empty (A.chart a v).property (by rw [mem_ball,dist_eq_norm]; exact h)
  have der := min.fderiv_eq_zero
  rw [((smooth.hasFDerivAt.sub_const c).norm_sq).fderiv] at der
  refine Prod.ext (by simp [sphereJet,eq]) (funext fun i => ?_)
  have hv := DFunLike.congr_fun der (EuclideanSpace.single i 1)
  change 2 • ⟪patch A a u-c,fderiv ℝ (patch A a) u (EuclideanSpace.single i 1)⟫_ℝ=(0:ℝ) at hv
  change 2*⟪patch A a u-c,fderiv ℝ (patch A a) u (EuclideanSpace.single i 1)⟫_ℝ=0
  simpa only [two_nsmul,two_mul] using hv

theorem covered (A : EmbeddedAtlas (Site δ) V I) :
    bad r V ⊆ ⋃ a : Fin (r+1) → I, ⋃ b : I, ⋃ j : Fin (k+1),
      (fun z : Coplanar δ r (k+1) => secantMap (fun i => patch A (a i)) z.1) '' incidence A a b j := by
  classical
  rintro q ⟨c,R,F,empty,hF,minimal,card,proper,p,hp,y,hy,hyW⟩
  let W := contactSpan (tangent V) (F:Set (Site (k+1)))
  have hn : Wᗮ ≠ ⊥ := fun h => proper (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨ν,hν,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have ortho := (Submodule.mem_orthogonal' _ _).mp hν
  let h := ⟪ν,p⟫_ℝ
  have same (e : Site (k+1)) (he : e-p∈W) : ⟪ν,e⟫_ℝ=h :=
    sub_eq_zero.mp (by rw [← inner_sub_right]; exact ortho _ he)
  obtain ⟨j,t,l,_,hnorm,hoff⟩ := normal_charts hne h
  have plane (e : Site (k+1)) (he : e-p∈W) : ⟪normal j t,e⟫_ℝ=offset j t := by
    rw [hnorm,hoff,real_inner_smul_left,same e he]
  obtain ⟨a,z,hsrc,_,_,himage,_,_,hq⟩ :=
    InterfaceInitial.charts_of_minimal A minimal card (fun u hu => (hF hu).1)
  let P (i) := patch A (a i) (z.1 i)
  change range P=(F:Set (Site (k+1))) at himage
  have hmem (i) : P i∈F := by change P i∈(F:Set _); rw [← himage]; exact mem_range_self i
  let idx (i) : F := ⟨P i,hmem i⟩
  have onto : Surjective idx := by
    intro e
    obtain ⟨i,hi⟩ : e.val∈range P := himage ▸ e.property
    exact ⟨i,Subtype.ext hi⟩
  have inj : Injective P := fun _ _ eq => ((Fintype.bijective_iff_surjective_and_card idx).mpr
    ⟨onto,by simp [card]⟩).1 (Subtype.ext eq)
  let Y : V := ⟨y,hy.1.1⟩
  obtain ⟨b,hb⟩ := A.cover Y
  let v := (A.chart b).symm Y
  have hv := (A.chart b).map_target hb
  have restore : patch A b v=y := congrArg Subtype.val ((A.chart b).right_inv hb)
  have baseJet (i) : planeJet (patch A (a i)) (z.1 i) (normal j t) (offset j t) = 0 := by
    have hplane := plane (P i) (Submodule.subset_span (Or.inl ⟨_,hmem i,_,hp,rfl⟩))
    refine Prod.ext (by simpa [planeJet,P] using sub_eq_zero.mpr hplane) (funext fun m => ?_)
    let v' := fderiv ℝ (patch A (a i)) (z.1 i) (EuclideanSpace.single m 1)
    have htan : v'∈tangent V (P i) := by
      change _ ∈ tangent V (A.chart (a i) (z.1 i):Site (k+1))
      rw [InterfaceChartTransport.tangent_at_coordinate A _ (hsrc i)]
      exact LinearMap.mem_range_self _ _
    have hv' : v'∈W := Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hmem i,htan⟩⟩))
    change ⟪normal j t,v'⟫_ℝ=0
    rw [hnorm,real_inner_smul_left,ortho _ hv',mul_zero]
  refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨j,(z,v,(c,R),t),?_,hq⟩⟩⟩
  refine ⟨hsrc,hv,inj,?_,?_⟩
  · intro i eq
    exact hy.2 ((restore ▸ eq) ▸ hmem i)
  · change ((fun i => (sphereJet _ _ c R,planeJet _ _ (normal j t) (offset j t))),
      sphereJet (patch A b) v c R, ⟪normal j t,patch A b v⟫_ℝ-offset j t) = 0
    apply Prod.ext
    · exact funext fun i => Prod.ext (sphere_zero A _ (hsrc i) empty (hF (hmem i)).2) (baseJet i)
    · exact Prod.ext (sphere_zero A b hv empty (restore.symm ▸ hy.1.2))
        (sub_eq_zero.mpr (restore.symm ▸ plane y hyW))

theorem carrier [Countable I] (hk : 0<k) (critical : k+1=(r+1)*(δ+1))
    (A : EmbeddedAtlas (Site δ) V I)
    (regular : ∀ (a : Fin (r+1) → I) b j z, z∈incidence A a b j →
      ContDiffAt ℝ 1 (tests A a b j) z ∧ Surjective (fderiv ℝ (tests A a b j) z)) :
    IncidenceCarriers.HasCarrier (bad r V) := by
  apply IncidenceCarriers.HasCarrier.mono _ (covered A)
  apply IncidenceCarriers.countable
  intro a
  apply IncidenceCarriers.countable
  intro b
  apply IncidenceCarriers.countable
  intro j
  exact IncidenceCarriers.coplanar hk critical _ _ _ _ _ (fun _ hz => hz.2.2.2.2)
    (regular a b j) (fun z hz i => ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
      ((A.chart (a i)).open_source.mem_nhds (hz.1 i)))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

theorem ae_carrier [Countable I] (hk : 0<k) (critical : k+1=(r+1)*(δ+1))
    (Vₚ : P → Set (Site (k+1))) (A : ∀ p, EmbeddedAtlas (Site δ) (Vₚ p) I)
    (total : ∀ (a : Fin (r+1) → I) b j (u : P × Coplanar δ r (k+1)),
      u.2 ∈ incidence (A u.1) a b j →
      let f := fun v : P × Coplanar δ r (k+1) => tests (A v.1) a b j v.2
      ContDiffAt ℝ ∞ f u ∧ Surjective (fderiv ℝ f u))
    (μ : Measure P) [μ.IsAddHaarMeasure] :
    ∀ᵐ p : P ∂μ, IncidenceCarriers.HasCarrier (bad r (Vₚ p)) := by
  have each (a : Fin (r+1) → I) (b : I) (j : Fin (k+1)) :
      ∀ᵐ p : P ∂μ, ∀ z ∈ incidence (A p) a b j,
        ContDiffAt ℝ 1 (tests (A p) a b j) z ∧ Surjective (fderiv ℝ (tests (A p) a b j) z) := by
    let f (u : P × Coplanar δ r (k+1)) := tests (A u.1) a b j u.2
    let S := {u : P × Coplanar δ r (k+1) | u.2∈incidence (A u.1) a b j}
    have hz : ∀ u ∈ S, f u=0 := fun u hu => hu.2.2.2.2
    have hs := SubcriticalSecantsIncidence.ae_regular_slices (f:=f) (S:=S) hz (total a b j) μ
    filter_upwards [hs] with p hp
    intro z h
    refine ⟨?_,hp z h⟩
    exact ((total a b j (p,z) h).1.of_le (m:=1) (by simp)).comp z
      (show ContDiffAt ℝ 1 (fun x : Coplanar δ r (k+1) => (p,x)) z by fun_prop)
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr (each a b)] with p hp
  exact carrier hk critical (A p) hp

end Crossings.CoplanarContactPhysical
