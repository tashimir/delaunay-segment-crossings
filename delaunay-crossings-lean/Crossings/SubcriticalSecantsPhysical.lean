-- From a minimal representation by physical contacts on an empty sphere to the supercritical incidence and segment avoidance.
import Crossings.SubcriticalSecantsCharts

noncomputable section

namespace Crossings.SubcriticalSecantsPhysical

open Set Metric Filter Function MeasureTheory MeasureTheory.Measure
open Crossings.Secant Crossings.BaseEndpoints Crossings.RegularManifold Crossings.RegularContacts
open Crossings.SubcriticalSecantsConstraints Crossings.SubcriticalSecantsJets
open scoped InnerProductSpace ContDiff ENNReal

variable {δ r d : ℕ} {V : Set (Site d)} {I : Type*}

def maps (A : EmbeddedAtlas (Site δ) V I) (a : Fin (r+1) → I) (i : Fin (r+1)) (u : Site δ) : Site d :=
  A.chart (a i) u

def incidence (A : EmbeddedAtlas (Site δ) V I) (a : Fin (r+1) → I) (b : Fin d) :
    Set (Config δ r d) := {z | (∀ i, z.1.1 i ∈ (A.chart (a i)).source) ∧
      Injective (fun i => maps A a i (z.1.1 i)) ∧
      equations (maps A a) (SubcriticalSecantsCharts.chart b) z=0}

def bad (r : ℕ) (V : Set (Site d)) : Set (Site d) := {q |
  ∃ (c : Site d) (R : ℝ) (F : Finset (Site d)), Disjoint V (ball c R) ∧
    (F : Set (Site d)) ⊆ V ∩ sphere c R ∧ MinimalRep q F ∧ F.card = r+1 ∧
    contactSpan (tangent V) (F : Set (Site d)) ≠ ⊤}

private theorem plane_of_nonspanning {F : Finset (Site d)} (p : Site d) (hp : p∈F)
    (hr : contactSpan (tangent V) (F:Set (Site d)) ≠ ⊤) :
    ∃ ν : Site d, ‖ν‖=1 ∧ (∀ q ∈ F, ⟪ν,q⟫_ℝ=⟪ν,p⟫_ℝ) ∧
      ∀ q ∈ F, ∀ v ∈ tangent V q, ⟪ν,v⟫_ℝ=0 := by
  let W := contactSpan (tangent V) (F:Set (Site d))
  have hn : Wᗮ ≠ ⊥ := fun h => hr (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let ν := ‖v‖⁻¹ • v
  have hu : ‖ν‖=1 := norm_smul_inv_norm (𝕜:=ℝ) hne
  have hν : ν ∈ Wᗮ := Wᗮ.smul_mem _ hv
  refine ⟨ν,hu,?_,?_⟩
  · intro q hq
    apply sub_eq_zero.mp
    rw [← inner_sub_right]
    exact (Submodule.mem_orthogonal' _ _).mp hν _ (Submodule.subset_span (Or.inl ⟨q,hq,p,hp,rfl⟩))
  · intro q hq y hy
    exact (Submodule.mem_orthogonal' _ _).mp hν _
      (Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,hy⟩⟩)))

private theorem tangent_of_empty {A : EmbeddedAtlas (Site δ) V I} {a : Fin (r+1)→I}
    {z : Parameters δ r} (hφ : ∀ i, DifferentiableAt ℝ (maps A a i) (z.1 i))
    {c : Site d} {R : ℝ} (empty : Disjoint V (ball c R))
    (sphere : ∀ i, ‖maps A a i (z.1 i)-c‖=R) :
    ∀ i v, ⟪maps A a i (z.1 i)-c, fderiv ℝ (maps A a i) (z.1 i) v⟫_ℝ=0 := by
  intro i v
  let φ := maps A a i
  have glob (u : Site δ) : R≤‖φ u-c‖ := by
    apply le_of_not_gt
    intro h
    apply disjoint_left.mp empty (A.chart (a i) u).property
    rw [mem_ball,dist_eq_norm]
    exact h
  have hm : IsLocalMin (fun u => ‖φ u-c‖^2) (z.1 i) := by
    apply Filter.Eventually.of_forall
    intro u
    exact pow_le_pow_left₀ (norm_nonneg _) ((sphere i).le.trans (glob u)) _
  have hh := hm.fderiv_eq_zero
  rw [(((hφ i).hasFDerivAt.sub_const c).norm_sq).fderiv] at hh
  have hv := DFunLike.congr_fun hh v
  change (2:ℕ) • ⟪φ (z.1 i)-c,fderiv ℝ φ (z.1 i) v⟫_ℝ=0 at hv
  rw [two_nsmul] at hv
  change ⟪φ (z.1 i)-c,fderiv ℝ φ (z.1 i) v⟫_ℝ=0
  linarith

theorem covered (A : EmbeddedAtlas (Site δ) V I) :
    bad r V ⊆ ⋃ a : Fin (r+1)→I, ⋃ b : Fin d, query (maps A a) '' incidence A a b := by
  classical
  rintro q ⟨c,R,F,empty,hF,hmin,card,hr⟩
  obtain ⟨a,z,hsrc,hs,_,himage,_,_,hq⟩ :=
    InterfaceInitial.charts_of_minimal A hmin card (fun p hp => (hF hp).1)
  let φ := maps A a
  let P (i : Fin (r+1)) := φ i (z.1 i)
  change range P=(F:Set (Site d)) at himage
  have hmem (i) : P i∈F := by
    change P i ∈ (F : Set (Site d))
    rw [← himage]
    exact mem_range_self i
  let g (i) : F := ⟨P i,hmem i⟩
  have hg : Surjective g := by
    intro x
    have hx : x.val ∈ range P := by rw [himage]; exact x.property
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,Subtype.ext hi⟩
  have hinj : Injective P := fun i j he =>
    ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg,by simp [card]⟩).1 (Subtype.ext he)
  let b₀ := Fin.last r
  obtain ⟨ν,hun,pl,tang⟩ := plane_of_nonspanning (P b₀) (hmem b₀) hr
  let h := ⟪ν,P b₀⟫_ℝ
  have fe (i) : ‖P i-c‖=R := by simpa only [mem_sphere,dist_eq_norm] using (hF (hmem i)).2
  have hsph := tangent_of_empty (A:=A) (a:=a) (z:=z) (fun i => (hs i).differentiableAt (by norm_num))
    empty fe
  have htv (i : Fin (r+1)) (v : Site δ) : ⟪ν,fderiv ℝ (φ i) (z.1 i) v⟫_ℝ=0 := by
    apply tang (P i) (hmem i)
    change _ ∈ tangent V (A.chart (a i) (z.1 i):Site d)
    rw [InterfaceChartTransport.tangent_at_coordinate A _ (hsrc i)]
    exact LinearMap.mem_range_self _ v
  let c' := projected ν c
  have hh (i) : ‖P i-c'‖=‖P b₀-c'‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hi := distance_shift hun c (pl _ (hmem i))
    have hb := distance_shift hun c (pl _ (hmem b₀))
    rw [fe i] at hi
    rw [fe b₀] at hb
    linarith
  have hn : ν≠0 := fun he => by simp [he] at hun
  obtain ⟨b,t,l,_,hnorm,hcen,hoff,hrad⟩ := SubcriticalSecantsCharts.covers hn
    (projected_orthogonal hun c) h ‖P b₀-c'‖
  refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,(z,t),⟨hsrc,hinj,?_⟩,hq⟩⟩
  apply equations_zero_of_contacts
  · intro i
    change ‖P i-(SubcriticalSecantsCharts.chart b).center t‖=(SubcriticalSecantsCharts.chart b).radius t
    rw [hcen,hrad]
    exact hh i
  · intro i
    change ⟪(SubcriticalSecantsCharts.chart b).normal t,P i⟫_ℝ=(SubcriticalSecantsCharts.chart b).offset t
    rw [hnorm,hoff,real_inner_smul_left,pl _ (hmem i)]
  · intro i v
    rw [show (z,t).2=t from rfl,hcen,hnorm,real_inner_smul_left,htv i v,mul_zero]
    exact ⟨(tangent_preserved (htv i v) c (P i)).trans (hsph i v),rfl⟩

theorem badEndpoints_null {k : ℕ} {V : Set (Site (k+1))} [Countable I]
    (A : EmbeddedAtlas (Site δ) V I) (hk : 0<k) (crit : k+1<(r+1)*(δ+1))
    (reg : ∀ (a : Fin (r+1)→I) (b : Fin (k+1)) z, z∈incidence A a b →
      ContDiffAt ℝ 1 (equations (maps A a) (SubcriticalSecantsCharts.chart b)) z ∧
      Surjective (fderiv ℝ (equations (maps A a) (SubcriticalSecantsCharts.chart b)) z)) :
    (volume.prod volume) (badEndpoints (bad r V))=0 := by
  have one (a : Fin (r+1)→I) (b : Fin (k+1)) :
      (volume.prod volume) (badEndpoints (query (maps A a) '' incidence A a b))=0 :=
    SubcriticalSecantsAvoidance.query_badEndpoints_null
      (fun z hz => hz.2.2) (reg a b)
      (fun z hz i => ((A.smooth (a i)).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
        ((A.chart (a i)).open_source.mem_nhds (hz.1 i))) hk crit
  apply measure_mono_null (t:=⋃ a : Fin (r+1)→I, ⋃ b : Fin (k+1),
    badEndpoints (query (maps A a) '' incidence A a b))
  · rintro p ⟨t,ht⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp (covered A ht)
    obtain ⟨b,hb⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,t,hb⟩⟩
  · exact measure_iUnion_null_iff.mpr fun a => measure_iUnion_null_iff.mpr (one a)

theorem ae_classification {k : ℕ} {V : Set (Site (k+1))} [Countable I]
    (A : EmbeddedAtlas (Site δ) V I) (hV : IsCompact V) (hδ : 0<δ) (hk : 0<k)
    (reg : ∀ (r : ℕ), k+1<(r+1)*(δ+1) →
      ∀ (a : Fin (r+1)→I) (b : Fin (k+1)) z, z∈incidence A a b →
      ContDiffAt ℝ 1 (equations (maps A a) (SubcriticalSecantsCharts.chart b)) z ∧
      Surjective (fderiv ℝ (equations (maps A a) (SubcriticalSecantsCharts.chart b)) z)) :
    ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume), ∀ q ∈ segment ℝ p.1 p.2,
      ∀ (c : Site (k+1)) (R : ℝ) (F : Finset (Site (k+1))), Disjoint V (ball c R) →
      (F : Set (Site (k+1))) ⊆ V ∩ sphere c R → MinimalRep q F →
      contactSpan (tangent V) (F : Set (Site (k+1))) = ⊤ ∨
        (F.card*(δ+1)=k+1 ∧ Module.finrank ℝ (contactSpan (tangent V) (F : Set (Site (k+1))))=k) := by
  have avoid (r : ℕ) : ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume),
      k+1<(r+1)*(δ+1) → p∉badEndpoints (bad r V) := by
    by_cases hc : k+1<(r+1)*(δ+1)
    · have ha : ∀ᵐ p : Site (k+1) × Site (k+1) ∂(volume.prod volume), p∉ badEndpoints (bad r V) := by
        apply ae_iff.mpr
        simp only [not_not,ofPred_mem_eq]
        exact badEndpoints_null A hk hc (reg r hc)
      filter_upwards [ha] with p hp _
      exact hp
    · exact Filter.Eventually.of_forall fun _ h => (hc h).elim
  filter_upwards [SubcriticalSecants.ae_avoid_low_and_deficient A hV hδ,ae_all_iff.mpr avoid] with p low high
  intro q hq c R F empty hF minrep
  by_cases htop : contactSpan (tangent V) (F : Set (Site (k+1)))=⊤
  · exact Or.inl htop
  right
  have hcf : F.card ≠ 0 := by
    intro hf
    have hm := minrep.1
    simp [Finset.card_eq_zero.mp hf] at hm
  obtain ⟨r,hr⟩ : ∃ r : ℕ, F.card=r+1 := ⟨F.card-1,by omega⟩
  have sub : (F : Set (Site (k+1))) ⊆ V := fun _ h => (hF h).1
  have le1 : k+1 ≤ (r+1)*(δ+1) := by
    by_contra! hl
    exact disjoint_left.mp ((low r).1 hl) hq (SubcriticalSecants.mem_secants_of_minimal minrep hr sub)
  have le2 : (r+1)*(δ+1) ≤ k+1 := by
    by_contra! hu
    have hbad : q∈bad r V := ⟨c,R,F,empty,hF,minrep,hr,htop⟩
    rw [segment_eq_image'] at hq
    obtain ⟨t,ht,rfl⟩ := hq
    exact high r hu ⟨⟨t,ht⟩,hbad⟩
  have eq := le_antisymm le2 le1
  refine ⟨hr ▸ eq,?_⟩
  have lt := Submodule.finrank_lt htop
  simp only [finrank_euclideanSpace_fin] at lt
  have ge : ¬ Module.finrank ℝ (contactSpan (tangent V) (F : Set (Site (k+1)))) < k := by
    intro hh
    apply disjoint_left.mp ((low r).2 eq) hq
    exact ⟨F,minrep,hr,sub,by simpa using hh⟩
  omega

end Crossings.SubcriticalSecantsPhysical
