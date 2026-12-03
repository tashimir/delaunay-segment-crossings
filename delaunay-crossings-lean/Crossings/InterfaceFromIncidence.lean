-- Reconstruction of a two-sided interface from a single physical supporting ball and the three exclusions on additional or degenerate contacts.
import Crossings.SupportingExtremes
import Crossings.GeometricInterfaceWalk

noncomputable section
namespace Crossings.InterfaceFromIncidence

open Set Metric Filter Secant RegularManifold RegularContacts OrdinaryLocus EndpointPower
open scoped Topology InnerProductSpace

variable {δ k r : ℕ} {I : Type*} {V : Set (Site (k+1))}

theorem physical (A : EmbeddedAtlas (Site δ) V I) (compact : IsCompact V)
    {q c : Site (k+1)} {R : ℝ} {F : Finset (Site (k+1))}
    (inside : q∈interior (convexHull ℝ V)) (minimal : MinimalRep q F)
    (card : F.card=r+1) (critical : k+1=(r+1)*(δ+1))
    (rank : Module.finrank ℝ (contactSpan (tangent V) (F:Set (Site (k+1))))=k)
    (initial : Disjoint V (ball c R)) (sites : (F:Set (Site (k+1)))⊆V ∩ sphere c R)
    (ordinary : ∀ z t, Disjoint V (ball z t) → (F:Set (Site (k+1)))⊆sphere z t →
      ∀ y : V, (y:Site (k+1))∈sphere z t → Ordinary A.chart (z,t) y)
    (scarce : ∀ z t, Disjoint V (ball z t) → (F:Set (Site (k+1)))⊆sphere z t →
      ((V ∩ sphere z t) \ (F:Set (Site (k+1)))).Subsingleton)
    (transverse : ∀ z t, Disjoint V (ball z t) → (F:Set (Site (k+1)))⊆sphere z t →
      ∀ y∈V ∩ sphere z t, y∉F → ∀ p∈F, ∀ ν ∈ (contactSpan (tangent V) (F:Set (Site (k+1))))ᗮ,
        ‖ν‖=1 → ⟪ν,y-p⟫_ℝ≠0) :
    Nonempty (GeometricInterfaceWalk.PhysicalInterface A q) := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<F.card by omega)
  let W := contactSpan (tangent V) (F:Set (Site (k+1)))
  have proper : W≠⊤ := fun eq => by
    change Module.finrank ℝ W=k at rank
    rw [eq,finrank_top,finrank_euclideanSpace_fin] at rank
    omega
  obtain ⟨v,hv,vne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Wᗮ≠⊥ from fun h => proper (Submodule.orthogonal_eq_bot_iff.mp h))
  let ν := ‖v‖⁻¹ • v
  have nn : ‖ν‖=1 := norm_smul_inv_norm (𝕜:=ℝ) vne
  have ortho := Wᗮ.smul_mem (‖v‖⁻¹) hv
  have fd (x) (hx : x∈F) : ⟪ν,x-p⟫_ℝ=0 :=
    (Submodule.mem_orthogonal' _ _).mp ortho _
      (Submodule.subset_span (Or.inl ⟨x,hx,p,hp,rfl⟩))
  have coord (x) (hx : x∈F) : ⟪ν,x⟫_ℝ=⟪ν,p⟫_ℝ := sub_eq_zero.mp (by simpa only [inner_sub_right] using fd x hx)
  let L := innerSL ℝ ν
  have plane : ⟪ν,q-p⟫_ℝ=0 := by
    rw [inner_sub_right,sub_eq_zero]
    exact convexHull_min (t:={y | L y=L p}) (fun x hx => coord x hx)
      (convex_hyperplane L.toLinearMap.isLinear _) minimal.1
  have start : dist p c=R := (sites hp).2
  obtain ⟨l,h,hl,hh,interval⟩ := SupportingInterval.exists_interval
    (c:=c) inside nn plane (start.symm ▸ initial)
  let C (a:ℝ) := c+(a/2) • ν
  let rad (a:ℝ) := dist p (C a)
  have touch (a : ℝ) (x : Site (k+1)) : x∈sphere (C a) (rad a) ↔ power c p ν a x=0 := by
    simp only [C,rad,mem_sphere,dist_eq_norm,power,sub_eq_zero]
    exact ⟨fun h => congrArg (·^2) h,fun h => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
  have onBase (a : ℝ) : (F:Set (Site (k+1)))⊆sphere (C a) (rad a) := by
    intro x hx
    apply (touch a x).mpr
    have h0 : x∈sphere (C 0) (rad 0) := by simpa [C,rad,start] using (sites hx).2
    rw [power_increment c p ν x 0 a,(touch 0 x).mp h0,fd x hx,mul_zero,sub_self]
  have empty (a : ℝ) : Disjoint V (ball (C a) (rad a)) ↔ a∈Icc l h := Set.ext_iff.mp interval a
  have feasible (a : ℝ) := (PencilInterval.empty_iff_power (V:=V) c p ν a).symm.trans (empty a)
  have endpoints {a : ℝ} (ha : a∈({l,h}:Set ℝ)) : a∈Icc l h := by
    rcases ha with rfl|ha
    · exact ⟨le_rfl,hl.trans hh⟩
    · have e : a=h := ha
      rw [e]
      exact ⟨hl.trans hh,le_rfl⟩
  have stable (a) (ha : a∈({l,h}:Set ℝ)) (x : V) (hx : (x:Site (k+1))∈F) (hpow : power c p ν a x=0) :
      ∀ᶠ z : ℝ × V in 𝓝 (a,x), 0≤power c p ν z.1 z.2 := by
    obtain ⟨i,oi⟩ := ordinary _ _ ((empty a).mpr (endpoints ha)) (onBase a) x (onBase a hx)
    let e := A.chart i
    have hs := e.map_target oi.1
    apply SupportingExtremes.stable_base e c p ν a x ((feasible a).mpr (endpoints ha)) hpow
      (fd x hx) oi ((A.smooth i).contDiffAt (e.open_source.mem_nhds hs))
    intro w
    apply (Submodule.mem_orthogonal' _ _).mp ortho
    apply Submodule.subset_span
    apply Or.inr
    refine mem_iUnion.mpr ⟨(x:Site (k+1)),mem_iUnion.mpr ⟨hx,?_⟩⟩
    have eq : (e (e.symm x):Site (k+1))=x := congrArg Subtype.val (e.right_inv oi.1)
    rw [←eq,InterfaceChartTransport.tangent_at_coordinate A i hs]
    exact LinearMap.mem_range_self _ _
  have tr (a) (ha : a∈({l,h}:Set ℝ)) (x) (xV:x∈V) (xf:x∉(F:Set (Site (k+1)))) (hx:power c p ν a x=0) :=
    transverse _ _ ((empty a).mpr (endpoints ha)) (onBase a) x ⟨xV,(touch a x).mpr hx⟩ xf p hp ν ortho nn
  have un (a) (ha : a∈({l,h}:Set ℝ)) : ({x∈V | power c p ν a x=0} \ (F:Set (Site (k+1)))).Subsingleton := by
    intro x hx y hy
    exact scarce _ _ ((empty a).mpr (endpoints ha)) (onBase a)
      ⟨⟨hx.1.1,(touch _ _).mpr hx.1.2⟩,hx.2⟩ ⟨⟨hy.1.1,(touch _ _).mpr hy.1.2⟩,hy.2⟩
  obtain ⟨sep,x,y,xout,yout,xy,_,_,xContacts,yContacts⟩ :=
    SupportingExtremes.opposite_endpoints compact (F:Set _) c p ν (hl.trans hh) feasible
      (fun a _ x hx => ⟨(sites hx).1,(touch _ _).mp (onBase a hx)⟩) stable tr un
  have el : l∈Icc l h := ⟨le_rfl,sep.le⟩
  have eh : h∈Icc l h := ⟨sep.le,le_rfl⟩
  have diff : C l≠C h := by
    intro e
    have s : (l/2-h/2) • ν = 0 := by rw [sub_smul,sub_eq_zero]; exact add_left_cancel e
    rcases smul_eq_zero.mp s with h|h
    · linarith
    · simp [h] at nn
  have xV : x∈V := (show x∈V ∩ sphere (C l) (rad l) from xContacts.symm ▸ mem_insert _ _).1
  have yV : y∈V := (show y∈V ∩ sphere (C h) (rad h) from yContacts.symm ▸ mem_insert _ _).1
  exact ⟨⟨r,critical,F,minimal,card,by simpa using rank,C l,C h,rad l,rad h,dist_nonneg,dist_nonneg,
    diff,(empty l).mpr el,(empty h).mpr eh,⟨x,xV⟩,⟨y,yV⟩,xout,yout,fun eq => xy (congrArg Subtype.val eq),
    xContacts,yContacts,ordinary _ _ ((empty l).mpr el) (onBase l),ordinary _ _ ((empty h).mpr eh) (onBase h)⟩⟩

end Crossings.InterfaceFromIncidence
