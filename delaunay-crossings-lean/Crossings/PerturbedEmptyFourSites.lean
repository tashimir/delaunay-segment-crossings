-- The physical circumsphere of a perturbed helical quartet.
import Crossings.PerturbedEmpty
import Crossings.PerturbedTiltRoot

noncomputable section
namespace Crossings.PerturbedEmpty
open Set Metric CircleGeometry SupportSlopes

theorem four_sites {Γ : Set Space} {J : Set ℝ} {b : ℝ → Space} {rear : Bool → ℝ → Space}
    (compact : IsCompact Γ) (chart : IsCompact J) (conv : Convex ℝ J)
    (smooth : ∀ u∈J, ContDiffAt ℝ 2 b u) (diff : Differentiable ℝ b) {a E m : ℝ}
    (ha : 0<a) (hE : 0≤E) (hm : 0<m) :
    ∃ δ>0, ∃ D>0, ∃ w₀>0, ∀ w∈Ioo (0:ℝ) w₀, ∀ t e f g : ℝ,
      e∈Icc (1:ℝ) 2 → f∈J → g∈J → t+w^2≤f → f<g →
      (∀ k∈Icc (0:ℝ) 4, ∀ u∈Icc f g, ∃ ξ∈Icc (1:ℝ) 2,
        dist (PerturbedTilt.ideal e k ξ) (PerturbedTilt.data b rear t e f w k u)<δ) →
      (∀ k∈Icc (0:ℝ) 4, let τ := t+k*w^3
        (∀ u∈J, a*(u-τ)^2-E*(w^3)^2 ≤ iteratedDeriv 2 (fun v => HelicalContact.power τ (b v)) u) ∧
        (∀ i u, u∈J → a*(u-τ)^2-E*(w^3)^2 ≤ HelicalContact.power τ (rear i u)) ∧
        (∀ x∈Γ \ marked b rear J, m≤HelicalContact.power τ x)) →
      let r := t+e*w^3
      AffineIndependent ℝ (![rear true t,rear false r,b f,b g] : Fin 4 → Space) ∧
        ∃ o R, Localized Γ b rear J t r f g (D*w^3) o R := by
  obtain ⟨δ,hδ,C,hC,tilt⟩ := PerturbedTilt.uniform_four_sites
  obtain ⟨D,hD,w₀,hw₀,exclude⟩ := localized compact chart conv smooth ha hE hC.le hm
  refine ⟨δ,hδ,D,hD,w₀,hw₀,?_⟩
  intro w hw t e f g he hf hg offset fg close raw
  obtain ⟨ind,bounded,k,hk,hit⟩ := tilt b rear t e f g w diff hw.1 he fg close
  let L := PerturbedTilt.correction b rear t e f w k
  have hkc : k∈Icc (0:ℝ) 4 := ⟨hk.1.le,hk.2.le⟩
  obtain ⟨grad,intercept⟩ := bounded k hkc
  obtain ⟨frontLower,rearLower,exterior⟩ := raw k hkc
  have distinct := ind.injective.ne (by decide : (0:Fin 4)≠1)
  obtain ⟨R,loc⟩ := exclude w hw t e k f g L he hkc hf hg offset fg
    distinct grad intercept hit frontLower rearLower exterior
  exact ⟨ind,_,R,loc⟩

theorem sampled_indices {I : Type*} {Γ : Set Space} {J : Set ℝ} {b : ℝ → Space}
    {rear : Bool → ℝ → Space} {t r f g d R : ℝ} {o : Space}
    (loc : Localized Γ b rear J t r f g d o R) {y : I → Space} (inj : Function.Injective y)
    (sites : range y⊆Γ) (v : Fin 4 → I)
    (sel : y ∘ v = ![rear true t,rear false r,b f,b g])
    (next : ∀ u∈Ioo f g, b u∉range y)
    (plus : ∀ u∈J, |u-t|≤d → rear true u∈range y → u=t)
    (minus : ∀ u∈J, |u-r|≤d → rear false u∈range y → u=r) :
    (∀ i, y (v i)∈sphere o R) ∧ (∀ j∉range v, R<dist (y j) o) ∧
      Disjoint (range y) (ball o R) := by
  have eqs : range (y ∘ v)=vertices b rear t r f g := by
    rw [sel]
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [vertices]
    · intro hx
      rcases hx with rfl|rfl|rfl|hx
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,hx.symm⟩
  have selected : vertices b rear t r f g⊆range y := by
    rw [←eqs,range_comp]
    exact image_subset_range _ _
  obtain ⟨_,empty,strict,_⟩ := sampled loc sites selected next plus minus
  refine ⟨fun i => loc.2.1 (eqs ▸ (mem_range_self (f:=y ∘ v) i)),?_,empty⟩
  intro j hj
  apply strict _ ⟨mem_range_self j,?_⟩
  rw [←eqs]
  rintro ⟨i,hi⟩
  exact hj ⟨i,inj hi⟩

end Crossings.PerturbedEmpty
