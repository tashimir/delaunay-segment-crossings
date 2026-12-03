-- The Hessian and the transverse chord at the two contacts of a shortest-axis fibre.
import Crossings.EllipsoidBody
import Crossings.EllipsoidSupport
import Crossings.ChartInvariance
import Crossings.RegularManifold

noncomputable section

namespace Crossings.EllipsoidContacts

open Set Metric Filter Crossings.OrdinaryPower Crossings.OrdinaryLocus
open Crossings.RegularManifold Crossings.RegularContacts
open scoped Topology BigOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : Type*} [Fintype ι]

private def quadratic (L : ι → X →L[ℝ] ℝ) (c : ι → ℝ) (p y : X) : ℝ :=
  ∑ i, c i * (L i y - L i p)^2

private def firstVariation (L : ι → X →L[ℝ] ℝ) (c : ι → ℝ) (p y : X) : X →L[ℝ] ℝ :=
  ∑ i, (2*c i*(L i y-L i p)) • L i

private theorem quadratic_derivative (L : ι → X →L[ℝ] ℝ) (c : ι → ℝ) (p y : X) :
    HasFDerivAt (quadratic L c p) (firstVariation L c p y) y := by
  apply HasFDerivAt.fun_sum
  intro i _
  convert ((((L i).hasFDerivAt.sub_const (L i p)).pow 2).const_mul (c i)) using 1
  ext v
  simp
  ring

private theorem curvature_quadratic (L : ι → X →L[ℝ] ℝ) (c : ι → ℝ) (p v : X) :
    curvature (quadratic L c p) p v = 2 * ∑ i, c i * (L i v)^2 := by
  have heq : fderiv ℝ (quadratic L c p) = firstVariation L c p :=
    funext fun y => (quadratic_derivative L c p y).fderiv
  have hd : HasFDerivAt (firstVariation L c p)
      (∑ i, ((2*c i) • L i).smulRight (L i)) p := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact (((L i).hasFDerivAt.sub_const (L i p)).const_smul (2*c i)).smul_const (L i)
  unfold curvature
  rw [heq, hd.fderiv, Finset.mul_sum]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem quadratic_at_chart {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : ι → X →L[ℝ] ℝ) (c : ι → ℝ) (φ : D → X) (x u : D)
    (hφ : ContDiffAt ℝ 2 φ x) :
    curvature ((quadratic L c (φ x)) ∘ φ) x u =
      2 * ∑ i, c i * (L i (fderiv ℝ φ x u))^2 := by
  have hq : ContDiffAt ℝ 2 (quadratic L c (φ x)) (φ x) := by
    unfold quadratic
    fun_prop
  have hc : fderiv ℝ (quadratic L c (φ x)) (φ x) = 0 := by
    rw [(quadratic_derivative ..).fderiv]
    simp [firstVariation]
  unfold curvature
  rw [ChartInvariance.hessian_comp_at_critical hq hφ hc]
  exact curvature_quadratic L c (φ x) _

private abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))

private def coord {k : ℕ} (i : Fin (k+1)) : Space k →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin (k+1) => ℝ) i

variable {k : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {V : Set (Space k)} {ι' : Type*}

omit [FiniteDimensional ℝ D] in

theorem weighted_normal {a : Fin (k+1) → ℝ} (φ : D → Space k) {x : D}
    (hφ : DifferentiableAt ℝ φ x) (hlevel : ∀ᶠ y in 𝓝 x, ∑ i, (φ y i / a i)^2 = 1) (u : D) :
    ∑ i, (2*(φ x i)/(a i)^2)*(fderiv ℝ φ x u i) = 0 := by
  let L := fun i : Fin (k+1) => coord i (k := k)
  let c := fun i => ((a i)^2)⁻¹
  have h : quadratic L c 0 ∘ φ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hlevel] with y hy
    rw [← hy]
    change ∑ i, c i * (L i (φ y)-L i 0)^2 = _
    simp only [map_zero, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    change ((a i)^2)⁻¹*(φ y i)^2 = (φ y i/a i)^2
    rw [div_pow, div_eq_inv_mul]
  have hz := congrArg (fun f : D →L[ℝ] ℝ => f u) h.fderiv_eq
  rw [fderiv_comp _ (quadratic_derivative ..).differentiableAt hφ, (quadratic_derivative ..).fderiv] at hz
  simpa [firstVariation, L, c, coord, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hz

omit [FiniteDimensional ℝ D] in
private theorem exists_horizontal {a : Fin (k+1) → ℝ} (ha : 0 < a 0)
    (φ : D → Space k) {x : D} (hφ : DifferentiableAt ℝ φ x)
    (hlevel : ∀ᶠ y in 𝓝 x, ∑ i, (φ y i/a i)^2 = 1) (hp : φ x 0 ≠ 0)
    (hinj : Function.Injective (fderiv ℝ φ x)) {u : D} (hu : u ≠ 0) :
    ∃ i : Fin k, fderiv ℝ φ x u i.succ ≠ 0 := by
  by_contra! allzero
  have hn := weighted_normal φ hφ hlevel u
  rw [Fin.sum_univ_succ] at hn
  simp only [allzero, mul_zero, Finset.sum_const_zero, add_zero] at hn
  have h0 : fderiv ℝ φ x u 0 = 0 := (mul_eq_zero.mp hn).resolve_left
    (div_ne_zero (mul_ne_zero (by norm_num) hp) (pow_ne_zero _ ha.ne'))
  apply hu
  apply hinj
  rw [map_zero]
  ext i
  exact Fin.cases h0 allzero i

omit [FiniteDimensional ℝ D] in

theorem ordinary_of_horizontal_power {a : Fin (k+1) → ℝ} (ha : 0 < a 0)
    (A : EmbeddedAtlas D V ι') (hV : ∀ p ∈ V, ∑ i, (p i/a i)^2 = 1)
    (b : Space k × ℝ) (p : V) (hp : (p : Space k) 0 ≠ 0)
    (c : Fin k → ℝ) (hc : ∀ i, 0 < c i)
    (hpower : ∀ w ∈ V, ‖w-b.1‖^2-b.2^2 =
      ∑ i : Fin k, c i * (w i.succ-(p : Space k) i.succ)^2) :
    Ordinary A.chart b p := by
  classical
  obtain ⟨i,hi⟩ := A.cover p
  let e := A.chart i
  let x := e.symm p
  let φ : D → Space k := fun y => e y
  have hx : x ∈ e.source := e.map_target hi
  have hxp : φ x = p := congrArg Subtype.val (e.right_inv hi)
  have hφ : ContDiffAt ℝ 2 φ x := (A.smooth i).contDiffAt (e.open_source.mem_nhds hx)
  let L := fun j : Fin k => coord (k := k) j.succ
  have he : (fun y => chartPower φ (b,y)) = quadratic L c (φ x) ∘ φ := by
    funext y
    change ‖φ y-b.1‖^2-b.2^2 = ∑ j : Fin k, c j * ((φ y) j.succ - (φ x) j.succ)^2
    rw [hxp]
    exact hpower (φ y) (e y).property
  refine ⟨i,hi,?_⟩
  intro u hu
  change 0 < curvature (chartPower φ) (b,x) (0,u)
  rw [← ChartInvariance.fibre_curvature (chartPower_contDiffAt _ _ hφ), he, quadratic_at_chart L c φ x u hφ]
  apply mul_pos (by norm_num)
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (hc j).le (sq_nonneg _)
  · obtain ⟨j,hj⟩ := exists_horizontal ha φ (hφ.differentiableAt (by norm_num))
      (Eventually.of_forall (fun y => hV _ (e y).property)) (hxp ▸ hp) (A.immersion i _ hx)
      (u := u) (fun h => by simp [h] at hu)
    exact ⟨j,Finset.mem_univ _,mul_pos (hc j) (sq_pos_of_ne_zero hj)⟩

theorem contactSpan_of_fibre {a : Fin (k+1) → ℝ} (ha : 0 < a 0)
    (A : EmbeddedAtlas D V ι') (hd : Module.finrank ℝ D = k)
    (hV : ∀ p ∈ V, ∑ i, (p i/a i)^2 = 1) {p q : Space k} (hpV : p ∈ V)
    (hp : p 0 ≠ 0) (hdiff : p 0 ≠ q 0) (hhor : ∀ i : Fin k, p i.succ = q i.succ)
    {F : Set (Space k)} (hpF : p ∈ F) (hqF : q ∈ F) :
    contactSpan (tangent V) F = ⊤ := by
  classical
  let p' : V := ⟨p,hpV⟩
  obtain ⟨i,hi⟩ := A.cover p'
  let e := A.chart i
  let x := e.symm p'
  let φ : D → Space k := fun y => e y
  let B := fderiv ℝ φ x
  have hx : x ∈ e.source := e.map_target hi
  have hxp : φ x = p := congrArg Subtype.val (e.right_inv hi)
  have hφ : ContDiffAt ℝ 1 φ x := ((A.smooth i).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt
    (e.open_source.mem_nhds hx)
  have hiB : Function.Injective B := A.immersion i _ hx
  have hT : tangent V p = B.toLinearMap.range := by
    unfold tangent
    rw [TangentIncidence.tangentConeAt_eq_range_of_injective e p' hi hφ hiB, Submodule.span_eq]
  have hle : tangent V p ≤ contactSpan (tangent V) F := by
    intro v hv
    exact Submodule.subset_span <| Or.inr <| mem_iUnion.mpr
      ⟨p,mem_iUnion.mpr ⟨hpF,hv⟩⟩
  have chord : p-q ∈ contactSpan (tangent V) F :=
    Submodule.subset_span <| Or.inl ⟨p,hpF,q,hqF,rfl⟩
  have nontangent : p-q ∉ tangent V p := by
    rw [hT]
    rintro ⟨u,hu⟩
    have hn := weighted_normal φ (hφ.differentiableAt one_ne_zero)
      (Eventually.of_forall (fun y => hV _ (e y).property)) u
    change B u = p-q at hu
    change ∑ j, (2*(φ x j)/(a j)^2)*(B u j) = 0 at hn
    rw [hu,hxp,Fin.sum_univ_succ] at hn
    have hz (j : Fin k) : (p-q) j.succ = 0 := sub_eq_zero.mpr (hhor j)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at hn
    exact (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hp) (pow_ne_zero _ ha.ne'))
      (sub_ne_zero.mpr hdiff)) hn
  have hlt : tangent V p < contactSpan (tangent V) F :=
    lt_of_le_of_ne hle (fun h => nontangent (h ▸ chord))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hT, LinearMap.finrank_range_of_inj hiB, hd] at hr
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  simpa [Space] using hr

open EllipsoidSupport (boundary level coeff point halfWidth)
open Crossings.SupportFamily

private theorem both_sites_of_convex_rep {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {y p q : Y} {S : Set Y} (hS : S ⊆ {p,q}) (hy : y ∈ convexHull ℝ S)
    (hp : y ≠ p) (hq : y ≠ q) : p ∈ S ∧ q ∈ S := by
  have force {a b : Y} (h : S ⊆ {a,b}) (hne : y ≠ b) : a ∈ S := by
    by_contra ha
    have hs : S ⊆ {b} := by
      intro x hx
      exact (mem_insert_iff.mp (h hx)).resolve_left (fun e => ha (e ▸ hx))
    have eqn := convexHull_mono hs hy
    rw [convexHull_singleton] at eqn
    exact hne eqn
  exact ⟨force hS hq, force (by rwa [pair_comm]) hp⟩

theorem regular_of_fibre {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hs : ∀ i : Fin k, a 0 < a i.succ) (A : EmbeddedAtlas D (boundary a) ι')
    (hd : Module.finrank ℝ D = k) {y : Space k} (hy : level a y < 1)
    (hin : y ∈ interior (convexHull ℝ (boundary a)))
    (contacts : ∀ c r, (y,c,r) ∈ family (boundary a) univ →
      boundary a ∩ sphere c r = {point y (-halfWidth a y), point y (halfWidth a y)})
    (power : ∀ c r, (y,c,r) ∈ family (boundary a) univ → ∀ w ∈ boundary a,
      ‖w-c‖^2-r^2 = ∑ i : Fin k, coeff a i*(w i.succ-y i.succ)^2) :
    y ∈ regular A := by
  classical
  let p := point y (-halfWidth a y)
  let q := point y (halfWidth a y)
  have habs := (EllipsoidSupport.width_properties ha hy).1
  have hb := (abs_nonneg (y 0)).trans_lt habs
  obtain ⟨hp,hq⟩ := EllipsoidSupport.endpoints_mem ha hy
  have hny : y ∉ boundary a := fun he => hy.ne he
  refine ⟨hin,hny,?_⟩
  intro c r supp
  have sites : boundary a ∩ sphere c r = {p,q} := contacts c r supp
  constructor
  · intro x hx
    have hmem : (x : Space k) ∈ ({p,q} : Set (Space k)) := sites ▸ ⟨x.property,hx⟩
    have hx' : (x : Space k) = p ∨ (x : Space k) = q := hmem
    have hx₀ : (x : Space k) 0 ≠ 0 := by
      rcases hx' with h|h <;> simp only [h,p,q,EllipsoidSupport.point_zero]
      · exact neg_ne_zero.mpr hb.ne'
      · exact hb.ne'
    have hxH (i : Fin k) : (x : Space k) i.succ = y i.succ := by
      rcases hx' with h|h <;> simp [h,p,q]
    apply ordinary_of_horizontal_power (ha 0) A (fun _ hw => hw) (c,r) x hx₀
      (coeff a) (EllipsoidSupport.coeff_pos ha hs)
    intro w hw
    simpa only [hxH] using power c r supp w hw
  · intro F hF hm
    rw [sites] at hF
    obtain ⟨hpF,hqF⟩ := both_sites_of_convex_rep hF hm.1
      (fun h => hny (h ▸ hp)) (fun h => hny (h ▸ hq))
    apply contactSpan_of_fibre (ha 0) A hd (fun _ h => h) hp (q := q) _ _ _ hpF hqF
    · simpa [p] using hb.ne'
    · change point y (-halfWidth a y) 0 ≠ point y (halfWidth a y) 0
      simp only [EllipsoidSupport.point_zero]
      linarith
    · intro i
      simp [q]

theorem regular_interior {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 < a i)
    (hs : ∀ i : Fin k, a 0 < a i.succ) (A : EmbeddedAtlas D (boundary a) ι')
    (hd : Module.finrank ℝ D = k) {y : Space k} (hy : y ∈ interior (EllipsoidSupport.solid a)) :
    y ∈ regular A := by
  have hh : convexHull ℝ (boundary a) = EllipsoidSupport.solid a := EllipsoidBody.hull_boundary a ha
  have hi : interior (EllipsoidSupport.solid a) = {w | level a w < 1} := EllipsoidBody.interior_solid a ha
  have hy' : level a y < 1 := by
    change y ∈ {w | level a w < 1}
    rwa [← hi]
  exact regular_of_fibre ha hs A hd hy' (hh ▸ hy)
    (fun _ _ h => EllipsoidSupport.contacts_fiber ha hs hy' h)
    (fun _ _ h _ hw => EllipsoidSupport.power_eq ha hs hy' h hw)

end Crossings.EllipsoidContacts
