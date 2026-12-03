-- The normal line of centres through moving base sites.
import Crossings.EndpointPower
import Crossings.SecantDifferential

noncomputable section

namespace Crossings.BasePencil

open Filter Set Crossings.Secant Crossings.EndpointPower
open scoped Topology InnerProductSpace

variable {F X : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} [Fintype I]

def rowOperator (u : I → F) : F →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => innerSL ℝ (u i)

private def rowOperatorMap : (I → F) →L[ℝ] (F →L[ℝ] (I → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := rowOperator
      map_add' := by intro u v; ext c i; exact inner_add_left _ _ _
      map_smul' := by intro a u; ext c i; exact real_inner_smul_left _ _ _ }

private theorem row_solve (u : X → I → F) (b : X → I → ℝ) (x₀ : X) (v : F)
    (hu : ∀ i, ContDiffAt ℝ 1 (fun x => u x i) x₀)
    (hb : ∀ i, ContDiffAt ℝ 1 (fun x => b x i) x₀)
    (hinv : (rowOperator (u x₀)).IsInvertible) (hv : rowOperator (u x₀) v = b x₀) :
    ∃ c : X → F, c x₀ = v ∧ ContDiffAt ℝ 1 c x₀ ∧
      ∀ᶠ x in 𝓝 x₀, rowOperator (u x) (c x) = b x := by
  let A (x : X) := rowOperator (u x)
  have hA : ContDiffAt ℝ 1 A x₀ :=
    (rowOperatorMap (F := F) (I := I)).contDiff.contDiffAt.comp x₀ (contDiffAt_pi.mpr hu)
  let c (x : X) := (A x).inverse (b x)
  refine ⟨c, hinv.inverse_apply_eq.mpr hv.symm, ?_, ?_⟩
  · exact (hinv.contDiffAt_map_inverse.comp x₀ hA).clm_apply (contDiffAt_pi.mpr hb)
  · filter_upwards [hA.continuousAt hinv.eventually_nhds] with x hx
    obtain ⟨e, he⟩ := hx
    change A x ((A x).inverse (b x)) = b x
    rw [← he]
    simp

theorem normal_completion (u : I → F) (N : F) (hN : N ≠ 0)
    (hcard : Module.finrank ℝ F = Fintype.card I + 1)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (range u)) = Fintype.card I)
    (hn : ∀ i, ⟪u i, N⟫_ℝ = 0) :
    (rowOperator (fun i : Option I => i.elim N u)).IsInvertible := by
  let W := Submodule.span ℝ (range u)
  have hmem (v : F) (h : ∀ i, ⟪u i,v⟫_ℝ = 0) : v ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hle : W ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      simpa [LinearMap.mem_ker, real_inner_comm v] using h i
    simpa [LinearMap.mem_ker, real_inner_comm v] using hle hw
  have hone : Module.finrank ℝ Wᗮ = 1 := by
    have hdim := W.finrank_add_finrank_orthogonal
    change Module.finrank ℝ W = _ at hrank
    omega
  let A := rowOperator (fun i : Option I => i.elim N u)
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    intro v hv
    have hw := hmem v (fun i => congrFun hv (some i))
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hone (hmem N hn) hN] at hw
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hk : ⟪N,k • N⟫_ℝ = 0 := congrFun hv none
    rw [real_inner_smul_right, mul_eq_zero] at hk
    rcases hk with hk | hk
    · simp [hk]
    · exact (hN (inner_self_eq_zero.mp hk)).elim
  have hdim : Module.finrank ℝ F = Module.finrank ℝ (Option I → ℝ) := by
    simpa [Module.finrank_pi_fintype] using hcard
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) hdim).mp hinj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv,rfl⟩

theorem moving_pencil (u : X → I → F) (b : X → I → ℝ) (x₀ : X) (C N : F)
    (hu : ∀ i, ContDiffAt ℝ 1 (fun x => u x i) x₀)
    (hb : ∀ i, ContDiffAt ℝ 1 (fun x => b x i) x₀)
    (hN : N ≠ 0) (hcard : Module.finrank ℝ F = Fintype.card I + 1)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (range (u x₀))) = Fintype.card I)
    (hn : ∀ i, ⟪u x₀ i,N⟫_ℝ = 0) (hc : ∀ i, ⟪u x₀ i,C⟫_ℝ = b x₀ i) :
    ∃ c ν : X → F, c x₀ = C ∧ ν x₀ = N ∧ ContDiffAt ℝ 1 c x₀ ∧
      ContDiffAt ℝ 1 ν x₀ ∧ ∀ᶠ x in 𝓝 x₀, ν x ≠ 0 ∧
        ∀ (a : ℝ) (i : I), ⟪u x i, c x + (a/2) • ν x⟫_ℝ = b x i := by
  let U (x : X) (i : Option I) := i.elim N (u x)
  have hU (i : Option I) : ContDiffAt ℝ 1 (fun x => U x i) x₀ := by
    cases i with
    | none => exact contDiffAt_const
    | some i => exact hu i
  have hi := normal_completion (u x₀) N hN hcard hrank hn
  let B (x : X) (i : Option I) := i.elim ⟪N,C⟫_ℝ (b x)
  have hB (i : Option I) : ContDiffAt ℝ 1 (fun x => B x i) x₀ := by
    cases i with
    | none => exact contDiffAt_const
    | some i => exact hb i
  have hC : rowOperator (U x₀) C = B x₀ := by
    funext i; cases i with
    | none => rfl
    | some i => exact hc i
  obtain ⟨c,hc₀,hcs,hce⟩ := row_solve U B x₀ C hU hB hi hC
  let d (i : Option I) := i.elim ⟪N,N⟫_ℝ (fun _ => 0)
  have hD : rowOperator (U x₀) N = d := by
    funext i; cases i with
    | none => rfl
    | some i => exact hn i
  obtain ⟨ν,hn₀,hns,hne⟩ := row_solve U (fun _ => d) x₀ N hU (fun _ => contDiffAt_const) hi hD
  refine ⟨c,ν,hc₀,hn₀,hcs,hns,?_⟩
  filter_upwards [hce,hne] with x hx hy
  have hn' : ⟪N,ν x⟫_ℝ = ⟪N,N⟫_ℝ := congrFun hy none
  refine ⟨fun h => hN (by simpa [h] using hn'.symm), ?_⟩
  intro a i
  have hc' : ⟪u x i,c x⟫_ℝ = b x i := congrFun hx (some i)
  have hz : ⟪u x i,ν x⟫_ℝ = 0 := congrFun hy (some i)
  simp [inner_add_right,real_inner_smul_right,hc',hz]

abbrev Tuple (δ r : ℕ) := Fin (r + 1) → Site δ
abbrev Rows (δ r : ℕ) := Fin r ⊕ (Fin (r + 1) × Fin δ)

variable {δ r d : ℕ}

def siteRows (φ : Fin (r + 1) → Site δ → Site d) (x : Tuple δ r) : Rows δ r → Site d
  | .inl i => φ i.castSucc (x i.castSucc) - φ (Fin.last r) (x (Fin.last r))
  | .inr (i,k) => fderiv ℝ (φ i) (x i) ((EuclideanSpace.basisFun (Fin δ) ℝ) k)

def siteRhs (φ : Fin (r + 1) → Site δ → Site d) (x : Tuple δ r) : Rows δ r → ℝ
  | .inl i => (‖φ i.castSucc (x i.castSucc)‖^2 - ‖φ (Fin.last r) (x (Fin.last r))‖^2) / 2
  | .inr (i,k) => ⟪siteRows φ x (.inr (i,k)),φ i (x i)⟫_ℝ

theorem span_siteRows (φ : Fin (r + 1) → Site δ → Site d) (z : Parameters δ r) :
    Submodule.span ℝ (range (siteRows φ z.1)) = chordTangents φ z := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with k | ⟨i,k⟩
    · exact Submodule.subset_span (Or.inl ⟨k,rfl⟩)
    · exact Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨i,_,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro w (⟨i,rfl⟩ | hw)
    · exact Submodule.subset_span ⟨.inl i,rfl⟩
    · obtain ⟨i,v,rfl⟩ := mem_iUnion.mp hw
      let b := (EuclideanSpace.basisFun (Fin δ) ℝ).toBasis
      rw [← b.sum_repr v, map_sum]
      apply Submodule.sum_mem
      intro k _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (i,k),rfl⟩)

theorem rows_smooth (φ : Fin (r + 1) → Site δ → Site d) (x : Tuple δ r)
    (h : ∀ i, ContDiffAt ℝ 2 (φ i) (x i)) :
    (∀ k, ContDiffAt ℝ 1 (fun y => siteRows φ y k) x) ∧
    (∀ k, ContDiffAt ℝ 1 (fun y => siteRhs φ y k) x) := by
  have hp (i) : ContDiffAt ℝ 1 (fun y : Tuple δ r => φ i (y i)) x :=
    ((h i).of_le (by norm_num)).comp x (by fun_prop)
  have ht (i k) : ContDiffAt ℝ 1
      (fun y : Tuple δ r => siteRows φ y (.inr (i,k))) x :=
    (((h i).fderiv_right (show 1+1 ≤ (2 : WithTop ℕ∞) by norm_num)).comp x
      (show ContDiffAt ℝ 1 (fun y : Tuple δ r => y i) x by fun_prop)).clm_apply contDiffAt_const
  constructor
  · rintro (k | ⟨i,k⟩)
    · exact (hp _).sub (hp _)
    · exact ht i k
  · rintro (k | ⟨i,k⟩)
    · exact (((hp _).norm_sq ℝ).sub ((hp _).norm_sq ℝ)).div_const 2
    · exact (ht i k).inner ℝ (hp i)

private theorem zero_power_iff (p q c : Site d) :
    ‖p-c‖^2 - ‖q-c‖^2 = 0 ↔ ⟪p-q,c⟫_ℝ = (‖p‖^2 - ‖q‖^2)/2 := by
  simp only [norm_sub_sq_real,inner_sub_left]
  constructor <;> intro h <;> linarith

private theorem vanishing_of_rows (φ : Fin (r + 1) → Site δ → Site d) (x : Tuple δ r) (C N : Site d)
    (hs : ∀ i, DifferentiableAt ℝ (φ i) (x i)) (a : ℝ)
    (h : ∀ i, ⟪siteRows φ x i,C+(a/2) • N⟫_ℝ = siteRhs φ x i) :
    ∀ i, power C (φ (Fin.last r) (x (Fin.last r))) N a (φ i (x i)) = 0 ∧
      fderiv ℝ (fun y => power C (φ (Fin.last r) (x (Fin.last r))) N a (φ i y)) (x i) = 0 := by
  intro i
  constructor
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [power]
    · exact (zero_power_iff _ _ _).mpr (h (.inl k))
  · let c := C + (a/2) • N
    have hD := (((hs i).hasFDerivAt.sub_const c).norm_sq.sub_const
      (‖φ (Fin.last r) (x (Fin.last r))-c‖^2)).fderiv
    dsimp only [power]
    rw [hD]
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.ext_iff.mpr
    intro v
    let b := (EuclideanSpace.basisFun (Fin δ) ℝ).toBasis
    have hk (k : Fin δ) : ⟪φ i (x i) - c, fderiv ℝ (φ i) (x i) (b k)⟫_ℝ = 0 := by
      have he := h (.inr (i,k))
      change ⟪fderiv ℝ (φ i) (x i) (b k),c⟫_ℝ = ⟪_,φ i (x i)⟫_ℝ at he
      rw [real_inner_comm,inner_sub_right]
      exact sub_eq_zero.mpr he.symm
    change (2:ℕ) • ⟪φ i (x i)-c,fderiv ℝ (φ i) (x i) v⟫_ℝ = 0
    rw [← b.sum_repr v,map_sum,inner_sum]
    simp [map_smul,real_inner_smul_right,hk]

theorem base_contact_pencil (φ : Fin (r + 1) → Site δ → Site d) (z : Parameters δ r)
    (C N : Site d) (hN : N ≠ 0) (hd : d = (r+1)*(δ+1))
    (hrank : Module.finrank ℝ (chordTangents φ z) = d-1)
    (hn : N ∈ (chordTangents φ z)ᗮ)
    (hs : ∀ i, ContDiffAt ℝ 2 (φ i) (z.1 i))
    (heq : ∀ i, ‖φ i (z.1 i)-C‖^2 = ‖φ (Fin.last r) (z.1 (Fin.last r))-C‖^2)
    (hperp : ∀ i v, ⟪fderiv ℝ (φ i) (z.1 i) v, C-φ i (z.1 i)⟫_ℝ = 0) :
    ∃ c ν : Tuple δ r → Site d, c z.1 = C ∧ ν z.1 = N ∧
      ContDiffAt ℝ 1 c z.1 ∧ ContDiffAt ℝ 1 ν z.1 ∧
      ∀ᶠ x in 𝓝 z.1, ν x ≠ 0 ∧ ∀ a i,
        power (c x) (φ (Fin.last r) (x (Fin.last r))) (ν x) a (φ i (x i)) = 0 ∧
        fderiv ℝ (fun y => power (c x) (φ (Fin.last r) (x (Fin.last r))) (ν x) a (φ i y))
          (x i) = 0 := by
  have hdim : d = Fintype.card (Rows δ r) + 1 := by
    simp [Rows,hd,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  obtain ⟨hu,hb⟩ := rows_smooth φ z.1 hs
  have hcard : Module.finrank ℝ (Site d) = Fintype.card (Rows δ r) + 1 := by simpa [Site] using hdim
  have hfull : Module.finrank ℝ (Submodule.span ℝ (range (siteRows φ z.1))) =
      Fintype.card (Rows δ r) := by rw [span_siteRows φ z,hrank]; omega
  have hn' (i) : ⟪siteRows φ z.1 i,N⟫_ℝ = 0 := by
    apply (Submodule.mem_orthogonal _ _).mp hn
    rw [← span_siteRows φ z]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hc (i) : ⟪siteRows φ z.1 i,C⟫_ℝ = siteRhs φ z.1 i := by
    rcases i with k | ⟨i,k⟩
    · exact (zero_power_iff _ _ _).mp (sub_eq_zero.mpr (heq _))
    · have he := hperp i ((EuclideanSpace.basisFun (Fin δ) ℝ) k)
      rw [inner_sub_right] at he
      exact sub_eq_zero.mp he
  obtain ⟨c,ν,hc₀,hn₀,hcs,hns,hh⟩ :=
    moving_pencil (siteRows φ) (siteRhs φ) z.1 C N hu hb hN hcard hfull hn' hc
  refine ⟨c,ν,hc₀,hn₀,hcs,hns,?_⟩
  have hdiff (i) : ∀ᶠ x : Tuple δ r in 𝓝 z.1, DifferentiableAt ℝ (φ i) (x i) := by
    have hφ := (hs i).eventually (by simp)
    have hp : ContinuousAt (fun x : Tuple δ r => x i) z.1 := (continuous_apply i).continuousAt
    filter_upwards [hp hφ] with x hx
    change ContDiffAt ℝ 2 (φ i) (x i) at hx
    exact hx.differentiableAt (by norm_num)
  filter_upwards [hh, eventually_all.mpr hdiff] with x hx hφ
  exact ⟨hx.1, fun a => vanishing_of_rows φ x (c x) (ν x) hφ a (hx.2 a)⟩

end Crossings.BasePencil
