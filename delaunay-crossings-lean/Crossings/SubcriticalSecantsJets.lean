-- Normalized centres and independent variations of the sphere and hyperplane constraints.
import Crossings.SubcriticalSecants

noncomputable section

namespace Crossings.SubcriticalSecantsJets

open Set Filter
open scoped InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def projected (ν c : E) := c-⟪ν,c⟫_ℝ • ν

theorem projected_orthogonal {ν : E} (unit : ‖ν‖ = 1) (c : E) : ⟪ν,projected ν c⟫_ℝ=0 := by
  simp [projected,inner_sub_right,real_inner_smul_right,unit]

theorem distance_shift {ν p : E} (unit : ‖ν‖=1) (c : E) {h : ℝ} (hp : ⟪ν,p⟫_ℝ=h) :
    ‖p-projected ν c‖^2 - ‖p-c‖^2 = 2*h*⟪ν,c⟫_ℝ - ⟪ν,c⟫_ℝ^2 := by
  have hdiff : p-projected ν c = (p-c)+⟪ν,c⟫_ℝ • ν := by simp [projected]; abel
  rw [hdiff,norm_add_sq_real,real_inner_smul_right,inner_sub_left,
    real_inner_comm ν p,real_inner_comm ν c,hp,norm_smul,Real.norm_eq_abs,unit,mul_one,sq_abs]
  ring

theorem tangent_preserved {ν v : E} (hv : ⟪ν,v⟫_ℝ=0) (c p : E) :
    ⟪p-projected ν c,v⟫_ℝ = ⟪p-c,v⟫_ℝ := by
  simp [projected,inner_sub_left,real_inner_smul_left,hv]

theorem radial_independent {p q c ν : E} (unit : ‖ν‖=1) (distinct : p ≠ q)
    (plane : ⟪ν,p⟫_ℝ=⟪ν,q⟫_ℝ) (sphere : ‖p-c‖=‖q-c‖) :
    LinearIndependent ℝ ![p-c,ν] := by
  rw [linearIndependent_fin2]
  change ν ≠ 0 ∧ ∀ a : ℝ, a • ν ≠ p-c
  refine ⟨fun h => by simp [h] at unit,?_⟩
  intro a he
  have perp : ⟪q-p,p-c⟫_ℝ=0 := by
    rw [← he,real_inner_smul_right,real_inner_comm ν (q-p),inner_sub_right,plane]
    ring
  have sum : (q-p)+(p-c)=q-c := by abel
  have hh := congrArg (fun t : ℝ => t^2) sphere
  rw [← sum,norm_add_sq_real,perp] at hh
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr distinct.symm)
  nlinarith

theorem normalized_incidence {ν c : E} {h R : ℝ} {S : Set E} (T : E → Set E)
    (unit : ‖ν‖=1) (two : S.Nontrivial) (plane : ∀ p ∈ S, ⟪ν,p⟫_ℝ=h)
    (sphere : ∀ p ∈ S, ‖p-c‖=R)
    (tang : ∀ p ∈ S, ∀ v ∈ T p, ⟪ν,v⟫_ℝ=0 ∧ ⟪p-c,v⟫_ℝ=0) :
    ∃ R' > (0:ℝ), ⟪ν,projected ν c⟫_ℝ=0 ∧ ∀ p ∈ S, ‖p-projected ν c‖=R' ∧
      (∀ v ∈ T p, ⟪p-projected ν c,v⟫_ℝ=0) ∧ LinearIndependent ℝ ![p-projected ν c,ν] := by
  obtain ⟨b,hb⟩ := two.nonempty
  have equi (p) (hp : p ∈ S) : ‖p-projected ν c‖ = ‖b-projected ν c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h₁ := distance_shift unit c (plane p hp)
    have h₂ := distance_shift unit c (plane b hb)
    rw [sphere p hp] at h₁
    rw [sphere b hb] at h₂
    linarith
  have ind (p) (hp : p ∈ S) : LinearIndependent ℝ ![p-projected ν c,ν] := by
    obtain ⟨q,hq,hqp⟩ := two.exists_ne p
    exact radial_independent unit hqp.symm ((plane p hp).trans (plane q hq).symm)
      ((equi p hp).trans (equi q hq).symm)
  have hnon := (ind b hb).ne_zero (0 : Fin 2)
  refine ⟨_,norm_pos_iff.mpr hnon,projected_orthogonal unit c,fun p hp =>
    ⟨equi p hp,fun v hv => ?_,ind p hp⟩⟩
  exact (tangent_preserved (tang p hp v hv).1 c p).trans (tang p hp v hv).2

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem local_right_inverse {ν : E} (unit : ‖ν‖=1) (F : D → E) {x : D} (c : E)
    (smooth : ContDiffAt ℝ ∞ F x) (ind : LinearIndependent ℝ ![F x-c,ν])
    (a b : D → ℝ) (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ∃ Y : D → E, ContDiffAt ℝ ∞ Y x ∧
      ∀ᶠ z in 𝓝 x, 2*⟪F z-c,Y z⟫_ℝ=a z ∧ ⟪ν,Y z⟫_ℝ=b z := by
  let v z := F z-c
  let P z := projected ν (v z)
  have hsV : ContDiffAt ℝ ∞ v x := smooth.sub contDiffAt_const
  have hs : ContDiffAt ℝ ∞ P x := by
    dsimp [P,projected]; exact hsV.sub (((contDiffAt_const.inner ℝ hsV)).smul contDiffAt_const)
  have hP : P x ≠ 0 := by
    rw [linearIndependent_fin2] at ind
    change ν ≠ 0 ∧ ∀ t : ℝ, t • ν ≠ F x-c at ind
    intro h
    exact ind.2 _ ((sub_eq_zero.mp h).symm)
  have hi : ⟪P x,P x⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hP).ne'
  let coeff z := (a z/2-b z*⟪ν,v z⟫_ℝ)/⟪P z,P z⟫_ℝ
  have hcoeff : ContDiffAt ℝ ∞ coeff x := ((ha.div_const 2).sub
    (hb.mul (contDiffAt_const.inner ℝ hsV))).div (hs.inner ℝ hs) hi
  refine ⟨fun z => coeff z • P z + b z • ν,(hcoeff.smul hs).add (hb.smul contDiffAt_const),?_⟩
  filter_upwards [(hs.inner ℝ hs).continuousAt.eventually_ne hi] with z hne
  have hperp : ⟪ν,P z⟫_ℝ = 0 := projected_orthogonal unit _
  have hid : ⟪v z,P z⟫_ℝ=⟪P z,P z⟫_ℝ := by
    calc
      _ = ⟪v z,P z⟫_ℝ - ⟪ν,v z⟫_ℝ*⟪ν,P z⟫_ℝ := by rw [hperp]; ring
      _ = _ := by rw [← real_inner_smul_left,← inner_sub_left]; rfl
  have hunit : ⟪ν,ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,unit]; norm_num
  change 2*⟪v z,coeff z • P z+b z • ν⟫_ℝ = a z ∧ ⟪ν,coeff z • P z+b z • ν⟫_ℝ=b z
  constructor
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hid,real_inner_comm ν (v z)]
    dsimp only [coeff]
    field_simp
    ring
  · simp only [inner_add_right,real_inner_smul_right,hperp,hunit,mul_zero,zero_add,mul_one]

theorem constraint_derivatives (p c ν Y : E) (R h : ℝ) :
    HasDerivAt (fun t : ℝ => ‖p+t • Y-c‖^2-R^2) (2*⟪p-c,Y⟫_ℝ) 0 ∧
    HasDerivAt (fun t : ℝ => ⟪ν,p+t • Y⟫_ℝ-h) ⟪ν,Y⟫_ℝ 0 := by
  have hv : HasDerivAt (fun t : ℝ => p+t • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const Y).const_add p
  refine ⟨?_,?_⟩
  · simpa using ((hv.sub_const c).norm_sq.sub_const (R^2))
  · simpa using (((hasDerivAt_const (0:ℝ) ν).inner ℝ hv).sub_const h)

theorem prescribe_constraint_jets {ν : E} (unit : ‖ν‖=1) (F : D → E) {x : D} (c : E)
    (smooth : ContDiffAt ℝ ∞ F x) (ind : LinearIndependent ℝ ![F x-c,ν])
    (R h : ℝ) (a b : D → ℝ) (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ∃ Y : D → E, ContDiffAt ℝ ∞ Y x ∧ ∀ k : ℕ,
      iteratedFDeriv ℝ k (fun z => deriv (fun t : ℝ => ‖F z+t • Y z-c‖^2-R^2) 0) x =
        iteratedFDeriv ℝ k a x ∧
      iteratedFDeriv ℝ k (fun z => deriv (fun t : ℝ => ⟪ν,F z+t • Y z⟫_ℝ-h) 0) x =
        iteratedFDeriv ℝ k b x := by
  obtain ⟨Y,hs,he⟩ := local_right_inverse unit F c smooth ind a b ha hb
  have he₁ : (fun z => deriv (fun t : ℝ => ‖F z+t • Y z-c‖^2-R^2) 0) =ᶠ[𝓝 x] a :=
    he.mono fun z hz => ((constraint_derivatives (F z) c ν (Y z) R h).1.deriv).trans hz.1
  have he₂ : (fun z => deriv (fun t : ℝ => ⟪ν,F z+t • Y z⟫_ℝ-h) 0) =ᶠ[𝓝 x] b :=
    he.mono fun z hz => ((constraint_derivatives (F z) c ν (Y z) R h).2.deriv).trans hz.2
  exact ⟨Y,hs,fun k => ⟨(he₁.iteratedFDeriv ℝ k).eq_of_nhds,
    (he₂.iteratedFDeriv ℝ k).eq_of_nhds⟩⟩

theorem prescribe_sphere_jets (F : D → E) {x : D} (c : E) (distinct : F x ≠ c)
    (smooth : ContDiffAt ℝ ∞ F x) (R : ℝ) (a : D → ℝ) (ha : ContDiffAt ℝ ∞ a x) :
    ∃ Y : D → E, ContDiffAt ℝ ∞ Y x ∧ ∀ k : ℕ,
      iteratedFDeriv ℝ k (fun z => deriv (fun t : ℝ => ‖F z+t • Y z-c‖^2-R^2) 0) x =
        iteratedFDeriv ℝ k a x := by
  let v z := F z-c
  have hv : ContDiffAt ℝ ∞ v x := smooth.sub contDiffAt_const
  have hi : ⟪v x,v x⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr (sub_ne_zero.mpr distinct)).ne'
  let Y z := (a z/(2*⟪v z,v z⟫_ℝ)) • v z
  have hs : ContDiffAt ℝ ∞ Y x := (ha.div (contDiffAt_const.mul (hv.inner ℝ hv))
    (mul_ne_zero (by norm_num) hi)).smul hv
  have he : (fun z => deriv (fun t : ℝ => ‖F z+t • Y z-c‖^2-R^2) 0) =ᶠ[𝓝 x] a := by
    filter_upwards [(hv.inner ℝ hv).continuousAt.eventually_ne hi] with z hn
    rw [(constraint_derivatives (F z) c 0 (Y z) R 0).1.deriv]
    change 2*⟪v z,(a z/(2*⟪v z,v z⟫_ℝ)) • v z⟫_ℝ = a z
    rw [real_inner_smul_right]
    field_simp
  exact ⟨Y,hs,fun k => (he.iteratedFDeriv ℝ k).eq_of_nhds⟩

end Crossings.SubcriticalSecantsJets
