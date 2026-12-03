-- A global embedded atlas for all moving-contact profiles, including their equators.
import Crossings.MovingProfileRadial
import Crossings.SliceSphereGeometry

noncomputable section
namespace Crossings.MovingProfileAtlas
open Real Set Metric Topology Secant RegularManifold MovingProfileGeometry MovingProfilePower
open scoped ContDiff
variable {δ : ℕ} {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
set_option maxHeartbeats 700000
abbrev baseSphere (δ : ℕ) := sphere (0:Site (δ+1)) 1

def tail (p : Site (δ+1)) : Site δ := WithLp.toLp 2 (fun i => p i.succ)
def cons (x : ℝ) (z : Site δ) : Site (δ+1) := WithLp.toLp 2 (Fin.cons x (fun i => z i))

theorem tail_cons (x : ℝ) (u : Site δ) : tail (cons x u)=u := by ext i; rfl
theorem head_cons (x : ℝ) (u : Site δ) : cons x u 0=x := rfl
theorem cons_tail (p : Site (δ+1)) : cons (p 0) (tail p)=p := by
  ext i; exact Fin.cases rfl (fun _ => rfl) i

theorem split_sq (p : Site (δ+1)) : ‖p‖^2=(p 0)^2+‖tail p‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  rfl

theorem tail_smooth : ContDiff ℝ ∞ (tail (δ:=δ)) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (EuclideanSpace.proj (𝕜:=ℝ) i.succ).contDiff

theorem cons_smooth : ContDiff ℝ ∞ (fun p : ℝ×Site δ => cons p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_fst
  · exact (EuclideanSpace.proj (𝕜:=ℝ) j).contDiff.comp contDiff_snd

def fwd (k : ℝ) (P : Site δ →L[ℝ] Z) (p : Site (δ+1)) : Space (Site δ) Z :=
  site P (p 0) (lift k (tail p))

def back (k : ℝ) (y : Space (Site δ) Z) : Site (δ+1) :=
  cons y.ofLp.1 (unlift k ((1/2:ℝ) • y.ofLp.2.ofLp.1))

theorem back_site (k : ℝ) (P : Site δ →L[ℝ] Z) (x : ℝ) (u : Site δ) :
    back k (site P x u)=cons x (unlift k u) := by
  change cons x (unlift k ((1/2:ℝ) • ((2:ℝ) • u)))=_
  rw [smul_smul]; norm_num

theorem back_fwd (k : ℝ) (hk : 0≤k) (P : Site δ →L[ℝ] Z) (p : Site (δ+1)) :
    back k (fwd k P p)=p := by rw [fwd,back_site,unlift_lift hk,cons_tail]

theorem fwd_smooth (k : ℝ) (hk : 0≤k) (P : Site δ →L[ℝ] Z) : ContDiff ℝ ∞ (fwd k P) := by
  let g := fun p : Site (δ+1) => lift k (tail p)
  have hg : ContDiff ℝ ∞ g := (lift_smooth hk).comp tail_smooth
  let a := fun p : Site (δ+1) => p 0
  have ha : ContDiff ℝ ∞ a := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (δ+1))).contDiff
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (Site δ) Z).symm
  let K := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (Site δ×Z))).symm
  exact K.contDiff.comp (ha.prodMk (L.contDiff.comp (((contDiff_const (c:=(2:ℝ))).smul hg).prodMk
    (ha.smul (P.contDiff.comp hg)))))

theorem back_smooth (k : ℝ) (hk : 0≤k) : ContDiff ℝ ∞ (back (δ:=δ) (Z:=Z) k) := by
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ (Site δ) Z
  let K := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (Site δ×Z))
  let x (y : Space (Site δ) Z) := (K y).1
  let u (y : Space (Site δ) Z) := (L (K y).2).1
  have hx : ContDiff ℝ ∞ x := contDiff_fst.comp K.contDiff
  have mid : ContDiff ℝ ∞ (fun y : Space (Site δ) Z => (K y).2) := contDiff_snd.comp K.contDiff
  have hu : ContDiff ℝ ∞ u := contDiff_fst.comp (L.contDiff.comp mid)
  have hv : ContDiff ℝ ∞ (fun y => (1/2:ℝ) • u y) := (contDiff_const (c:=(1/2:ℝ))).smul hu
  exact cons_smooth.comp (hx.prodMk ((unlift_smooth hk).comp hv))

theorem image_eq (k : ℝ) (hk : 0≤k) (P : Site δ →L[ℝ] Z) :
    fwd k P '' baseSphere δ = surface k P := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    have h := mem_sphere_zero_iff_norm.mp hp
    let u := lift k (tail p)
    refine ⟨p 0,u,?_,rfl⟩
    have hu := norm_unlift_sq hk u
    have sub : unlift k u=tail p := unlift_lift hk _
    rw [sub] at hu
    have hs := split_sq p
    rw [h] at hs
    unfold level
    linarith
  · rintro ⟨x,u,e,rfl⟩
    refine ⟨cons x (unlift k u),?_,?_⟩
    · apply mem_sphere_zero_iff_norm.mpr
      have hs := split_sq (cons x (unlift k u))
      rw [head_cons,tail_cons,norm_unlift_sq hk] at hs
      unfold level at e
      nlinarith [norm_nonneg (cons x (unlift k u))]
    · rw [fwd,head_cons,tail_cons,lift_unlift hk]

theorem compact (k : ℝ) (hk : 0≤k) (P : Site δ →L[ℝ] Z) : IsCompact (surface k P) := by
  rw [← image_eq k hk P]
  exact (isCompact_sphere _ _).image (fwd_smooth k hk P).continuous

private theorem back_mem (k : ℝ) (hk : 0≤k) (P : Site δ →L[ℝ] Z) {y : Space (Site δ) Z}
    (hy : y∈surface k P) : back k y∈baseSphere δ := by
  rw [← image_eq k hk P] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rwa [back_fwd k hk]

private theorem fwd_back (k : ℝ) (hk : 0≤k) (P : Site δ →L[ℝ] Z) {y : Space (Site δ) Z}
    (hy : y∈surface k P) : fwd k P (back k y)=y := by
  rw [← image_eq k hk P] at hy
  obtain ⟨x,_,rfl⟩ := hy
  rw [back_fwd k hk]

def sphereHomeomorph (k : ℝ) (hk : 0≤k) (P : Site δ →L[ℝ] Z) :
    baseSphere δ ≃ₜ surface k P where
  toFun x := ⟨fwd k P x, image_eq k hk P ▸ mem_image_of_mem (fwd k P) x.property⟩
  invFun y := ⟨back k y, back_mem k hk P y.property⟩
  left_inv _x := Subtype.ext (back_fwd k hk P _)
  right_inv y := Subtype.ext (fwd_back k hk P y.property)
  continuous_toFun := ((fwd_smooth k hk P).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((back_smooth (Z:=Z) (δ:=δ) k hk).continuous.comp continuous_subtype_val).subtype_mk _

def chart (k : ℝ) (hk : 0≤k) (P : Site δ →L[ℝ] Z) (j : Fin (δ+1)×Bool) :=
  ((SliceSphereGeometry.atlas δ).chart j).trans (sphereHomeomorph k hk P).toOpenPartialHomeomorph

def atlas (k : ℝ) (hk : 0≤k) (P : Site δ →L[ℝ] Z) :
    EmbeddedAtlas (Site δ) (surface k P) (Fin (δ+1)×Bool) where
  chart := chart k hk P
  cover y := by
    obtain ⟨i,hi⟩ := (SliceSphereGeometry.atlas δ).cover ((sphereHomeomorph k hk P).symm y)
    exact ⟨i,Set.mem_univ _,hi⟩
  smooth i u hu := by
    let e := (SliceSphereGeometry.atlas δ).chart i
    have base := ((SliceSphereGeometry.atlas δ).smooth i u hu.1).contDiffAt
      (e.open_source.mem_nhds hu.1)
    exact (((fwd_smooth k hk P).of_le (by simp : (2:WithTop ℕ∞)≤∞)).contDiffAt.comp u base).contDiffWithinAt
  immersion i u hu := by
    let a := fun w => (((SliceSphereGeometry.atlas δ).chart i w : baseSphere δ) : Site (δ+1))
    let b := fun w => (chart k hk P i w : Space (Site δ) Z)
    have da := ((SliceSphereGeometry.atlas δ).smooth i u hu.1).contDiffAt
      (((SliceSphereGeometry.atlas δ).chart i).open_source.mem_nhds hu.1)
    have db : DifferentiableAt ℝ b u := ((fwd_smooth k hk P).contDiffAt.differentiableAt (by simp)).comp u
      (da.differentiableAt (by norm_num))
    have eq : back (Z:=Z) k ∘ b=a := funext (fun _ => back_fwd k hk P _)
    have chain := fderiv_comp u ((back_smooth (Z:=Z) (δ:=δ) k hk).contDiffAt.differentiableAt (by simp)) db
    rw [eq] at chain
    have inj := (SliceSphereGeometry.atlas δ).immersion i u hu.1
    change Function.Injective (fderiv ℝ a u) at inj
    intro x y equal
    apply inj
    rw [chain]
    exact congrArg (fderiv ℝ (back (Z:=Z) k) (b u)) equal

end Crossings.MovingProfileAtlas
