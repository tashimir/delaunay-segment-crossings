-- Coordinate charts on the surface with a change of contacts.
import Crossings.MovingProfileAtlas
import Crossings.MovingProfileCoordinates
import Crossings.SoCG.EXP

noncomputable section
open Set Crossings.RegularManifold Crossings.Secant
open scoped ContDiff
namespace Crossings.SoCG.InterfaceGraphAtlas

section Transport
variable {D E F J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Set E} {f : E → F} {g : F → E}

def imageHomeo (hf : Continuous f) (hg : Continuous g) (left : Function.LeftInverse g f) :
    S ≃ₜ (f '' S) := (left.isEmbedding hg hf).homeomorphImage S

def transport (A : EmbeddedAtlas D S J) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (left : Function.LeftInverse g f) : EmbeddedAtlas D (f '' S) J := by
  let h := imageHomeo (S:=S) hf.continuous hg.continuous left
  let e (j : J) := (A.chart j).trans h.toOpenPartialHomeomorph
  refine { chart := e, cover := ?_, smooth := ?_, immersion := ?_ }
  · intro q
    obtain ⟨j,hj⟩ := A.cover (h.symm q)
    exact ⟨j, mem_univ _, hj⟩
  · intro j x hx
    let a := fun y => (A.chart j y : E)
    have da := (A.smooth j x hx.1).contDiffAt ((A.chart j).open_source.mem_nhds hx.1)
    exact (hf.contDiffAt.comp x da).contDiffWithinAt
  · intro j x hx
    let a := fun y => (A.chart j y : E)
    have da : DifferentiableAt ℝ a x := ((A.smooth j x hx.1).contDiffAt
      ((A.chart j).open_source.mem_nhds hx.1)).differentiableAt (by norm_num)
    have db := (hf.differentiable (by norm_num) (a x)).comp x da
    have chain := fderiv_comp x (hg.differentiable (by norm_num) (f (a x))) db
    have eq : g ∘ (f ∘ a) = a := funext fun y => left (a y)
    rw [eq] at chain
    intro u v huv
    apply A.immersion j x hx.1
    change fderiv ℝ a x u = fderiv ℝ a x v
    rw [chain]
    exact congrArg (fderiv ℝ g (f (a x))) huv
end Transport

open MovingProfileGeometry MovingProfileCoordinates
abbrev U (m : ℕ) := Site (m+1)
abbrev Base (m : ℕ) := Space (U m) (U m)
abbrev Target (m : ℕ) := WithLp 2 (Base m × ℝ)
def G {m : ℕ} (z : Base m) : Target m :=
  let u := param (U m) (U m) z
  WithLp.toLp 2 (z, u 0 * ‖u‖ ^ 2)
def source (m : ℕ) := surface 0 (ContinuousLinearMap.id ℝ (U m))

theorem G_smooth (m : ℕ) : ContDiff ℝ 2 (G (m:=m)) := by
  let P := param (U m) (U m)
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (Base m) ℝ).symm
  exact L.contDiff.comp (contDiff_id.prodMk (((EuclideanSpace.proj (𝕜:=ℝ)
    (0 : Fin (m+1))).contDiff.comp P.contDiff).mul (P.contDiff.norm_sq ℝ)))

def atlas (m : ℕ) : EmbeddedAtlas (U m) (G '' source m) (Fin ((m+1)+1) × Bool) := by
  let g := (ContinuousLinearMap.fst ℝ (Base m) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Base m) ℝ).toContinuousLinearMap
  exact transport (MovingProfileAtlas.atlas 0 le_rfl (ContinuousLinearMap.id ℝ (U m)))
    (G_smooth m) g.contDiff (fun _ => rfl)

theorem ambient_dimension (m : ℕ) : Module.finrank ℝ (Target m) = 2*((m+1)+1) := by
  unfold Target
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]
  unfold Base U
  rw [Crossings.SoCG.EXP.finrank_space]
  simp
  omega

def coordinates (m : ℕ) : Target m ≃ₗᵢ[ℝ] Site (2*((m+1)+1)) :=
  ((stdOrthonormalBasis ℝ (Target m)).reindex (finCongr (ambient_dimension m))).repr

def atlasEuclidean (m : ℕ) : EmbeddedAtlas (U m) (coordinates m '' (G '' source m))
    (Fin ((m+1)+1) × Bool) :=
  transport (atlas m) (coordinates m).toContinuousLinearEquiv.contDiff
    (coordinates m).symm.toContinuousLinearEquiv.contDiff (coordinates m).left_inv

end Crossings.SoCG.InterfaceGraphAtlas
