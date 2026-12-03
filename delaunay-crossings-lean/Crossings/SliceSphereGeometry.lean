-- Axial geometry of the unit sphere in every ambient dimension at least two.
import Crossings.SliceWindowTheorem
import Crossings.EllipsoidAtlas
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section

namespace Crossings.SliceSphereGeometry

open Set Metric Crossings.Secant Crossings.RegularManifold Crossings.SliceWindowTheorem
open scoped Topology InnerProductSpace

variable {k : ℕ}

theorem surface_eq : Crossings.EllipsoidAtlas.surface (fun _:Fin (k+1) => (1:ℝ)) =
    sphere (0:Site (k+1)) 1 := by
  ext p
  simp only [Crossings.EllipsoidAtlas.surface, mem_ofPred_eq, div_one,mem_sphere,dist_zero_right]
  rw [← EuclideanSpace.real_norm_sq_eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg p]

def atlas (k : ℕ) : EmbeddedAtlas (Site k) (sphere (0:Site (k+1)) 1) (Fin (k+1)×Bool) :=
  surface_eq ▸ Crossings.EllipsoidAtlas.atlas (fun _ : Fin (k+1) => (1:ℝ)) (fun _ => zero_lt_one)

private def put (v : ℝ) : Site k →ᵃ[ℝ] Site (k+1) :=
  let G : Site k →ₗ[ℝ] Site (k+1) :=
    { toFun := fun p => WithLp.toLp 2 (Fin.cons 0 (fun i => p i))
      map_smul' := by intro c p; ext i; refine Fin.cases ?_ (fun _ => rfl) i; simp
      map_add' := by intro p q; ext i; refine Fin.cases ?_ (fun _ => rfl) i; simp }
  G.toAffineMap + AffineMap.const ℝ (Site k) (WithLp.toLp 2 (Fin.cons v (fun _ => 0)))

private theorem put_zero (v : ℝ) (p : Site k) : put v p 0 = v := by simp [put]
private theorem put_succ (v : ℝ) (p : Site k) (i : Fin k) : put v p i.succ = p i := by simp [put]
private theorem put_sq (v : ℝ) (p : Site k) : ‖put v p‖^2 = v^2+‖p‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,put_zero,put_succ]
private theorem put_back (p : Site (k+1)) : put (axis p) (transverse p)=p := by
  ext i
  exact Fin.cases (put_zero ..) (fun j => put_succ _ _ j) i

theorem fills (v : ℝ) (hv : v∈Ioo (-1:ℝ) 1) :
    (convexHull ℝ (sphere (0:Site ((k+1)+1)) 1)) ∩ {p | axis p=v} =
      convexHull ℝ {p∈sphere (0:Site ((k+1)+1)) 1 | axis p=v} := by
  let r := Real.sqrt (1-v^2)
  have hrs : r^2 = 1-v^2 := Real.sq_sqrt (by nlinarith [mul_pos (sub_pos.mpr hv.2) (sub_pos.mpr hv.1)])
  have hr : 0≤r := Real.sqrt_nonneg _
  have on (p:Site (k+1)) : put v p ∈ sphere 0 1 ↔ p ∈ sphere 0 r := by
    simp only [mem_sphere,dist_zero_right]
    constructor <;> intro eq <;> nlinarith [norm_nonneg p,norm_nonneg (put v p),put_sq v p]
  have inb (p:Site (k+1)) : put v p ∈ closedBall 0 1 ↔ p ∈ closedBall 0 r := by
    simp only [mem_closedBall,dist_zero_right]
    constructor <;> intro le
    · by_contra! bad
      nlinarith [mul_pos (sub_pos.mpr bad) (show 0<‖p‖+r by linarith),
        sq_le_sq' (show -1≤‖put v p‖ by linarith [norm_nonneg (put v p)]) le,put_sq v p]
    · by_contra! bad
      nlinarith [mul_pos (sub_pos.mpr bad) (show 0<‖put v p‖+1 by linarith),
        sq_le_sq' (show -r≤‖p‖ by linarith [norm_nonneg p]) le,put_sq v p]
  have setEq : {p∈sphere (0:Site ((k+1)+1)) 1 | axis p=v} =
      (put v) '' sphere (0:Site (k+1)) r := by
    ext p
    constructor
    · rintro ⟨hs,hv⟩
      have back : put v (transverse p)=p := hv ▸ put_back p
      exact ⟨transverse p,(on _).mp (by rw [back]; exact hs),back⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(on u).mpr hu,put_zero ..⟩
  rw [setEq,← (put v).image_convexHull, convexHull_sphere_eq_closedBall _ hr,
    convexHull_sphere_eq_closedBall _ (by norm_num : (0:ℝ)≤1)]
  ext p
  constructor
  · rintro ⟨hs,hv⟩
    have back : put v (transverse p)=p := hv ▸ put_back p
    exact ⟨transverse p,(inb _).mp (by rw [back]; exact hs),back⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(inb u).mpr hu,put_zero ..⟩

theorem submersion (p : sphere (0:Site ((k+1)+1)) 1) (hp : axis (p:Site ((k+1)+1)) ∈ Ioo (-1:ℝ) 1) :
    ∃ u∈tangent (sphere (0:Site ((k+1)+1)) 1) (p:Site ((k+1)+1)), axis u≠0 := by
  let unitaxes (_ : Fin ((k+1)+1)) := (1:ℝ)
  suffices h : ∀ w : Crossings.EllipsoidAtlas.surface unitaxes, axis (w:Site ((k+1)+1)) ∈ Ioo (-1:ℝ) 1 →
      ∃ u∈tangent (Crossings.EllipsoidAtlas.surface unitaxes) (w:Site ((k+1)+1)), axis u≠0 by
    rw [show Crossings.EllipsoidAtlas.surface unitaxes = _ from surface_eq] at h
    exact h p hp
  intro w hw
  obtain ⟨j,hj⟩ : ∃ j : Fin (k+1), w.val j.succ ≠ 0 := by
    by_contra! all
    have h := w.property
    change ∑ i, (w.val i/1)^2=1 at h
    simp only [Fin.sum_univ_succ,all,div_one,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero] at h
    have hl : -1<w.val 0 := hw.1
    have hr : w.val 0<1 := hw.2
    nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]
  let A := Crossings.EllipsoidAtlas.atlas unitaxes (fun _ => zero_lt_one)
  obtain ⟨b,mem⟩ : ∃ b : Bool, w ∈ (A.chart (j.succ,b)).target := by
    by_cases ha : 0<w.val j.succ
    · exact ⟨true,by change 0 < Crossings.EllipsoidAtlas.orientation true * w.val j.succ
                     simpa [Crossings.EllipsoidAtlas.orientation] using ha⟩
    · exact ⟨false,by change 0 < Crossings.EllipsoidAtlas.orientation false * w.val j.succ
                      simp [Crossings.EllipsoidAtlas.orientation]; exact lt_of_le_of_ne (le_of_not_gt ha) hj⟩
  let e := A.chart (j.succ,b)
  let z := e.symm w
  have src : z∈e.source := e.map_target mem
  let f := fun u => (e u:Site ((k+1)+1))
  let obs : Site (k+1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have near : (fun u => axis (f u)) =ᶠ[𝓝 z] obs := by
    filter_upwards [Crossings.EllipsoidAtlas.chart_eventuallyEq_graph (fun _ => zero_lt_one) j.succ b (u:=z) src] with u hu
    change (e u:Site ((k+1)+1)) 0 = u 0
    rw [show (e u:Site ((k+1)+1)) = _ from hu]
    simpa only [Fin.succ_succAbove_zero] using Crossings.EllipsoidAtlas.graph_other unitaxes j.succ b u 0
  have reg : DifferentiableAt ℝ f z :=
    ((A.smooth (j.succ,b)).contDiffAt (e.open_source.mem_nhds src)).differentiableAt (by norm_num)
  have parity : axis.comp (fderiv ℝ f z) = obs := by
    have hd := (axis.hasFDerivAt.comp z reg.hasFDerivAt).fderiv
    exact hd.symm.trans ((near.fderiv_eq).trans obs.fderiv)
  let v : Site (k+1) := PiLp.single 2 0 (1:ℝ)
  refine ⟨(fderiv ℝ f z) v,?_,?_⟩
  · have tang := Crossings.InterfaceChartTransport.tangent_at_coordinate A (j.succ,b) src
    change tangent _ (e z:Site ((k+1)+1)) = _ at tang
    rw [show e z=w from e.right_inv mem] at tang
    rw [tang]
    exact ⟨v,rfl⟩
  · have hl := DFunLike.congr_fun parity v
    change axis ((fderiv ℝ f z) v) = obs v at hl
    rw [hl]
    change v 0 ≠ 0
    simp [v]

end Crossings.SliceSphereGeometry
