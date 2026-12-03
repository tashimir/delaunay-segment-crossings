-- Signed witness patches in the coordinates of an embedded chart.
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

namespace Crossings.ChartWitness

open Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem uniform_remainder {φ : E → F} {U K : Set E} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (hK : IsCompact K) (hKU : K ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0:ℝ), ∀ x ∈ K, ∀ y ∈ closedBall x r,
      y ∈ U ∧ ‖φ y - φ x - fderiv ℝ φ x (y-x)‖ ≤ η * ‖y-x‖ := by
  obtain ⟨a,ha,hin⟩ := hK.exists_cthickening_subset_open hU hKU
  let K' := cthickening a K
  have hK' : IsCompact K' := hK.cthickening
  have hD := (hφ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hin
  obtain ⟨b,hb,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK'.uniformContinuousOn_of_continuous hD) η hη
  let r := min a (b/2)
  have hr : 0 < r := lt_min ha (half_pos hb)
  refine ⟨r, hr, ?_⟩
  intro x hx y hy
  have hsub : closedBall x r ⊆ K' :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (closedBall_subset_cthickening hx a)
  have hxr := mem_closedBall_self (x:=x) hr.le
  refine ⟨hin (hsub hy), (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le' ?_ ?_ hxr hy⟩
  · intro z hz
    exact (hφ.contDiffAt (hU.mem_nhds (hin (hsub hz)))).differentiableAt one_ne_zero
  · intro z hz
    rw [← dist_eq_norm]
    exact (hclose z (hsub hz) x (hsub hxr) (lt_of_le_of_lt (mem_closedBall.mp hz)
      ((min_le_right _ _).trans_lt (half_lt_self hb)))).le

theorem shifted_patch {φ : E → F} {U K : Set E} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (hK : IsCompact K) (hKU : K ⊆ U) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ α > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ z ∈ K, ∀ v : E, ‖v‖ ≤ D →
      ∀ t ∈ Ioc (0:ℝ) t₀, ∀ y ∈ closedBall (z+t • v) (α*t),
        y ∈ U ∧ ‖φ y - (φ z + t • fderiv ℝ φ z v)‖ ≤ ε*t := by
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn ((hφ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)).isBounded.exists_norm_le
  let B := max 1 M
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hnorm (z : E) (hz : z ∈ K) : ‖fderiv ℝ φ z‖ ≤ B :=
    (hM _ ⟨z,hz,rfl⟩).trans (le_max_right _ _)
  let α := min 1 (ε / (2*B))
  have hα : 0 < α := lt_min zero_lt_one (by positivity)
  let η := ε / (2*(D+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨r,hr,hrem⟩ := uniform_remainder hU hφ hK hKU hη
  refine ⟨α,hα,r/(D+1),by positivity,?_⟩
  intro z hz v hv t ht y hy
  have hdt := (le_div_iff₀ (by linarith : 0 < D+1)).mp ht.2
  have hp := mem_closedBall.mp hy
  have hshift : dist (z+t • v) z ≤ t*D := by
    simpa [dist_eq_norm, norm_smul, abs_of_pos ht.1] using mul_le_mul_of_nonneg_left hv ht.1.le
  have hlen : dist y z ≤ (D+1)*t := calc
    _ ≤ dist y (z+t • v) + dist (z+t • v) z := dist_triangle _ _ _
    _ ≤ α*t + t*D := add_le_add hp hshift
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (show α ≤ 1 from min_le_left _ _) ht.1.le]
  have hball : y ∈ closedBall z r := mem_closedBall.mpr (hlen.trans (by linarith))
  obtain ⟨hyU, he⟩ := hrem z hz y hball
  have halpha : B*α ≤ ε/2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*B)).mp (show α ≤ ε/(2*B) from min_le_right _ _)
    linarith
  have heta : η*(D+1) = ε/2 := by dsimp [η]; field_simp
  let L := fderiv ℝ φ z
  have hlin : L (y-(z+t • v)) = L (y-z) - t • L v := by
    rw [show y-(z+t • v) = (y-z)-t • v by abel, map_sub, map_smul]
  refine ⟨hyU, ?_⟩
  calc
    _ = ‖(φ y - φ z - L (y-z)) + L (y-(z+t • v))‖ := by rw [hlin]; congr 1; dsimp [L]; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ η*‖y-z‖ + B*‖y-(z+t • v)‖ :=
      add_le_add he ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hnorm z hz) (norm_nonneg _)))
    _ ≤ η*((D+1)*t) + B*(α*t) := by
      simp only [← dist_eq_norm]
      exact add_le_add (mul_le_mul_of_nonneg_left hlen hη.le) (mul_le_mul_of_nonneg_left hp hB.le)
    _ ≤ ε*t := by
      rw [← mul_assoc, ← mul_assoc, heta]
      linarith [mul_le_mul_of_nonneg_right halpha ht.1.le]

theorem graph_shifted_patch {φ : E → F} {U K : Set E} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (π : F →L[ℝ] E) (k : E) (hπ : ∀ z ∈ U, π (φ z) = z+k)
    (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ α > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ z ∈ K, ∀ e ∈ (fderiv ℝ φ z).range, ‖e‖ = 1 →
      ∀ t ∈ Ioc (0:ℝ) t₀, ∀ y ∈ closedBall (z+t • π e) (α*t),
        y ∈ U ∧ ‖φ y - (φ z+t • e)‖ ≤ ε*t := by
  obtain ⟨α,hα,r,hr,h⟩ := shifted_patch hU hφ hK hKU (norm_nonneg π) hε
  refine ⟨α,hα,r,hr,?_⟩
  rintro z hz _ ⟨v,rfl⟩ he t ht y hy
  have hd := (hφ.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt one_ne_zero
  have hid := (π.hasFDerivAt.comp z hd.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.mono (hU.mem_nhds (hKU hz)) (fun x hx => (hπ x hx).symm))
  have h' := (hasFDerivAt_id (𝕜:=ℝ) z).add_const k
  have hmap := congrArg (fun f : E →L[ℝ] E => f v) (hid.unique h')
  change π (fderiv ℝ φ z v) = v at hmap
  change y ∈ closedBall (z + t • π (fderiv ℝ φ z v)) (α*t) at hy
  change ‖fderiv ℝ φ z v‖ = 1 at he
  rw [hmap] at hy
  have hv : ‖v‖ ≤ ‖π‖ := by
    simpa [hmap, he] using π.le_opNorm (fderiv ℝ φ z v)
  exact h z hz v hv t ht y hy

theorem bounded_tangent_lift {φ : E → F} {K : Set E} (hK : IsCompact K)
    (hD : ContinuousOn (fderiv ℝ φ) K)
    (hinj : ∀ x ∈ K, Function.Injective (fderiv ℝ φ x)) :
    ∃ D > (0:ℝ), ∀ x ∈ K, ∀ e ∈ (fderiv ℝ φ x).range, ‖e‖ = 1 →
      ∃ v, fderiv ℝ φ x v = e ∧ ‖v‖ ≤ D := by
  let S := K ×ˢ sphere (0:E) 1
  let g := fun p : E × E => ‖fderiv ℝ φ p.1 p.2‖
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hg : ContinuousOn g S :=
    ((hD.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply continuous_snd.continuousOn).norm
  by_cases h : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn h hg
    have hpos : 0 < g p := norm_pos_iff.mpr (fun hz => by
      have hzero : p.2 = 0 := hinj p.1 hp.1 (hz.trans (map_zero _).symm)
      have hv := mem_sphere_zero_iff_norm.mp hp.2
      simp [hzero] at hv)
    refine ⟨(g p)⁻¹, inv_pos.mpr hpos, ?_⟩
    rintro x hx _ ⟨v,rfl⟩ he
    change ‖fderiv ℝ φ x v‖ = 1 at he
    have hv : v ≠ 0 := by rintro rfl; simp at he
    let u := ‖v‖⁻¹ • v
    have hn : ‖u‖ = 1 := by simp [u,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hle := hmin (show (x,u) ∈ S from ⟨hx,mem_sphere_zero_iff_norm.mpr hn⟩)
    change g p ≤ ‖fderiv ℝ φ x u‖ at hle
    simp [u,norm_smul,he] at hle
    exact ⟨v,rfl,(le_inv_comm₀ (norm_pos_iff.mpr hv) hpos).mpr hle⟩
  · refine ⟨1,one_pos,?_⟩
    rintro x hx _ ⟨v,rfl⟩ he
    change ‖fderiv ℝ φ x v‖ = 1 at he
    have hv : v ≠ 0 := by rintro rfl; simp at he
    exfalso
    apply h
    refine ⟨(x,‖v‖⁻¹ • v),hx,mem_sphere_zero_iff_norm.mpr ?_⟩
    simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem intrinsic_shifted_patch {φ : E → F} {U K : Set E} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hinj : ∀ x ∈ K, Function.Injective (fderiv ℝ φ x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ z ∈ K, ∀ e ∈ (fderiv ℝ φ z).range, ‖e‖ = 1 →
      ∃ v, fderiv ℝ φ z v = e ∧ ∀ t ∈ Ioc (0:ℝ) t₀, ∀ y ∈ closedBall (z+t • v) (α*t),
        y ∈ U ∧ ‖φ y - (φ z+t • e)‖ ≤ ε*t := by
  obtain ⟨D,hD,hv⟩ := bounded_tangent_lift hK ((hφ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU) hinj
  obtain ⟨α,hα,t₀,ht₀,hp⟩ := shifted_patch hU hφ hK hKU hD.le hε
  refine ⟨α,hα,t₀,ht₀,?_⟩
  intro z hz e he hn
  obtain ⟨v,rfl,hle⟩ := hv z hz e he hn
  exact ⟨v,rfl,hp z hz v hle⟩

end Crossings.ChartWitness
