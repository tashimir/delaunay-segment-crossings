-- Ambient Hausdorff mass of the sphere and of each nonempty equatorial belt.
import Crossings.SliceSphereGeometry

noncomputable section

namespace Crossings.SliceSphereMass

open Set Metric MeasureTheory Crossings.ChartMass Crossings.Secant
open scoped ENNReal Topology

private theorem sphere_charts (k : ℕ) :
    ∃ c : (S : sphere (0:Site (k+1)) 1) → PatchChart (Site k) (sphere (0:Site (k+1)) 1),
      ∀ p, p∈(c p).parametrization.target := by
  let a := Crossings.SliceSphereGeometry.atlas k
  apply embedded_chart_cover
  intro p
  obtain ⟨i,hi⟩ := a.cover p
  have src := (a.chart i).map_target hi
  exact ⟨a.chart i,hi,((a.smooth i).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
    ((a.chart i).open_source.mem_nhds src),a.immersion i _ src⟩

theorem total (k : ℕ) :
    0 < (μH[(k:ℝ)] : Measure (Site (k+1))) (sphere 0 1) ∧
      (μH[(k:ℝ)] : Measure (Site (k+1))) (sphere 0 1) < ∞ := by
  let S := sphere (0:Site (k+1)) 1
  let : Nonempty S := (NormedSpace.sphere_nonempty (E:=Site (k+1))).mpr (by norm_num : (0:ℝ) ≤ 1) |>.to_subtype
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨c,cover⟩ := sphere_charts k
  obtain ⟨pos,fin⟩ := total_mass_pos_finite c (fun p => ⟨p,cover p⟩)
  have id : (μH[(k:ℝ)] : Measure (Site (k+1))) S = (μH[(k:ℝ)] : Measure S) univ := by
    simpa only [image_univ,Subtype.range_coe] using subtype_patch_mass S k univ
  change 0 < (μH[(k:ℝ)] : Measure (Site (k+1))) S ∧ (μH[(k:ℝ)] : Measure (Site (k+1))) S < ∞
  rw [id]
  simpa only [Site,finrank_euclideanSpace_fin] using And.intro pos fin

theorem open_portion (k : ℕ) {O : Set (Site (k+1))} (hO : IsOpen O)
    (meets : (sphere (0:Site (k+1)) 1 ∩ O).Nonempty) :
    0 < (μH[(k:ℝ)] : Measure (Site (k+1))) (sphere 0 1 ∩ O) := by
  let S := sphere (0:Site (k+1)) 1
  obtain ⟨p,hp,hpo⟩ := meets
  let p' : S := ⟨p,hp⟩
  obtain ⟨c,cover⟩ := sphere_charts k
  let e := (c p').parametrization
  have htarget := cover p'
  let z := e.symm p'
  have src : z∈e.source := e.map_target htarget
  have cont : ContinuousAt (fun u => (e u:Site (k+1))) z :=
    continuous_subtype_val.continuousAt.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds src))
  have localO : (fun u => (e u:Site (k+1))) ⁻¹' O ∈ 𝓝 z :=
    cont.preimage_mem_nhds (hO.mem_nhds (by simpa [z,e.right_inv htarget,p'] using hpo))
  obtain ⟨r,hr,incl⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (e.open_source.mem_nhds src) localO)
  let P := e '' ball z r
  obtain ⟨_,_,lower,_⟩ := coordinate_patch_mass (c p') z hr (incl.trans inter_subset_left)
  have positive : 0 < (μH[(k:ℝ)] : Measure S) P := by
    by_contra! zero
    have zero' := le_antisymm zero bot_le
    change (μH[(k:ℝ)] : Measure S) (e '' ball z r)=0 at zero'
    simp only [Site,finrank_euclideanSpace_fin] at lower
    change r^k*unitMass (Site k) ≤ _ * ((μH[(k:ℝ)] : Measure S) (e '' ball z r)).toReal at lower
    rw [zero',ENNReal.toReal_zero,mul_zero] at lower
    exact (mul_pos (pow_pos hr k) (unitMass_pos (E:=Site k))).not_ge lower
  have sub : Subtype.val '' P ⊆ S ∩ O := by
    rintro _ ⟨u,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨(e w).property,(incl hw).2⟩
  change 0 < (μH[(k:ℝ)] : Measure (Site (k+1))) (S ∩ O)
  rw [←subtype_patch_mass S k P] at positive
  exact positive.trans_le (measure_mono sub)

theorem equator (k : ℕ) (hk : 0<k) {η : ℝ} (he : 0<η) :
    let S := sphere (0:Site (k+1)) 1
    let H := (μH[(k:ℝ)] : Measure (Site (k+1)))
    0 < H.real (S ∩ {p | |p 0| < η}) ∧ 0 < H.real (S ∩ {p | |p 0| ≤ η}) ∧
      H (S ∩ {p | |p 0| ≤ η}) < ∞ := by
  let S := sphere (0:Site (k+1)) 1
  let H := (μH[(k:ℝ)] : Measure (Site (k+1)))
  let i : Fin k := ⟨0,hk⟩
  let p : Site (k+1) := PiLp.single 2 i.succ (1:ℝ)
  have sphere : p ∈ S := by simp [p,S,PiLp.norm_single]
  have equ : |p 0| < η := by simpa [p,PiLp.single_apply] using he
  have op : IsOpen {p : Site (k+1) | |p 0| < η} := isOpen_lt
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+1))).continuous.abs continuous_const
  have pos := open_portion k op ⟨p,sphere,equ⟩
  have sub : S ∩ {p | |p 0|<η} ⊆ S ∩ {p | |p 0|≤η} := fun p h => ⟨h.1,(show |p 0|<η from h.2).le⟩
  have fin : H (S ∩ {p | |p 0|≤η}) < ∞ := (measure_mono inter_subset_left).trans_lt (total k).2
  exact ⟨ENNReal.toReal_pos pos.ne' ((measure_mono sub).trans_lt fin).ne,
    ENNReal.toReal_pos (pos.trans_le (measure_mono sub)).ne' fin.ne,fin⟩

end Crossings.SliceSphereMass
