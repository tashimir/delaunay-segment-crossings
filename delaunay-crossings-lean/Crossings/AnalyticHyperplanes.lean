-- Zero sets of real-analytic functions in intrinsic Hausdorff measure.
import Crossings.ChartMass
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

namespace Crossings.AnalyticHyperplanes

open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem convex_zeros {U : Set E} (hu : IsOpen U) (cv : Convex ℝ U)
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f U) {p : E} (hp : p∈U) (nz : f p ≠ 0) :
    μH[(Module.finrank ℝ E:ℝ)] {x ∈ U | f x=0} = 0 := by
  let H : Measure E := μH[(Module.finrank ℝ E:ℝ)]
  let Z := {x ∈ U | f x=0}
  have hm : MeasurableSet Z := by
    have me := (MeasurableEmbedding.subtype_coe hu.measurableSet).measurableSet_image'
      (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn) (g:=fun _:U => (0:ℝ)) continuous_const).measurableSet
    have eq : Z = Subtype.val '' {y : U | f y=0} := by
      ext x; constructor
      · rintro ⟨hx,h⟩; exact ⟨⟨x,hx⟩,h,rfl⟩
      · rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩
    rwa [eq]
  let ray (x : E) (t : ℝ) := AffineMap.lineMap p x t
  have h1 (x : E) : ∀ᵐ t : ℝ, ray x t ∉ Z := by
    let J := ray x ⁻¹' U
    have line : AnalyticOnNhd ℝ (ray x) univ := by
      intro t _; dsimp [ray,AffineMap.lineMap_apply_module']; fun_prop
    have op : IsOpen J := hu.preimage (continuous_iff_continuousAt.mpr (fun t => (line t trivial).continuousAt))
    have jp : 0∈J := by change AffineMap.lineMap p x 0∈U; simpa using hp
    have jc : IsConnected J := (cv.affine_preimage (AffineMap.lineMap p x)).isConnected ⟨0,jp⟩
    have F : AnalyticOnNhd ℝ (f ∘ ray x) J := fun t ht => (hf _ ht).comp (line t trivial)
    have notzero : (f ∘ ray x) 0≠0 := by simpa [ray] using nz
    have good := (F.eqOn_zero_or_eventually_ne_zero_of_preconnected jc.isPreconnected).resolve_left
      (fun hz => notzero (hz jp))
    have nonzero : ∀ᵐ t ∂volume.restrict J, f (ray x t)≠0 :=
      ae_restrict_le_codiscreteWithin op.measurableSet good
    filter_upwards [(ae_restrict_iff' op.measurableSet).mp nonzero] with t h ht
    exact h ht.1 ht.2
  have joint : Measurable (fun z:E×ℝ => ray z.1 z.2) := by
    dsimp [ray,AffineMap.lineMap_apply_module']; fun_prop
  have swap := (Measure.ae_ae_comm (μ:=H) (ν:=volume) (p:=fun x t => ray x t ∉ Z) (joint hm.compl)).1 (ae_of_all _ h1)
  obtain ⟨t,ht,good⟩ := ((ae_ne volume (0:ℝ)).and swap).exists
  let L (x : E) := ray x t
  have lip : LipschitzWith ‖t‖₊ L := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [show dist (L x) (L y)=‖t‖*dist x y by
      simp [L,ray,AffineMap.lineMap_apply_module',dist_smul₀]]
    exact le_rfl
  have hn : H (L ⁻¹' Z)=0 := by
    change H {a | ray a t ∈ Z}=0
    simpa only [not_not] using ae_iff.mp good
  have surj : Function.Surjective L := fun y => ⟨t⁻¹ • (y-p) + p,by
    simp [L,ray,AffineMap.lineMap_apply_module',smul_smul,ht]⟩
  change H Z=0
  rw [←surj.image_preimage Z]
  exact le_antisymm ((lip.hausdorffMeasure_image_le (Nat.cast_nonneg (Module.finrank ℝ E)) _).trans
    (by change _ * H (L ⁻¹' Z) ≤ 0; rw [hn,mul_zero])) bot_le

end Crossings.AnalyticHyperplanes
