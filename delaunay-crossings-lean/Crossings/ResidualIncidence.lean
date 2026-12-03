-- From finite perturbations on compact blocks to residual transversality.
import Crossings.SubcriticalSecantsIncidence
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace Crossings.ResidualIncidence

open Set Filter Function MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] in
theorem open_onto : IsOpen {T : X →L[ℝ] Y | Surjective T} := by
  let _ : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  refine isOpen_iff_mem_nhds.mpr fun T hT => ?_
  obtain ⟨R,hR⟩ := T.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)
  let B := R.toContinuousLinearMap
  have iden : T.comp B = ContinuousLinearMap.id ℝ Y := by
    ext v
    exact DFunLike.congr_fun hR v
  have inv : (T.comp B).IsInvertible := by rw [iden]; exact ⟨ContinuousLinearEquiv.refl ℝ Y,rfl⟩
  have cont : Continuous (fun A : X →L[ℝ] Y => A.comp B) := by fun_prop
  filter_upwards [cont.continuousAt.eventually inv.eventually_nhds] with A hA
  intro y
  obtain ⟨x,hx⟩ := hA.bijective.2 y
  exact ⟨B x,hx⟩

variable {M : Type*} [TopologicalSpace M]

def good (F : M → X → Y) (K : Set X) (W : Set (M × X)) : Set M :=
  {m | ∀ x∈K, (m,x)∈W → F m x=0 → Surjective (fderiv ℝ (F m) x)}

omit [FiniteDimensional ℝ X] in
theorem good_open (F : M → X → Y) (K : Set X) (cK : IsCompact K)
    (W : Set (M × X)) (hW : IsClosed W)
    (val : Continuous (fun z : M × K => F z.1 z.2))
    (der : Continuous (fun z : M × K => fderiv ℝ (F z.1) z.2)) : IsOpen (good F K W) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp cK
  let D : Set (M × K) := {z | (z.1,(z.2:X))∈W ∧ F z.1 z.2=0 ∧ ¬ Surjective (fderiv ℝ (F z.1) z.2)}
  have cD : IsClosed D := (hW.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).inter
    ((isClosed_eq val continuous_const).inter ((open_onto.preimage der).isClosed_compl))
  have equal : good F K W = (Prod.fst '' D)ᶜ := by
    ext m
    simp [good,D]
    grind
  rw [equal]
  exact (isClosedMap_fst_of_compactSpace _ cD).isOpen_compl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]

theorem good_dense (F : M → X → Y) (K : Set X) (W : Set (M × X))
    (μ : Measure P) [μ.IsAddHaarMeasure]
    (family : ∀ m : M, ∃ b : P → M, b 0=m ∧ ContinuousAt b 0 ∧ ∃ U∈𝓝 (0:P),
      ∀ z : P × X, z.1∈U → z.2∈K → (b z.1,z.2)∈W → F (b z.1) z.2=0 →
        let G := fun t : P × X => F (b t.1) t.2
        ContDiffAt ℝ ∞ G z ∧ Surjective (fderiv ℝ G z)) : Dense (good F K W) := by
  apply dense_iff_inter_open.mpr
  rintro O hO ⟨m,hm⟩
  obtain ⟨b,zero,cb,U,hU,full⟩ := family m
  let G := fun t : P × X => F (b t.1) t.2
  let S := {z : P × X | z.1∈U ∧ z.2∈K ∧ (b z.1,z.2)∈W ∧ G z=0}
  have reg := SubcriticalSecantsIncidence.ae_regular_slices (S:=S) (f:=G) (c:=0)
    (fun _ h => h.2.2.2) (fun z h => full z h.1 h.2.1 h.2.2.1 h.2.2.2) μ
  have nh : U ∩ b ⁻¹' O ∈ 𝓝 (0:P) := inter_mem hU (cb (hO.mem_nhds (zero ▸ hm)))
  obtain ⟨p,hp,transv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_pos_of_mem_nhds μ nh).ne' (ae_restrict_of_ae reg)
  exact ⟨b p,hp.2,fun x hx hw hz => transv x ⟨hp.1,hx,hw,hz⟩⟩

theorem simultaneously {ι : Type*} [Countable ι] (G : ι → Set M)
    (opened : ∀ i, IsOpen (G i)) (dense : ∀ i, Dense (G i)) :
    (⋂ i, G i) ∈ residual M := by
  exact (countable_iInter_mem.mpr fun i => residual_of_dense_open (opened i) (dense i))

end Crossings.ResidualIncidence
