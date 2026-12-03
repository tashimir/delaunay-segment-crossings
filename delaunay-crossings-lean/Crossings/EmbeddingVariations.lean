-- Small finite perturbations preserve embedded charts and full affine span.
import Crossings.RegularManifold
import Crossings.ChartMass
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

noncomputable section
namespace Crossings.EmbeddingVariations

open Set Filter Metric Function Crossings.RegularManifold
open scoped Topology ContDiff NNReal

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Set E} {ι : Type*}

omit [FiniteDimensional ℝ E] in

theorem field_lipschitz (atlas : EmbeddedAtlas D V ι) (compact : IsCompact V) (Y : V → E)
    (smooth : ∀ i, ContDiffOn ℝ 1 (fun z => Y (atlas.chart i z)) (atlas.chart i).source) :
    ∃ L, LipschitzWith L Y := by
  let _ : CompactSpace V := isCompact_iff_compactSpace.mp compact
  have loc : LocallyLipschitzOn univ Y := by
    intro p _
    obtain ⟨i,hi⟩ := atlas.cover p
    let e := atlas.chart i
    have hz := e.map_target hi
    obtain ⟨c,hp,eq,sub⟩ := ChartMass.regular_parametrization_chart e p hi
      (((atlas.smooth i).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt (e.open_source.mem_nhds hz))
      (atlas.immersion i _ hz)
    let u := c.parametrization
    have hu : u (u.symm p)=p := u.right_inv hp
    have xeq : u.symm p=e.symm p := by
      have hh : e (u.symm p)=p := by simpa only [←eq] using hu
      exact (e.left_inv (sub (u.map_target hp))).symm.trans (congrArg e.symm hh)
    obtain ⟨L,T,hT,hLT⟩ := ((smooth i).contDiffAt (e.open_source.mem_nhds hz)).hasStrictFDerivAt
      (one_ne_zero : (1:WithTop ℕ∞)≠0) |>.exists_lipschitzOnWith
    have pre : u.symm ⁻¹' T ∈ 𝓝 p :=
      u.continuousAt_symm hp (xeq.symm ▸ hT)
    refine ⟨L*c.inverseConstant,u.target ∩ u.symm ⁻¹' T,?_,?_⟩
    · exact mem_nhdsWithin_of_mem_nhds (inter_mem (u.open_target.mem_nhds hp) pre)
    · apply LipschitzOnWith.of_dist_le_mul
      intro v hv w hw
      have atv : e (u.symm v) = v := by rw [←eq]; exact u.right_inv hv.1
      have atw : e (u.symm w) = w := by rw [←eq]; exact u.right_inv hw.1
      have h := hLT.dist_le_mul (u.symm v) hv.2 (u.symm w) hw.2
      change dist (Y (e (u.symm v))) (Y (e (u.symm w))) ≤ _ at h
      rw [atv,atw] at h
      exact h.trans <| (mul_le_mul_of_nonneg_left (c.backward.dist_le_mul v hv.1 w hw.1) L.coe_nonneg).trans_eq
        (by simp [mul_assoc])
  obtain ⟨L,hL⟩ := loc.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨L,lipschitzOnWith_univ.mp hL⟩

theorem full_span_near {P : Type*} [TopologicalSpace P] {p₀ : P} (f : P → V → E)
    (init : ∀ x, f p₀ x=x) (full : affineSpan ℝ V=⊤) (cont : ∀ x, ContinuousAt (fun p => f p x) p₀) :
    ∀ᶠ p in 𝓝 p₀, affineSpan ℝ (range (f p))=⊤ := by
  classical
  obtain ⟨B,sub,sp,ind⟩ := exists_affineIndependent ℝ E V
  let _ : Finite B := (finiteDimensional_iff_finite ℝ ind).mp inferInstance
  let _ := Fintype.ofFinite B
  let x (i : B) : V := ⟨i.val,sub i.property⟩
  have at0 : (fun i : B => f p₀ (x i))=((↑) : B → E) := funext fun i => init _
  have dim := ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp (by simpa only [Subtype.range_coe] using sp.trans full)
  have stable := (continuousAt_pi.mpr fun i : B => cont (x i)).eventually
    (isOpen_setOfPred_affineIndependent (𝕜:=ℝ) (E:=E) |>.mem_nhds (show AffineIndependent ℝ (fun i : B => f p₀ (x i)) from by rw [at0]; exact ind))
  filter_upwards [stable] with p hp
  have h : AffineIndependent ℝ (fun i : B => f p (x i)) := hp
  exact top_unique ((h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr dim) ▸
    (affineSpan_mono (k:=ℝ) (show range (fun i:B => f p (x i)) ⊆ range (f p) from
      by rintro _ ⟨i,rfl⟩; exact mem_range_self (x i))))

omit [FiniteDimensional ℝ D] in

theorem chart_rank {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {f g : D → U}
    {x : D} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (rank : Injective (fderiv ℝ f x)) {L : ℝ}
    (lower : ∀ᶠ y in 𝓝 x, ‖f y-f x‖ ≤ L*‖g y-g x‖) :
    Injective (fderiv ℝ g x) := by
  apply (LinearMap.ker_eq_bot.mp ?_ : Injective (fderiv ℝ g x))
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have path : Tendsto (fun t:ℝ => x+t • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun t:ℝ => x+t • v) by fun_prop).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have bound : ‖fderiv ℝ f x v‖ ≤ L*‖fderiv ℝ g x v‖ := by
    apply le_of_tendsto_of_tendsto ((hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm)
      (tendsto_const_nhds.mul (hg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm)
    filter_upwards [path.eventually lower] with t h
    simp only [norm_smul]
    have hl := mul_le_mul_of_nonneg_left h (norm_nonneg (t⁻¹))
    simpa only [mul_left_comm] using hl
  apply rank
  rw [map_zero]
  change fderiv ℝ g x v = 0 at hv
  rw [hv, norm_zero, mul_zero] at bound
  exact norm_eq_zero.mp (le_antisymm bound (norm_nonneg _))

theorem small_parameters (atlas : EmbeddedAtlas D V ι) (compact : IsCompact V)
    (full : affineSpan ℝ V=⊤) {N : ℕ} (Y : Fin N → V → E)
    (smooth : ∀ i j, ContDiffOn ℝ 1 (fun z => Y i (atlas.chart j z)) (atlas.chart j).source) :
    ∀ᶠ b : Fin N → ℝ in 𝓝 0,
      let f (x : V) := (x:E)+∑ i, b i • Y i x
      Topology.IsEmbedding f ∧ affineSpan ℝ (range f)=⊤ ∧
        ∀ j z, z∈(atlas.chart j).source → Injective (fderiv ℝ (fun w => f (atlas.chart j w)) z) := by
  classical
  choose K lip using fun i => field_lipschitz atlas compact (Y i) (smooth i)
  let F (b : Fin N → ℝ) (x : V) := (x:E)+∑ i, b i • Y i x
  let L (b : Fin N → ℝ) := ∑ i, ‖b i‖*(K i:ℝ)
  have zero : ∀ x, F 0 x=x := by simp [F]
  have span := full_span_near F zero full (fun x => (continuous_const.add (continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const))).continuousAt)
  have sm : ∀ᶠ b in 𝓝 (0:Fin N → ℝ), L b < 1/2 :=
    (show Continuous L by dsimp [L]; fun_prop).continuousAt.eventually_lt continuousAt_const (by norm_num [L])
  filter_upwards [sm,span] with b hb hspan
  have lo (x y : V) : dist x y ≤ 2*dist (F b x) (F b y) := by
    let S (p:V) := ∑ i, b i • Y i p
    have hi i : ‖b i • (Y i x-Y i y)‖ ≤ (‖b i‖*(K i:ℝ))*dist x y := by
      rw [norm_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [←dist_eq_norm] using (lip i).dist_le_mul x y) (norm_nonneg _)
    have bound : ‖S x-S y‖ ≤ L b*dist x y := by
      dsimp only [S,L]
      rw [←Finset.sum_sub_distrib,Finset.sum_mul]
      simpa only [←smul_sub] using (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hi i)
    have h : dist x y ≤ dist (F b x) (F b y)+‖S x-S y‖ := by
      rw [Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
      change ‖(x:E)-y‖ ≤ ‖((x:E)+S x)-((y:E)+S y)‖+‖S x-S y‖
      have e : (x:E)-y=(((x:E)+S x)-((y:E)+S y))-(S x-S y) := by abel
      conv_lhs => rw [e]
      exact norm_sub_le _ _
    nlinarith [mul_le_mul_of_nonneg_right hb.le (dist_nonneg (x:=x) (y:=y))]
  have fc : Continuous (F b) := by
    exact continuous_subtype_val.add (continuous_finsetSum _ (fun i _ => continuous_const.smul (lip i).continuous))
  have anti : AntilipschitzWith 2 (F b) := AntilipschitzWith.of_le_mul_dist lo
  refine ⟨anti.isEmbedding fc,hspan,?_⟩
  intro j z hz
  let e := atlas.chart j
  have hF : ContDiffAt ℝ 1 (fun w => (e w:E)) z :=
    ((atlas.smooth j).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt (e.open_source.mem_nhds hz)
  have hy i := (smooth i j).contDiffAt (e.open_source.mem_nhds hz)
  have hg : ContDiffAt ℝ 1 (fun w => F b (e w)) z := by
    exact hF.add (ContDiffAt.sum fun i _ => contDiffAt_const.smul (hy i))
  exact chart_rank (hF.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)
    (atlas.immersion j z hz) (L:=2)
    (.of_forall (fun w => by simpa only [Subtype.dist_eq, dist_eq_norm] using lo (e w) (e z)))

theorem smooth_parameters (atlas : EmbeddedAtlas D V ι) (compact : IsCompact V)
    (full : affineSpan ℝ V=⊤)
    (base : ∀ j, ContDiffOn ℝ ∞ (fun z => (atlas.chart j z:E)) (atlas.chart j).source)
    {N : ℕ} (Y : Fin N → V → E)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (fun z => Y i (atlas.chart j z)) (atlas.chart j).source) :
    ∀ᶠ b : Fin N → ℝ in 𝓝 0,
      let f (x : V) := (x:E)+∑ i, b i • Y i x
      Topology.IsEmbedding f ∧ affineSpan ℝ (range f)=⊤ ∧ ∀ j,
        ContDiffOn ℝ ∞ (fun w => f (atlas.chart j w)) (atlas.chart j).source ∧
        ∀ z∈(atlas.chart j).source, Injective (fderiv ℝ (fun w => f (atlas.chart j w)) z) := by
  filter_upwards [small_parameters atlas compact full Y (fun i j => (smooth i j).of_le (by simp))]
    with b hb
  refine ⟨hb.1,hb.2.1,fun j => ⟨?_,hb.2.2 j⟩⟩
  exact (base j).add (ContDiffOn.sum fun i _ => contDiffOn_const.smul (smooth i j))

end Crossings.EmbeddingVariations
