-- Constructing the regular windows from the signed tangent patches and the continued minima of the power on the support.
import Crossings.SignedAtlas
import Crossings.FrameRealization
import Crossings.RegularPatches
import Crossings.FiniteContacts
import Crossings.EmbeddedMinima
import Crossings.RegularManifold

noncomputable section

namespace Crossings.IntrinsicWindows

open Set Metric MeasureTheory Crossings.ChartMass Crossings.SupportFamily
open Crossings.RegularContacts Crossings.FrameBundle Crossings.FrameRealization
open Crossings.RegularPatches Crossings.SphereSupport Crossings.SupportSlopes
open Crossings.OrdinaryPower Crossings.FiniteContacts Crossings.TangentIncidence
open scoped Topology

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "δ" => Module.finrank ℝ D

abbrev ambientLaw {V : Set E} (μ : Measure V) : Measure E := μ.map Subtype.val

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem ambient_patch {V : Set E} (hV : MeasurableSet V) (μ : Measure V) {W : Set V}
    (hW : MeasurableSet W) :
    MeasurableSet (Subtype.val '' W) ∧ (ambientLaw μ).real (Subtype.val '' W) = μ.real W := by
  have hm := (MeasurableEmbedding.subtype_coe hV).measurableSet_image' hW
  exact ⟨hm, by rw [ambientLaw, map_measureReal_apply measurable_subtype_coe hm,
    Subtype.val_injective.preimage_image]⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem ambient_ball {V : Set E} (μ : Measure V) (x : V) (r : ℝ) :
    (ambientLaw μ).real (closedBall (x : E) r) = μ.real (closedBall x r) := by
  rw [ambientLaw, map_measureReal_apply measurable_subtype_coe measurableSet_closedBall]
  rfl

structure LowPowerBranches (V : Set E) (b : E × ℝ) (r c C η : ℝ) (k : ℕ) where
  centre : Fin k → V
  lowerSome : ∀ x : V, chartPower id (b,(x:E)) < η → ∃ i,
    chartPower id (b,(centre i:E)) + c*(dist (x:E) (centre i:E))^2 ≤ chartPower id (b,(x:E))
  upperNear : ∀ i (x : V), dist (x:E) (centre i:E) < r →
    chartPower id (b,(x:E)) ≤ chartPower id (b,(centre i:E)) + C*(dist (x:E) (centre i:E))^2
  contactCentre : ∀ x : V, (x:E) ∈ ballContacts V b → ∃ i, centre i = x

def SignedPatches (V : Set E) (T : E → Submodule ℝ E) (k : ℕ) (m ε a τ : ℝ) : Prop :=
  ∀ x : V, ∀ e ∈ T (x:E), ‖e‖ = 1 → ∀ t ∈ Ioc (0:ℝ) τ, ∃ W : Set V,
    IsOpen W ∧ (∀ y ∈ W, ‖(y:E) - ((x:E) + t • e)‖ ≤ ε*t) ∧
    ∀ (μ : Measure V) (M : ℝ), BoundedDensity k μ m M → a*t^k ≤ μ.real W

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem close_to_centre {x y e : E} {ε t : ℝ} (ht : 0 ≤ t) (he : ‖e‖ = 1)
    (h : ‖y - (x + t • e)‖ ≤ ε*t) : dist y x ≤ (1+ε)*t := by
  calc
    _ ≤ dist y (x + t • e) + dist (x + t • e) x := dist_triangle _ _ _
    _ ≤ ε*t + t := add_le_add (by simpa only [dist_eq_norm] using h)
      (by simp [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, he])
    _ = _ := by ring

theorem minimum_ball_lower {V : Set E} (T : E → Submodule ℝ E) {k : ℕ} (hk : 0 < k)
    (hdim : ∀ x ∈ V, Module.finrank ℝ (T x) = k)
    {m ε a τ : ℝ} (hε : ε ≤ 1) (h : SignedPatches V T k m ε a τ)
    (x : V) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) τ) (μ : Measure V) [IsFiniteMeasure μ]
    {M : ℝ} (hlaw : BoundedDensity k μ m M) :
    (a/2^k)*t^k ≤ μ.real (closedBall x t) := by
  let b := stdOrthonormalBasis ℝ (T (x:E))
  let i : Fin (Module.finrank ℝ (T (x:E))) := ⟨0, (hdim x x.property).symm ▸ hk⟩
  let e : E := b i
  have hen : ‖e‖ = 1 := b.orthonormal.1 i
  obtain ⟨W, _, hw, hm⟩ := h x e (b i).property hen (t/2)
    ⟨half_pos ht.1, (half_le_self ht.1.le).trans ht.2⟩
  have hsub : W ⊆ closedBall x t := by
    intro y hy
    apply (close_to_centre (half_pos ht.1).le hen (hw y hy)).trans
    nlinarith [mul_le_mul_of_nonneg_right hε ht.1.le]
  calc
    _ = a*(t/2)^k := by rw [div_pow]; ring
    _ ≤ μ.real W := hm μ M hlaw
    _ ≤ _ := measureReal_mono hsub

abbrev Slots (d k : ℕ) := Fin (d+1) × (Fin k × Bool)

private theorem build_window {V Q : Set E} (hV : MeasurableSet V) (T : E → Submodule ℝ E)
    {k j : ℕ} (hk : 0 < k) (hdim : ∀ x ∈ V, Module.finrank ℝ (T x) = k)
    {m M ε γ c C η r a τ t B : ℝ} (hε : ε ≤ 1) (hC : 0 ≤ C) (ht : t ∈ Ioc (0:ℝ) τ)
    (hsmall : 2*t < r) (hp : SignedPatches V T k m ε a τ)
    (s : family V Q) (z : Config V Q (Module.finrank ℝ E+1) k)
    (hz : z ∈ admissible T) (heq : z.1 = s)
    (enc : ∀ S : Set E, S.Finite → (∀ i l, ∃ b ∈ S,
      ‖((z.2.1 i : E) + t • signed (fun j => (z.2.2.2 i j : E)) l) - b‖ ≤ ε*t) →
      closedBall s.val.1 (γ*t) ⊆ convexHull ℝ S)
    (br : LowPowerBranches V s.val.2 r c C η j)
    (mass : ∀ (μ : Measure V) [IsProbabilityMeasure μ], BoundedDensity k μ m M →
      ∀ x : V, μ.real (closedBall x (collectorFactor γ (4*C) c C*t)) ≤ B*t^k) :
    ∃ g : WindowData V s.val.1 t γ (4*C) c C η (Fintype.card (Slots (Module.finrank ℝ E) k)) j,
      g.plane = powerPlane s.val.2.1 (s.val.2.2^2) ∧
      ∀ (μ : Measure V) [IsProbabilityMeasure μ], BoundedDensity k μ m M →
        g.MassBounds (ambientLaw μ) (min a (a/2^k)) B k := by
  classical
  let I := Slots (Module.finrank ℝ E) k
  let label := Fintype.equivFin I
  let x (i : I) : V := z.2.1 i.1
  let v (i : I) : E := signed (fun j => (z.2.2.2 i.1 j:E)) i.2
  have htan (i : I) : v i ∈ T (x i : E) := by
    have h := hz.2.2.2.1 i.1 i.2.1
    by_cases hb : i.2.2
    · simpa [v,signed,hb,x] using (T _).neg_mem h
    · simpa [v,signed,hb,x] using h
  have hv (i : I) : ‖v i‖ = 1 := by
    have h := mem_sphere_zero_iff_norm.mp (z.2.2.2 i.1 i.2.1).property
    by_cases hb : i.2.2 <;> simp [v,signed,hb,h]
  choose W hW hplace hmass using fun i : I => hp (x i) (v i) (htan i) (hv i) t ht
  let L := powerPlane s.val.2.1 (s.val.2.2^2)
  have gapPower (w : E) : gap height L w = chartPower id (s.val.2,w) :=
    gap_eq_power s.val.2.1 w _
  have hcontact (i : I) : (x i : E) ∈ ballContacts V s.val.2 := by
    rw [ballContacts, contacts_eq_sphere _ _ s.property.2.1]
    refine ⟨(x i).property, ?_⟩
    change dist (z.2.1 i.1 : E) _ = _
    simpa only [heq] using hz.1 i.1
  let g : WindowData V s.val.1 t γ (4*C) c C η (Fintype.card I) j := {
    plane := L
    support := (support_iff_empty_ball _ _ s.property.2.1).mpr s.property.2.2.1
    enclosing := fun l => Subtype.val '' W (label.symm l)
    minimumPatch := fun l => closedBall (br.centre l : E) t
    centre := fun l => (br.centre l : E)
    level := fun l => chartPower id (s.val.2,(br.centre l:E))
    enclosure := by
      intro f hf
      apply enc (range f) (finite_range f)
      intro i l
      let u : I := (i,l)
      obtain ⟨y,hy,hyf⟩ := (hf (label u)).2
      refine ⟨f (label u), mem_range_self _, ?_⟩
      rw [← hyf, norm_sub_rev]
      exact hplace u y (by simpa using hy)
    low := by
      intro l w hw
      let i := label.symm l
      obtain ⟨y,hy,rfl⟩ := hw.2
      obtain ⟨b,hb⟩ := br.contactCentre (x i) (hcontact i)
      have hdist : dist (y:E) (x i:E) ≤ 2*t :=
        (close_to_centre ht.1.le (hv i) (hplace i y hy)).trans
          (by nlinarith [mul_le_mul_of_nonneg_right hε ht.1.le])
      rw [gapPower]
      have hu := br.upperNear b y (by rw [hb]; exact hdist.trans_lt hsmall)
      rw [hb, (mem_ballContacts.mp (hcontact i)).2, zero_add] at hu
      exact hu.trans (calc
        C*dist (y:E) (x i:E)^2 ≤ C*(2*t)^2 := by gcongr
        _ = _ := by ring)
    minimumWitness := by
      intro i w hw
      have hd : dist w (br.centre i : E) ≤ t := hw.2
      have hu := br.upperNear i ⟨w,hw.1⟩ (hd.trans_lt (by linarith [ht.1]))
      rw [gapPower]
      exact ⟨hd, hu.trans (by gcongr)⟩
    belowGap := by
      intro w hw hg
      rw [gapPower] at hg ⊢
      exact br.lowerSome ⟨w,hw⟩ hg }
  refine ⟨g, rfl, ?_⟩
  intro μ hprob hlaw
  constructor
  · intro l
    obtain ⟨s',rfl⟩ := finSumFinEquiv.surjective l
    cases s' with
    | inl i =>
      have hm := ambient_patch hV μ (hW (label.symm i)).measurableSet
      change MeasurableSet _ ∧ _ ≤ _
      simp only [WindowData.patches, Equiv.symm_apply_apply, Sum.elim_inl]
      refine ⟨hm.1, ?_⟩
      change _ ≤ (ambientLaw μ).real (Subtype.val '' W (label.symm i))
      rw [hm.2]
      exact (mul_le_mul_of_nonneg_right (min_le_left ..) (pow_nonneg ht.1.le _)).trans
        (hmass _ μ _ hlaw)
    | inr i =>
      simp only [WindowData.patches, Equiv.symm_apply_apply, Sum.elim_inr]
      refine ⟨measurableSet_closedBall, ?_⟩
      change _ ≤ (ambientLaw μ).real (closedBall (br.centre i:E) t)
      rw [ambient_ball]
      exact (mul_le_mul_of_nonneg_right (min_le_right ..) (pow_nonneg ht.1.le _)).trans
        (minimum_ball_lower T hk hdim hε hp (br.centre i) t ht μ hlaw)
  · intro i
    change (ambientLaw μ).real (closedBall (br.centre i:E) _) ≤ _
    rw [ambient_ball]
    exact mass μ hlaw (br.centre i)

theorem support_windows_of_branches {V Q : Set E} [Nonempty V] (hV : IsCompact V) (hQ : IsCompact Q)
    (hi : Q ⊆ interior (convexHull ℝ V)) (T : E → Submodule ℝ E) (atlas : RegularTangentAtlas D V T)
    (hδ : 0 < δ) (hreg : ∀ s ∈ family V Q, ∀ F : Finset E, ↑F ⊆ V ∩ sphere s.2.1 s.2.2 →
      MinimalRep s.1 F → contactSpan T F = ⊤)
    {r c C η m M : ℝ} (hr : 0 < r) (hc : 0 < c) (hC : 0 ≤ C) (hη : 0 < η)
    (hm : 0 < m) (hM : 0 < M) {J : ℕ}
    (branches : ∀ s : family V Q, ∃ k ≤ J, Nonempty (LowPowerBranches V s.val.2 r c C η k)) :
    ∃ b : ChartBounds, ∀ s : family V Q, ∀ t ∈ Ioc (0:ℝ) b.scale, ∃ j k, j+k ≤ b.count ∧
      ∃ g : WindowData V s.val.1 t b.radius b.gapCoefficient b.curvature b.minCoefficient b.exclusion j k,
        g.plane = powerPlane s.val.2.1 (s.val.2.2^2) ∧
        ∀ (μ : Measure V) [IsProbabilityMeasure μ], BoundedDensity δ μ m M →
          g.MassBounds (ambientLaw μ) b.massLower b.massUpper δ := by
  have ⟨hT,hdim⟩ := isClosed_tangent_incidence hV.isClosed T atlas
  obtain ⟨ε₀,hε₀,γ,hγ,hframe⟩ := uniform_enclosure_at_support hV hQ hi T hT δ hδ hdim hreg
  obtain ⟨tf,htf,frames⟩ := hframe 0 le_rfl
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  obtain ⟨a,ha,tw,htw,hp⟩ := SignedAtlas.uniform_on_support hV T atlas hε hm
  let K := collectorFactor γ (4*C) c C
  have hK : 0 < K := by dsimp [K,collectorFactor]; positivity
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  obtain ⟨chart,hcover⟩ := atlas.chart_cover
  obtain ⟨_,_,B,hB,tm,htm,hmass⟩ := uniform_patch_collector_mass chart
    (fun x => ⟨x,hcover x⟩) hm hM (ε := 1) one_pos hK
  let scale := min (min tf tw) (min tm (r/4))
  let b : ChartBounds := {
    radius := γ
    gapCoefficient := 4*C
    curvature := c
    minCoefficient := C
    exclusion := η
    scale := scale
    massLower := min a (a/2^δ)
    massUpper := B
    count := Fintype.card (Slots (Module.finrank ℝ E) δ) + J + 1
    radius_pos := hγ
    gapCoefficient_nonneg := by positivity
    curvature_pos := hc
    minCoefficient_nonneg := hC
    exclusion_pos := hη
    scale_pos := lt_min (lt_min htf htw) (lt_min htm (by positivity))
    massLower_pos := lt_min ha (by positivity)
    massUpper_pos := hB
    count_pos := Nat.zero_lt_succ _ }
  refine ⟨b, ?_⟩
  intro s t ht
  obtain ⟨z,hz,heq,henc⟩ := frames s
  obtain ⟨k,hk,⟨br⟩⟩ := branches s
  have hs₁ := le_min_iff.mp (show t ≤ scale from ht.2)
  have hf := (le_min_iff.mp hs₁.1).1
  have hw := (le_min_iff.mp hs₁.1).2
  have hmt := (le_min_iff.mp hs₁.2).1
  have hr' := (le_min_iff.mp hs₁.2).2
  have mass (μ : Measure V) [IsProbabilityMeasure μ] (hμ : BoundedDensity δ μ m M) (x : V) :
      μ.real (closedBall x (K*t)) ≤ B*t^δ := by
    obtain ⟨i,h⟩ := hmass x
    exact (h μ hμ t ht.1 hmt).2
  obtain ⟨g,hg⟩ := build_window hV.isClosed.measurableSet T hδ hdim (M := M)
    (min_le_right ε₀ 1) hC ⟨ht.1,hw⟩ (by linarith) hp s z hz heq
    (fun S hS hand => henc t ⟨ht.1,hf⟩ S hS (fun i j => by
      obtain ⟨y,hy,h⟩ := hand i j
      refine ⟨y,hy,?_⟩
      simpa only [zero_mul, add_zero] using h.trans
        (mul_le_mul_of_nonneg_right (min_le_left ε₀ 1) ht.1.le))) br mass
  refine ⟨_, k, ?_, g, hg⟩
  change _+k ≤ _+J+1
  omega

theorem windows_at_support {V Q : Set E} [Nonempty V] {ι : Type*}
    (atlas : RegularManifold.EmbeddedAtlas D V ι) (hV : IsCompact V) (hQ : IsCompact Q)
    (hreg : Q ⊆ RegularManifold.regular atlas) (hδ : 0 < δ) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) :
    ∃ b : ChartBounds, ∀ s : family V Q, ∀ t ∈ Ioc (0:ℝ) b.scale, ∃ j k, j+k ≤ b.count ∧
      ∃ g : WindowData V s.val.1 t b.radius b.gapCoefficient b.curvature b.minCoefficient b.exclusion j k,
        g.plane = powerPlane s.val.2.1 (s.val.2.2^2) ∧
        ∀ (μ : Measure V) [IsProbabilityMeasure μ], BoundedDensity δ μ m M →
          g.MassBounds (ambientLaw μ) b.massLower b.massUpper δ := by
  have hinside : Q ⊆ interior (convexHull ℝ V) := fun _ h => (hreg h).1
  let K := Prod.snd '' family V Q
  have hK : IsCompact K := (isCompact_family hV hQ hinside).image continuous_snd
  have hs (b : E × ℝ) (hb : b ∈ K) : IsSupport V height (powerPlane b.1 (b.2^2)) := by
    obtain ⟨p,hp,rfl⟩ := hb
    exact (support_iff_empty_ball _ _ hp.2.1).mpr hp.2.2.1
  have hord (b : E × ℝ) (hb : b ∈ K) (x : V) (hx : (x:E) ∈ ballContacts V b) :
      OrdinaryLocus.Ordinary atlas.chart b x := by
    obtain ⟨p,hp,rfl⟩ := hb
    have hu : p ∈ family V univ := ⟨mem_univ _,hp.2⟩
    rw [ballContacts, contacts_eq_sphere _ _ hp.2.1] at hx
    exact ((hreg hp.1).2.2 _ _ hu).1 x hx.2
  obtain ⟨a,ha,C,hC,N,hmin⟩ :=
    EmbeddedMinima.uniform_minima hV atlas.chart atlas.smooth atlas.immersion hK hs hord
  have hsreg : ∀ p ∈ family V Q, ∀ F : Finset E, ↑F ⊆ V ∩ sphere p.2.1 p.2.2 →
      MinimalRep p.1 F → contactSpan (RegularManifold.tangent V) F = ⊤ := by
    intro p hp
    have hu : p ∈ family V univ := ⟨mem_univ _,hp.2⟩
    exact ((hreg hp.1).2.2 _ _ hu).2
  apply support_windows_of_branches hV hQ hinside (RegularManifold.tangent V)
    (RegularManifold.canonical_atlas atlas) hδ hsreg ha ha hC.le ha hm hM (J := N)
  intro s
  obtain ⟨k,hk,z,hlo,hup,htouch⟩ := hmin s.val.2 ⟨s.val,s.property,rfl⟩
  exact ⟨k,hk,⟨⟨z,hlo,hup,htouch⟩⟩⟩

theorem regular_windows {V Q : Set E} [Nonempty V] {ι : Type*}
    (atlas : RegularManifold.EmbeddedAtlas D V ι) (hV : IsCompact V) (hQ : IsCompact Q)
    (hreg : Q ⊆ RegularManifold.regular atlas) (hδ : 0 < δ) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) :
    ∃ b : ChartBounds, ∀ q ∈ Q, ∀ t ∈ Ioc (0:ℝ) b.scale, ∃ j k, j+k ≤ b.count ∧
      ∃ g : WindowData V q t b.radius b.gapCoefficient b.curvature b.minCoefficient b.exclusion j k,
        ∀ (μ : Measure V) [IsProbabilityMeasure μ], BoundedDensity δ μ m M →
          g.MassBounds (ambientLaw μ) b.massLower b.massUpper δ := by
  obtain ⟨b,h⟩ := windows_at_support atlas hV hQ hreg hδ hm hM
  refine ⟨b, ?_⟩
  intro q hq t ht
  obtain ⟨o,R,hs⟩ := exists_ball_at hV (hreg hq).1
  let s : family V Q := ⟨(q,o,R),hq,hs.2⟩
  obtain ⟨j,k,hj,g,_,hg⟩ := h s t ht
  exact ⟨j,k,hj,g,hg⟩

end Crossings.IntrinsicWindows
