-- Contact hypotheses for the surface with a change of contacts.
import Crossings.SoCG.InterfaceApplication
import Crossings.SoCG.REG
import Crossings.SoCG.CoherentSelection
import Crossings.SurfaceCounts
import Crossings.SoCG.InterfaceExampleSwitch
import Crossings.SoCG.InterfaceExampleJets

noncomputable section
open Set Metric MeasureTheory
open Crossings Crossings.Secant Crossings.RegularManifold Crossings.RegularContacts
open Crossings.SoCG.InterfaceExample

namespace Crossings.SoCG.ExampleGPrinted

local notation "Tc" => Crossings.SoCG.InterfaceGraphAtlas.coordinates

abbrev Mdl (m : ℕ) : Set (Site (2*((m+1)+1))) := Crossings.SoCG.InterfaceApplication.model m

def At (m : ℕ) : EmbeddedAtlas (Site (m+1)) (Mdl m) (Fin ((m+1)+1) × Bool) :=
  RigidRegular.movedAtlas (Tc m).toAffineIsometryEquiv (Crossings.SoCG.InterfaceApplication.atlas m)

def Fm (m : ℕ) : Finset (Site (2*((m+1)+1))) := (baseFin m).map (Tc m).toEquiv.toEmbedding

theorem T_zero (m : ℕ) : (Tc m).toAffineIsometryEquiv (0 : Ambient m) = 0 := by
  show (Tc m) 0 = 0
  exact map_zero _

theorem fam (m : ℕ) {c : Ambient m} {r : ℝ} :
    ((0 : Site (2*((m+1)+1))), (Tc m) c, r) ∈ SupportFamily.family (Mdl m) univ ↔
      ((0 : Ambient m), c, r) ∈ SupportFamily.family (imageG m) univ := by
  have h := RigidRegular.family_image (Tc m).toAffineIsometryEquiv
    (Q := (univ : Set (Ambient m))) (V := imageG m) (q := 0) (c := c) (r := r)
  rw [Set.image_univ_of_surjective (Tc m).toAffineIsometryEquiv.surjective, T_zero] at h
  exact h

theorem axis_ofLp (m : ℕ) (t : ℝ) : (axis m t).ofLp.2 = t := rfl

def ex (m : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) : Mdl m :=
  ⟨(Tc m) (point 0 (s • unit m)), point 0 (s • unit m),
    ⟨0, s • unit m, by rcases hs with rfl|rfl <;> simp [unit_norm], rfl⟩, rfl⟩

theorem extra_spec (m : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) (r : ℝ)
    (hr : ((0 : Site (2*((m+1)+1))), (Tc m) (axis m (2*s)), r) ∈ SupportFamily.family (Mdl m) univ) :
    ((ex m s hs : Mdl m) : Site (2*((m+1)+1))) ∈ sphere ((Tc m) (axis m (2*s))) r ∧
      ∀ p ∈ Mdl m ∩ sphere ((Tc m) (axis m (2*s))) r, p ∉ Fm m →
        p = ((ex m s hs : Mdl m) : Site (2*((m+1)+1))) := by
  have h0 := (fam m).1 hr
  obtain ⟨t, -, hc, hR⟩ := centres h0
  have tt : t = 2*s := by
    have h2 := congrArg (fun y : Ambient m => y.ofLp.2) hc
    simp only [axis_ofLp] at h2
    exact h2.symm
  subst tt
  subst hR
  have hset := end_contacts m hs
  have himg := RigidRegular.contacts_image (Tc m).toAffineIsometryEquiv (imageG m)
    (axis m (2*s)) (radius (2*s))
  have hin : point 0 (s • unit m) ∈ imageG m ∩ sphere (axis m (2*s)) (radius (2*s)) := by
    rw [hset]; exact Or.inl rfl
  constructor
  · rw [mem_sphere]
    show dist ((Tc m) (point 0 (s • unit m))) ((Tc m) (axis m (2*s))) = radius (2*s)
    rw [LinearIsometryEquiv.dist_map]
    exact hin.2
  · intro p hp hpF
    have hp' : p ∈ (Tc m).toAffineIsometryEquiv '' (imageG m ∩ sphere (axis m (2*s)) (radius (2*s))) := by
      rw [himg]; exact hp
    rw [hset] at hp'
    obtain ⟨y, hy, rfl⟩ := hp'
    rcases hy with rfl | hy
    · rfl
    · exfalso
      apply hpF
      rw [← Finset.mem_coe, Fm, Finset.coe_map, base_coe]
      exact ⟨y, hy, rfl⟩

theorem extra_not_F (m : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ((ex m s hs : Mdl m) : Site (2*((m+1)+1))) ∉ Fm m := by
  intro h
  rw [← Finset.mem_coe, Fm, Finset.coe_map] at h
  obtain ⟨p, hp, he⟩ := h
  have hpe : p = point 0 (s • unit m) := (Tc m).injective he
  exact extra_not_pole m s (hpe ▸ hp)

theorem G_satisfies_C1 (m : ℕ) :
    ∃ U : Set (Site (2*((m+1)+1))), IsOpen U ∧ (0 : Site (2*((m+1)+1))) ∈ U ∧
      U ⊆ interior (convexHull ℝ (Mdl m)) ∧
      ∀ l M : ℝ, 0 < l → 0 < M → ∃ b > (0 : ℝ), ∃ C > (0 : ℝ), ∃ n₀ : ℕ,
        ∀ (rule : RegularTheorem.Selection (Mdl m) (2*((m+1)+1)))
          (μ : Measure (Site (2*((m+1)+1)))) [IsProbabilityMeasure μ],
          SamplingLaw.OnSupport (Mdl m) (m+1) μ l M → ∀ n ≥ n₀, ∀ y ∈ U,
          Integrable (fun ω => ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
              (closedBall y (b / (n : ℝ) ^ (1 / ((m+1 : ℕ) : ℝ))))).card : ℝ))
              (Measure.pi fun _ : Fin n => μ) ∧
          (∫ ω, ((SegmentCount.hits (rule.cells n ω) WindowWalk.simplex
              (closedBall y (b / (n : ℝ) ^ (1 / ((m+1 : ℕ) : ℝ))))).card : ℝ)
              ∂(Measure.pi fun _ : Fin n => μ)) ≤ C := by

  have hB₀ : ((0 : Site (2*((m+1)+1))), (Tc m) (axis m 0), radius 0) ∈
      SupportFamily.family (Mdl m) univ :=
    (fam m).2 ((supporting_axis_iff m 0).2 (by norm_num))
  have hF₀ : (Fm m : Set (Site (2*((m+1)+1)))) ⊆ Mdl m ∩ sphere ((Tc m) (axis m 0)) (radius 0) := by
    rw [Fm, Finset.coe_map, base_coe]
    rintro _ ⟨p, hp, rfl⟩
    have hpc : p ∈ imageG m ∩ sphere (axis m 0) (radius 0) := by
      rcases hp with rfl | hp
      · exact pole_contact m (s := 1) (by norm_num) 0
      · rw [mem_singleton_iff.mp hp]; exact pole_contact m (s := -1) (by norm_num) 0
    refine ⟨⟨p, hpc.1, rfl⟩, ?_⟩
    rw [mem_sphere]
    show dist ((Tc m) p) ((Tc m) (axis m 0)) = radius 0
    rw [LinearIsometryEquiv.dist_map]
    exact hpc.2

  have hrep : MinimalRep (0 : Site (2*((m+1)+1))) (Fm m) := by
    have h := Crossings.SoCG.InterfaceTransport.minimal_map (Tc m) (minimal_poles m)
    rw [map_zero] at h
    exact h
  have hcard : (Fm m).card = 2 := by rw [Fm, Finset.card_map]; exact card_poles m

  have hord : ∀ c r, ((0 : Site (2*((m+1)+1))), c, r) ∈ SupportFamily.family (Mdl m) univ →
      ∀ p : Mdl m, (p : Site (2*((m+1)+1))) ∈ sphere c r →
        OrdinaryLocus.Ordinary (At m).chart (c, r) p := by
    intro c r hc p hp
    obtain ⟨c', rfl⟩ := (Tc m).surjective c
    have hc' := (fam m).1 hc
    let e := (Tc m).toAffineIsometryEquiv.toHomeomorph.image (imageG m)
    obtain ⟨p', rfl⟩ := e.surjective p
    have hp' : (p' : Ambient m) ∈ sphere c' r := by
      rw [mem_sphere] at hp ⊢
      have hd : dist ((Tc m) (p' : Ambient m)) ((Tc m) c') = r := hp
      rwa [LinearIsometryEquiv.dist_map] at hd
    exact RigidRegular.map_ordinary (Tc m).toAffineIsometryEquiv
      (Crossings.SoCG.InterfaceApplication.atlas m)
      (all_ordinary (Crossings.SoCG.InterfaceApplication.atlas m) hc' p' hp')

  have hW : Module.finrank ℝ (contactSpan (tangent (Mdl m)) (Fm m : Set (Site (2*((m+1)+1))))) =
      2*((m+1)+1) - 1 := by
    rw [Fm, Finset.coe_map]
    exact (Crossings.SoCG.InterfaceTransport.rank_map (Tc m) (imageG m) (baseFin m : Set (Ambient m))).trans
      ((rank_poles m).trans (congrArg (fun n : ℕ => n-1)
        (Crossings.SoCG.InterfaceGraphAtlas.ambient_dimension m)))

  have hne : (Tc m) (axis m (2*(-1))) ≠ (Tc m) (axis m (2*1)) := by
    apply (Tc m).injective.ne
    intro h
    have h2 := congrArg (fun y : Ambient m => y.ofLp.2) h
    simp only [axis_ofLp] at h2
    norm_num at h2
  have hcentres : {c | ∃ r, ((0 : Site (2*((m+1)+1))), c, r) ∈ SupportFamily.family (Mdl m) univ} =
      segment ℝ ((Tc m) (axis m (2*(-1)))) ((Tc m) (axis m (2*1))) := by
    have e1 : (2:ℝ)*(-1) = -2 := by norm_num
    have e2 : (2:ℝ)*1 = 2 := by norm_num
    rw [e1, e2]
    have himg : (Tc m).toLinearEquiv.toLinearMap.toAffineMap '' segment ℝ (axis m (-2)) (axis m 2) =
        segment ℝ ((Tc m) (axis m (-2))) ((Tc m) (axis m 2)) :=
      image_segment ℝ (Tc m).toLinearEquiv.toLinearMap.toAffineMap _ _
    ext c
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨c', rfl⟩ := (Tc m).surjective c
      have h1 : c' ∈ {c | ∃ R, ((0 : Ambient m), c, R) ∈ SupportFamily.family (imageG m) univ} :=
        ⟨r, (fam m).1 hr⟩
      rw [centres_segment] at h1
      rw [← himg]
      exact ⟨c', h1, rfl⟩
    · intro hc
      rw [← himg] at hc
      obtain ⟨c', h1, rfl⟩ := hc
      rw [← centres_segment] at h1
      obtain ⟨r, hr⟩ := h1
      exact ⟨r, (fam m).2 hr⟩

  have hsides : ∃ f : Site (2*((m+1)+1)) →ₗ[ℝ] ℝ,
      contactSpan (tangent (Mdl m)) (Fm m : Set (Site (2*((m+1)+1)))) ≤ LinearMap.ker f ∧
      f (((ex m (-1) (Or.inr rfl) : Mdl m) : Site (2*((m+1)+1))) - 0) < 0 ∧
      0 < f (((ex m 1 (Or.inl rfl) : Mdl m) : Site (2*((m+1)+1))) - 0) := by
    refine ⟨(verticalMap m).toLinearMap ∘ₗ (Tc m).symm.toLinearEquiv.toLinearMap, ?_, ?_, ?_⟩
    · intro x hx
      rw [LinearMap.mem_ker]
      have b := RigidRegular.contactSpan_map_le (Tc m).symm.toAffineIsometryEquiv (Mdl m)
        (Fm m : Set (Site (2*((m+1)+1))))
      have hx' := b ⟨x, hx, rfl⟩
      have e1 : (Tc m).symm.toAffineIsometryEquiv '' Mdl m = imageG m :=
        (Tc m).toEquiv.symm_image_image (imageG m)
      have e2 : (Tc m).symm.toAffineIsometryEquiv '' (Fm m : Set (Site (2*((m+1)+1)))) = poles m := by
        rw [Fm, Finset.coe_map, base_coe]
        exact (Tc m).toEquiv.symm_image_image (poles m)
      rw [e1, e2, span_eq_horizontal] at hx'
      exact hx'
    · have := (extra_sides m).1
      simpa [ex] using this
    · have := (extra_sides m).2
      simpa [ex] using this
  exact Crossings.SoCG.proposition_C_1 (δ := m+1) (j := 2) (d := 2*((m+1)+1))
    (by omega) (by norm_num) rfl (At m) (Crossings.SoCG.InterfaceApplication.model_compact m)
    (Fm m) hB₀ hF₀ hrep hcard hord hW hne hcentres
    (ex m (-1) (Or.inr rfl)) (ex m 1 (Or.inl rfl))
    (extra_not_F m (-1) (Or.inr rfl)) (extra_not_F m 1 (Or.inl rfl))
    (extra_spec m (Or.inr rfl)) (extra_spec m (Or.inl rfl)) hsides

theorem law (m : ℕ) : IsProbabilityMeasure (SurfaceCounts.surfaceLaw (Mdl m) (m+1)) ∧
    SamplingLaw.OnSupport (Mdl m) (m+1) (SurfaceCounts.surfaceLaw (Mdl m) (m+1)) 1 1 := by
  have hV := Crossings.SoCG.InterfaceApplication.model_compact m
  have : Nonempty (Mdl m) := ⟨⟨(Tc m) (pole m 1), pole m 1,
    (pole_contact m (s := 1) (by norm_num) 0).1, rfl⟩⟩
  have prob : IsProbabilityMeasure (ChartMass.normalizedIntrinsic (Mdl m) (m+1)) := by
    have := SurfaceCounts.probability (D := Site (m+1)) (At m) hV
    rwa [finrank_euclideanSpace_fin] at this
  have hden : ChartMass.BoundedDensity (m+1) (ChartMass.normalizedIntrinsic (Mdl m) (m+1)) 1 1 := by
    intro S _
    simp [ChartMass.normalizedIntrinsic_real]
  refine ⟨?_, SamplingLaw.intrinsic_law_on_support hV.isClosed.measurableSet _ hden⟩
  show IsProbabilityMeasure ((ChartMass.normalizedIntrinsic (Mdl m) (m+1)).map Subtype.val)
  infer_instance

theorem segment_bound_nonvacuous (m : ℕ) :
    ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ a b : Site (2*((m+1)+1)),
      segment ℝ a b ⊆ closedBall 0 r →
      RegularTheorem.expected
        (Crossings.SoCG.CoherentSelection.rule (Mdl m) (d := 2*((m+1)+1)) finrank_euclideanSpace_fin)
        (SurfaceCounts.surfaceLaw (Mdl m) (m+1)) n a b ≤ C*(1+dist a b*(n:ℝ)^(1/((m+1:ℕ):ℝ))) := by
  obtain ⟨r, hr, -, H⟩ := Crossings.SoCG.InterfaceApplication.example_segment_bound m
  obtain ⟨C, hC, N, HN⟩ := H 1 1 one_pos one_pos
  obtain ⟨prob, hμ⟩ := law m
  exact ⟨r, hr, C, hC, N, fun n hn a b hs => HN _ _ hμ n hn a b hs⟩

example : (point 0 (unit 1) : Ambient 1).ofLp.2 = 1 ∧
    (point 0 (unit 1) : Ambient 1).ofLp.1 =
      MovingProfileGeometry.block (0:ℝ) ((2:ℝ) • unit 1) ((0:ℝ) • unit 1) := by
  refine ⟨?_, rfl⟩
  show (unit 1) 0 * ‖unit 1‖ ^ 2 = 1
  simp [unit_coord, unit_norm]

example : ‖point 0 (unit 1) - point 0 (0 : Site 2)‖ ^ 2 = 5 := by
  rw [point_dist_sq]
  simp [unit_coord, unit_norm]
  norm_num

theorem experiment_G_contacts {s w : ℝ} (hs : s = 1 ∨ s = -1) (hw : 0 < w ∧ w ≤ 1/8)
    {c : Ambient 1} {R : ℝ}
    (hc : (w • point 0 (s • unit 1), c, R) ∈ SupportFamily.family (imageG 1) univ) :
    imageG 1 ∩ sphere c R = {point 0 (s • unit 1), pole 1 1, pole 1 (-1)} := by
  obtain ⟨rfl, rfl⟩ := half_unique hs ⟨hw.1, by linarith [hw.2]⟩ hc
  rw [end_contacts 1 hs]
  rfl

example : point 0 ((1:ℝ) • unit 1) ≠ point 0 ((-1:ℝ) • unit 1) ∧
    point 0 ((1:ℝ) • unit 1) ∉ baseFin 1 ∧ point 0 ((-1:ℝ) • unit 1) ∉ baseFin 1 := by
  refine ⟨?_, extra_not_pole 1 1, extra_not_pole 1 (-1)⟩
  intro h
  have h2 := congrArg (fun y : Ambient 1 => y.ofLp.2) h
  change ((1:ℝ) • unit 1) 0 * ‖(1:ℝ) • unit 1‖ ^ 2 = ((-1:ℝ) • unit 1) 0 * ‖(-1:ℝ) • unit 1‖ ^ 2 at h2
  norm_num [unit_coord, unit_norm] at h2

end Crossings.SoCG.ExampleGPrinted
