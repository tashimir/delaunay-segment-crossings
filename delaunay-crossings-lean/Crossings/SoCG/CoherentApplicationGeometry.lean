-- Projected simplex rank and the empty sphere of the unperturbed paraboloid.
import Crossings.SoCG.PROD
import Crossings.SoCG.CoherentTie

noncomputable section
namespace Crossings.SoCG.CoherentApplication

open Set Function Metric SupportSlopes SphereSupport
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n d : ℕ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem indexed_span {x : Fin n → E} {I : Finset (Fin n)} :
    range (fun i : I => x i)=x '' (I:Set (Fin n)) := by
  ext q
  exact ⟨fun ⟨i,hi⟩ => ⟨i,i.property,hi⟩,fun ⟨i,hi,hq⟩ => ⟨⟨i,hi⟩,hq⟩⟩

omit [FiniteDimensional ℝ E] in
theorem independent_of_solid {x : Fin n → E} {I : Finset (Fin n)}
    (hd : Module.finrank ℝ E=d) (card : I.card=d+1)
    (span : affineSpan ℝ (x '' (I:Set (Fin n)))=⊤) :
    AffineIndependent ℝ (fun i : I => x i) := by
  apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (n:=d) (by simpa using card)).mpr
  rw [←direction_affineSpan,indexed_span,span,AffineSubspace.direction_top,finrank_top,hd]

theorem solid_of_independent {x : Fin n → E} {I : Finset (Fin n)}
    (hd : Module.finrank ℝ E=d) (card : I.card=d+1) (ind : AffineIndependent ℝ (fun i : I => x i)) :
    affineSpan ℝ (x '' (I:Set (Fin n)))=⊤ := by
  rw [←indexed_span]
  exact ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa [hd] using card)

theorem sphere_for_lower {x : Fin n → E} {I : Finset (Fin n)} (nonempty : I.Nonempty)
    (lower : CoherentTie.Lower x (fun i => ‖x i‖^2) I) :
    ∃ c : E, ∃ R : ℝ, 0≤R ∧ Disjoint (range x) (ball c R) ∧ ∀ i∈I, x i∈sphere c R := by
  obtain ⟨f,below,tight⟩ := lower
  let p : Plane E := ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap f.linear),f 0⟩
  have ev (q : E) : p.eval q=f q := by
    change ⟪(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap f.linear),q⟫_ℝ+f 0=f q
    rw [InnerProductSpace.toDual_symm_apply]
    simpa using (f.map_vadd (0:E) q).symm
  have sup : IsSupport (range x) height p := by rintro _ ⟨i,rfl⟩; exact ev _ ▸ below i
  have tc (i) (hi : i∈I) : x i∈contacts (range x) height p :=
    ⟨mem_range_self _,(ev _).trans (tight i hi)⟩
  obtain ⟨i,hi⟩ := nonempty
  have pos := radiusSq_nonneg_of_cell (show x i∈cell (range x) height p from subset_convexHull ℝ _ (tc i hi))
  let R := Real.sqrt (radiusSq p)
  have hR : 0≤R := Real.sqrt_nonneg _
  have eq : powerPlane (center p) (R^2)=p := by rw [show R^2=radiusSq p from Real.sq_sqrt pos,recover_plane]
  refine ⟨center p,R,hR,(support_iff_empty_ball _ _ hR).mp (eq.symm ▸ sup),?_⟩
  intro j hj
  have contact := tc j hj
  rw [←eq,contacts_eq_sphere _ _ hR] at contact
  exact contact.2

end Crossings.SoCG.CoherentApplication
