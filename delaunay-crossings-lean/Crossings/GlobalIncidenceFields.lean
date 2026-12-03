-- First variations of the contact equations produced by global smooth fields.
import Crossings.SmoothEmbeddingSpace
import Crossings.SmoothSpherePerturbations
import Crossings.ExtraContacts

noncomputable section
namespace Crossings.GlobalIncidenceFields

open Set Function Filter SmoothEmbeddingSpace Secant ExtraContacts
open scoped ContDiff Topology Manifold InnerProductSpace

variable {δ d : ℕ} {X I J : Type*} [TopologicalSpace X]
  {C : I → OpenPartialHomeomorph (Site δ) X}

def coord (f : Map C (Site d)) (i : I) (u : Site δ) : Site d := f.f (C i u)

def scalarJet (g : Site δ → ℝ) (x : Site δ) : Jet δ :=
  (g x,fun a => fderiv ℝ g x (EuclideanSpace.single a 1))

def sphereVariation (m : Embeddings C (Site d)) (i : I) (x : Site δ) (c : Site d)
    (Y : Map C (Site d)) : Jet δ :=
  scalarJet (fun u => 2*⟪coord m.val i u-c,coord Y i u⟫_ℝ) x

def planeVariation (i : I) (x : Site δ) (ν : Site d) (Y : Map C (Site d)) : Jet δ :=
  scalarJet (fun u => ⟪ν,coord Y i u⟫_ℝ) x

private def covector (s : Fin δ → ℝ) : Site δ →L[ℝ] ℝ :=
  ∑ i, s i • EuclideanSpace.proj i

private theorem covector_single (s : Fin δ → ℝ) (a : Fin δ) :
    covector s (EuclideanSpace.single a 1)=s a := by
  classical
  simp [covector]

theorem affine_extension (m : Embeddings C (Site d)) (i : I) (x : Site δ)
    (hx : x∈(C i).source) (v : Jet δ) :
    ∃ g : Site d → ℝ, ContDiff ℝ ∞ g ∧ scalarJet (g ∘ coord m.val i) x=v := by
  let φ := coord m.val i
  let A := fderiv ℝ φ x
  obtain ⟨P,hP⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (m.property.2.2 i x hx))
  let L := (covector v.2).comp P.toContinuousLinearMap
  let g (p : Site d) := v.1 + L (p-φ x)
  have diff : DifferentiableAt ℝ φ x :=
    ((m.val.smooth i).contDiffAt ((C i).open_source.mem_nhds hx)).differentiableAt (by simp)
  have dg : HasFDerivAt g L (φ x) := by
    simpa [g] using ((L.hasFDerivAt.comp (φ x)
      ((hasFDerivAt_id (φ x)).sub_const (φ x))).const_add v.1)
  refine ⟨g,contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const)),Prod.ext ?_ ?_⟩
  · simp [scalarJet,g,φ]
  · funext a
    change fderiv ℝ (g ∘ φ) x _=v.2 a
    rw [(dg.comp x diff.hasFDerivAt).fderiv]
    change covector v.2 (P (A (EuclideanSpace.single a 1)))=v.2 a
    have inv (w : Site δ) : P (A w)=w := DFunLike.congr_fun hP w
    rw [inv,covector_single]

private theorem scalarJet_congr {f g : Site δ → ℝ} {x : Site δ} (h : f =ᶠ[𝓝 x] g) :
    scalarJet f x=scalarJet g x := by
  simp only [scalarJet,h.eq_of_nhds,h.fderiv_eq]

private def pullback (m : Embeddings C (Site d)) (Y : Site d → Site d) (hY : ContDiff ℝ ∞ Y) :
    Map C (Site d) where
  f x := Y (m.val.f x)
  smooth i := hY.comp_contDiffOn (m.val.smooth i)

theorem sphere_surjective [Fintype J] (m : Embeddings C (Site d)) (a : J → I)
    (u : J → Site δ) (src : ∀ j, u j∈(C (a j)).source)
    (distinct : Injective (fun j => coord m.val (a j) (u j)))
    (c : Site d) (rad : ∀ j, coord m.val (a j) (u j) ≠ c) :
    Surjective (fun Y : Map C (Site d) => fun j => sphereVariation m (a j) (u j) c Y) := by
  classical
  intro v
  choose g hg hv using fun j => affine_extension m (a j) (u j) (src j) (v j)
  let p j := coord m.val (a j) (u j)
  obtain ⟨W,hW,hgerm⟩ := SmoothSpherePerturbations.prescribe 𝓘(ℝ,Site d) p distinct
    id contMDiff_id c 0 rad (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
    g (fun j => (hg j).contMDiff.contMDiffOn)
  let Y := pullback m W hW.contDiff
  refine ⟨Y, funext fun j => ?_⟩
  let φ := coord m.val (a j)
  have tend : Tendsto φ (𝓝 (u j)) (𝓝 (p j)) :=
    ((m.val.smooth (a j)).contDiffAt ((C (a j)).open_source.mem_nhds (src j))).continuousAt
  have eq : (fun z => 2*⟪φ z-c,coord Y (a j) z⟫_ℝ) =ᶠ[𝓝 (u j)] g j ∘ φ := by
    filter_upwards [tend.eventually (hgerm j)] with z he
    exact ((SubcriticalSecantsJets.constraint_derivatives (φ z) c 0 (W (φ z)) 0 0).1.deriv).symm.trans he
  exact (scalarJet_congr eq).trans (hv j)

theorem radial_of_two [Nontrivial J] (p : J → Site d) (distinct : Injective p)
    (c : Site d) (R : ℝ) (equidistant : ∀ j, ‖p j-c‖^2=R^2) (j : J) : p j ≠ c := by
  intro he
  obtain ⟨i,ne⟩ := exists_ne j
  have hz := equidistant j
  rw [he,sub_self,norm_zero,zero_pow (by decide)] at hz
  have ni : ‖p i-c‖=0 := by nlinarith [equidistant i]
  exact ne (distinct ((sub_eq_zero.mp (norm_eq_zero.mp ni)).trans he.symm))

variable {r : ℕ}

def twoVariation (m : Embeddings C (Site d)) (a : Fin (r+1) → I) (b : Fin 2 → I)
    (z : Two δ r d) (Y : Map C (Site d)) : TwoTests δ r :=
  (fun j => sphereVariation m (a j) (z.1.1 j) z.2.2.1 Y,
   fun j => sphereVariation m (b j) (z.2.1 j) z.2.2.1 Y)

theorem two_surjective (m : Embeddings C (Site d)) (a : Fin (r+1) → I) (b : Fin 2 → I)
    (z : Two δ r d) (ha : ∀ j, z.1.1 j∈(C (a j)).source)
    (hb : ∀ j, z.2.1 j∈(C (b j)).source)
    (sep : Injective (Sum.elim (fun j => coord m.val (a j) (z.1.1 j))
      (fun j => coord m.val (b j) (z.2.1 j))))
    (zeros : twoTests (fun j => coord m.val (a j)) (fun j => coord m.val (b j)) z=0) :
    Surjective (twoVariation m a b z) := by
  let i := Sum.elim a b
  let u := Sum.elim z.1.1 z.2.1
  let p j := coord m.val (i j) (u j)
  have hp : p=Sum.elim (fun j => coord m.val (a j) (z.1.1 j))
      (fun j => coord m.val (b j) (z.2.1 j)) := by funext j; cases j <;> rfl
  have hi : Injective p := hp ▸ sep
  have hs (j) : u j∈(C (i j)).source := by cases j with | inl j => exact ha j | inr j => exact hb j
  have equi (j) : ‖p j-z.2.2.1‖^2=z.2.2.2^2 := by
    cases j with
    | inl j => exact sub_eq_zero.mp (congrArg (fun q : TwoTests δ r => (q.1 j).1) zeros)
    | inr j => exact sub_eq_zero.mp (congrArg (fun q : TwoTests δ r => (q.2 j).1) zeros)
  intro v
  obtain ⟨Y,hY⟩ := sphere_surjective m i u hs hi z.2.2.1 (radial_of_two p hi _ _ equi)
    (Sum.elim v.1 v.2)
  exact ⟨Y,Prod.ext (funext fun j => congrFun hY (Sum.inl j))
    (funext fun j => congrFun hY (Sum.inr j))⟩

theorem sphere_plane_surjective [Fintype J] [Nontrivial J] (m : Embeddings C (Site d))
    (a : J → I) (u : J → Site δ) (src : ∀ j, u j∈(C (a j)).source)
    (distinct : Injective (fun j => coord m.val (a j) (u j)))
    (c ν : Site d) (normal : ν≠0) (R h : ℝ)
    (sphere : ∀ j, ‖coord m.val (a j) (u j)-c‖^2=R^2)
    (plane : ∀ j, ⟪ν,coord m.val (a j) (u j)⟫_ℝ=h) :
    Surjective (fun Y : Map C (Site d) => fun j =>
      (sphereVariation m (a j) (u j) c Y,planeVariation (a j) (u j) ν Y)) := by
  classical
  intro v
  choose f hf fv using fun j => affine_extension m (a j) (u j) (src j) (v j).1
  choose g hg gv using fun j => affine_extension m (a j) (u j) (src j) (v j).2
  let p j := coord m.val (a j) (u j)
  let n := ‖ν‖⁻¹ • ν
  have hn : ‖ν‖≠0 := norm_ne_zero_iff.mpr normal
  have unit : ‖n‖=1 := by simp [n,norm_smul,hn]
  have rank (j : J) : LinearIndependent ℝ ![p j-c,n] := by
    obtain ⟨i,ne⟩ := exists_ne j
    apply SubcriticalSecantsJets.radial_independent unit (distinct.ne ne.symm)
    · change ⟪‖ν‖⁻¹ • ν,p j⟫_ℝ=⟪‖ν‖⁻¹ • ν,p i⟫_ℝ
      simp only [real_inner_smul_left, p, plane]
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      exact (sphere j).trans (sphere i).symm
  obtain ⟨W,hW,germs⟩ := SmoothSpherePerturbations.prescribe_pair 𝓘(ℝ,Site d) p distinct
    id contMDiff_id c n R h unit rank (fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => mem_univ _) f (fun j x => (g j x)/‖ν‖)
    (fun j => (hf j).contMDiff.contMDiffOn) (fun j => ((hg j).div_const _).contMDiff.contMDiffOn)
  let Y := pullback m W hW.contDiff
  refine ⟨Y,funext fun j => ?_⟩
  let φ := coord m.val (a j)
  have tend : Tendsto φ (𝓝 (u j)) (𝓝 (p j)) :=
    ((m.val.smooth (a j)).contDiffAt ((C (a j)).open_source.mem_nhds (src j))).continuousAt
  have eq : ∀ᶠ x in 𝓝 (u j), 2*⟪φ x-c,coord Y (a j) x⟫_ℝ=f j (φ x) ∧
        ⟪ν,coord Y (a j) x⟫_ℝ=g j (φ x) := by
    filter_upwards [tend.eventually (germs j)] with x he
    have t := SubcriticalSecantsJets.constraint_derivatives (φ x) c n (W (φ x)) R h
    refine ⟨t.1.deriv.symm.trans he.1,?_⟩
    have val := t.2.deriv.symm.trans he.2
    change ⟪‖ν‖⁻¹ • ν,W (φ x)⟫_ℝ=g j (φ x)/‖ν‖ at val
    rw [real_inner_smul_left] at val
    change ⟪ν,W (φ x)⟫_ℝ=g j (φ x)
    field_simp at val
    exact val
  exact Prod.ext ((scalarJet_congr (eq.mono fun _ a => a.1)).trans (fv j))
    ((scalarJet_congr (eq.mono fun _ a => a.2)).trans (gv j))

end Crossings.GlobalIncidenceFields
