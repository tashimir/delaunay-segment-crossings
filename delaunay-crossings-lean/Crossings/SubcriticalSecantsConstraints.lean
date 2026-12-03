-- The sphere and supporting-plane incidence in a normalized parameter chart.
import Crossings.SubcriticalSecantsIncidence

noncomputable section

namespace Crossings.SubcriticalSecantsConstraints

open Set Filter Function Module MeasureTheory MeasureTheory.Measure Crossings.Secant
open scoped NNReal ENNReal ContDiff Topology InnerProductSpace

abbrev Config (δ r d : ℕ) := Parameters δ r × Site (2*d)
abbrev Constraints (δ r : ℕ) := Fin (r+1) → ((ℝ × (Fin δ → ℝ)) × (ℝ × (Fin δ → ℝ)))

structure SpherePlaneChart (d : ℕ) where
  center : Site (2*d) → Site d
  normal : Site (2*d) → Site d
  offset : Site (2*d) → ℝ
  radius : Site (2*d) → ℝ

variable {δ r d : ℕ}

def equations (φ : Fin (r+1) → Site δ → Site d) (G : SpherePlaneChart d)
    (z : Config δ r d) (i : Fin (r+1)) : (ℝ × (Fin δ → ℝ)) × (ℝ × (Fin δ → ℝ)) :=
  let u := z.1.1 i
  let p := φ i u
  let t := z.2
  let v (a : Fin δ) := fderiv ℝ (φ i) u (EuclideanSpace.single a 1)
  ((‖p-G.center t‖^2-(G.radius t)^2, fun a => 2*⟪p-G.center t,v a⟫_ℝ),
   (⟪G.normal t,p⟫_ℝ-G.offset t, fun a => ⟪G.normal t,v a⟫_ℝ))

def query (φ : Fin (r+1) → Site δ → Site d) (z : Config δ r d) : Site d :=
  secantMap φ z.1

theorem equations_zero_of_contacts {φ : Fin (r+1) → Site δ → Site d} {G : SpherePlaneChart d}
    {z : Config δ r d}
    (sphere : ∀ i, ‖φ i (z.1.1 i)-G.center z.2‖=G.radius z.2)
    (plane : ∀ i, ⟪G.normal z.2,φ i (z.1.1 i)⟫_ℝ=G.offset z.2)
    (tang : ∀ i (v : Site δ),
      ⟪φ i (z.1.1 i)-G.center z.2,fderiv ℝ (φ i) (z.1.1 i) v⟫_ℝ=0 ∧
      ⟪G.normal z.2,fderiv ℝ (φ i) (z.1.1 i) v⟫_ℝ=0) : equations φ G z=0 := by
  funext i
  ext a <;> simp [equations,sphere,plane,(tang _ _).1,(tang _ _).2]

private theorem dimensions :
    finrank ℝ (Config δ r d) - finrank ℝ (Constraints δ r) =
      2*d-(r+1)*(δ+1)-1 := by
  simp only [Config,Constraints,finrank_prod,Module.finrank_pi_fintype,
    Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Finset.sum_const,
    smul_eq_mul,Nat.mul_one,finrank_euclideanSpace]
  simp [Nat.mul_add,Nat.add_mul]
  omega

theorem query_dimH {φ : Fin (r+1) → Site δ → Site d} {G : SpherePlaneChart d}
    {S : Set (Config δ r d)} (level : ∀ z ∈ S, equations φ G z=0)
    (regular : ∀ z ∈ S, ContDiffAt ℝ 1 (equations φ G) z ∧ Surjective (fderiv ℝ (equations φ G) z))
    (charts : ∀ z ∈ S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i)) :
    dimH (query φ '' S) ≤ ((2*d-(r+1)*(δ+1)-1:ℕ):ℝ≥0∞) := by
  rw [← dimensions]
  apply SubcriticalSecantsIncidence.projected_fiber_dimH level regular
  exact fun z hz => (contDiffAt_secantMap (charts z hz)).comp z contDiffAt_fst

theorem query_null {φ : Fin (r+1) → Site δ → Site d} {G : SpherePlaneChart d}
    {S : Set (Config δ r d)} (level : ∀ z ∈ S, equations φ G z=0)
    (regular : ∀ z ∈ S, ContDiffAt ℝ 1 (equations φ G) z ∧ Surjective (fderiv ℝ (equations φ G) z))
    (charts : ∀ z ∈ S, ∀ i, ContDiffAt ℝ 1 (φ i) (z.1.1 i))
    (ambient : 2≤d) (supercritical : d<(r+1)*(δ+1)) :
    μH[((d-1:ℕ):ℝ)] (query φ '' S)=0 := by
  have ht : 2*d-(r+1)*(δ+1)-1<d-1 := by omega
  have hh := (query_dimH level regular charts).trans_lt
    (show ((2*d-(r+1)*(δ+1)-1 : ℕ):ℝ≥0∞) < (d-1:ℕ) by exact_mod_cast ht)
  exact hausdorffMeasure_of_dimH_lt (d:=((d-1:ℕ):ℝ≥0)) (by exact_mod_cast hh)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

theorem ae_query_null (Φ : P → Fin (r+1) → Site δ → Site d) (G : SpherePlaneChart d)
    (S : Set (P × Config δ r d)) (level : ∀ z ∈ S, equations (Φ z.1) G z.2=0)
    (total : ∀ z ∈ S, let f := fun u : P × Config δ r d => equations (Φ u.1) G u.2
      ContDiffAt ℝ ∞ f z ∧ Surjective (fderiv ℝ f z))
    (charts : ∀ z ∈ S, ∀ i, ContDiffAt ℝ 1 (Φ z.1 i) (z.2.1.1 i))
    (ambient : 2≤d) (supercritical : d<(r+1)*(δ+1))
    (μ : Measure P) [μ.IsAddHaarMeasure] :
    ∀ᵐ p : P ∂μ, μH[((d-1:ℕ):ℝ)] (query (Φ p) '' {x | (p,x)∈S})=0 := by
  let f (u : P × Config δ r d) := equations (Φ u.1) G u.2
  have ha := SubcriticalSecantsIncidence.ae_regular_slices (f:=f) level total μ
  filter_upwards [ha] with p hp
  refine query_null (fun x hx => level (p,x) hx) (fun x hx => ⟨?_,hp x hx⟩)
    (fun x hx => charts (p,x) hx) ambient supercritical
  exact ((total (p,x) hx).1.of_le (m:=1) (by simp)).comp x
    (show ContDiffAt ℝ 1 (fun y : Config δ r d => (p,y)) x by fun_prop)

end Crossings.SubcriticalSecantsConstraints
