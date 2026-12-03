-- Deterministic witnesses, positive sampling mass and localization on the regular slice of a compact embedded manifold.
import Crossings.SliceWitnessFamily
import Crossings.SliceLocalization

noncomputable section

namespace Crossings.SliceWindowLemma

open Set Metric MeasureTheory Crossings.SupportSlopes Crossings.SliceWindow
open Crossings.RegularManifold Crossings.ChartMass Crossings.SliceLocalization
open scoped Topology InnerProductSpace

variable {E U W Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

def Good (x : E →L[ℝ] ℝ) (y : E →L[ℝ] U) (H : E→ℝ) (V : Set E) (ν : Measure V)
    (I : Set ℝ) (q : E) (t ρ D c : ℝ) (J : ℕ) : Prop :=
  ∃ P : Finset (Set V), P.card ≤ J ∧
    (∀ A∈P, MeasurableSet A ∧ c*t ≤ ν.real A ∧ ∀ p∈A, x (p:E) ∈ I) ∧
    ∀ S : Set E, S.Finite → S ⊆ V → (∀ A∈P, ∃ p∈A, (p:E)∈S) →
      box x.toLinearMap y.toLinearMap q ρ t ⊆ interior (convexHull ℝ S) ∧
      ∀ φ : Plane E, IsSupport S H φ → (cell S H φ ∩ box x.toLinearMap y.toLinearMap q ρ t).Nonempty →
        ∀ p ∈ contacts S H φ, |x p-x q| ≤ D*t

omit [BorelSpace E] in
theorem Good.mono {x : E →L[ℝ] ℝ} {y : E →L[ℝ] U} {H : E→ℝ} {V : Set E} {ν : Measure V}
    {I : Set ℝ} {q : E} {t ρ D c ρ' D' c' : ℝ} {J J' : ℕ}
    (g : Good x y H V ν I q t ρ D c J) (ht : 0≤t)
    (hr : ρ'≤ρ) (hD : D≤D') (hc : c'≤c) (hJ : J≤J') : Good x y H V ν I q t ρ' D' c' J' := by
  obtain ⟨P,card,mass,geom⟩ := g
  refine ⟨P,card.trans hJ,fun A hA => ⟨(mass A hA).1, (mul_le_mul_of_nonneg_right hc ht).trans
    (mass A hA).2.1,(mass A hA).2.2⟩,?_⟩
  intro S hs sub hit
  have inc : box x.toLinearMap y.toLinearMap q ρ' t ⊆ box x.toLinearMap y.toLinearMap q ρ t :=
    fun p hp => ⟨hp.1.trans (mul_le_mul_of_nonneg_right hr ht),hp.2.trans hr⟩
  obtain ⟨enc,narrow⟩ := geom S hs sub hit
  exact ⟨inc.trans enc, fun φ hφ hc' p hp => (narrow φ hφ (hc'.mono (inter_subset_inter_right _ inc)) p hp).trans
    (mul_le_mul_of_nonneg_right hD ht)⟩

omit [BorelSpace E] in
theorem Good.changeMeasure {x : E →L[ℝ] ℝ} {y : E →L[ℝ] U} {H : E→ℝ} {V : Set E}
    {μ ν : Measure V} {I : Set ℝ} {q : E} {t ρ D c β : ℝ} {J : ℕ}
    (g : Good x y H V μ I q t ρ D c J) (hb : 0≤β)
    (lower : ∀ A : Set V, MeasurableSet A → (∀ p∈A, x (p:E)∈I) → β*μ.real A ≤ ν.real A) :
    Good x y H V ν I q t ρ D (β*c) J := by
  obtain ⟨P,card,mass,geom⟩ := g
  refine ⟨P,card,?_,geom⟩
  intro A ha
  obtain ⟨meas,lowerA,strip⟩ := mass A ha
  exact ⟨meas,by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left lowerA hb).trans (lower A meas strip),strip⟩

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "Hm" => μH[(Module.finrank ℝ (ℝ×W):ℝ)]

omit [FiniteDimensional ℝ E] in
theorem local_window_uniform {V Q : Set E} {I : Set ℝ} (x : E →L[ℝ] ℝ) (y : E →L[ℝ] U) (e : E)
    (hx : ∀ p, x p=⟪e,p⟫_ℝ) (hinj : Function.Injective (x.toLinearMap.prod y.toLinearMap))
    (sectionMap : U →L[ℝ] E) (flat : ∀ w, x (sectionMap w)=0) (rightInv : ∀ w, y (sectionMap w)=w)
    (Vcompact : IsCompact V) (Qcompact : IsCompact Q) (inside : Q ⊆ interior (convexHull ℝ V))
    (openI : IsOpen I) (QI : x '' Q ⊆ I) {l r : ℝ} (levels : I ⊆ Ioo l r)
    (rangeV : ∀ p ∈ V, x p ∈ Icc l r)
    (fills : ∀ q∈Q, ∀ p∈convexHull ℝ V, x p=x q → p ∈ convexHull ℝ {a∈V | x a=x q})
    (charts : ∀ p:V, x p∈I → ∃ c : PatchChart (ℝ×W) V, p ∈ c.parametrization.target ∧
      ∀ z ∈ c.parametrization.source, x (c.parametrization z:E)=z.1)
    {m M : ℝ} (hm : 0<m)
    (ν : Measure V) {densityLo : ℝ} (density : 0<densityLo)
    (law : ∀ A : Set V, MeasurableSet A → (∀ p∈A, x (p:E)∈I) → densityLo*(Hm : Measure V).real A ≤ ν.real A) :
    ∀ q₀∈Q, ∃ N : Set E, IsOpen N ∧ q₀∈N ∧
      ∃ ρ > (0:ℝ), ∃ D > (0:ℝ), ∃ τ > (0:ℝ), ∃ c > (0:ℝ), ∃ J : ℕ,
        ∀ q∈N, q∈Q → ∀ t : ℝ, 0<t → t≤τ → ∀ h : ℝ→ℝ, ContDiffOn ℝ 2 h (Icc l r) →
          (∀ z∈Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M) →
          Good x y (fun p => h (x p)) V ν I q t ρ D c J := by
  intro q₀ hq₀
  have xmem (q : E) (hq : q ∈ Q) : x q ∈ I := QI (mem_image_of_mem x hq)
  obtain ⟨F,phys,r₀,hr₀,disk⟩ := Crossings.SliceFrame.physical_frame x.toLinearMap y.toLinearMap
    sectionMap flat rightInv (inside hq₀) (fills q₀ hq₀)
  let R := min 1 r₀
  have hR : 0<R := lt_min zero_lt_one hr₀
  have R₁ : R≤1 := min_le_left ..
  have hull : closedBall 0 R ⊆ convexHull ℝ (F:Set U) := (closedBall_subset_closedBall (min_le_right ..)).trans disk
  have witnesses (w:U) (hw:w∈F) : ∃ p:V, x p=x q₀ ∧ y p-y q₀=w := by
    obtain ⟨p,hp,one,two⟩ := phys w hw
    exact ⟨⟨p,hp⟩,one,two⟩
  obtain ⟨N,openN,memN,τ,hτ,c,hc,P⟩ := Crossings.SliceWitnessFamily.local_family q₀ x y F witnesses
    (fun p hsame => charts p (hsame ▸ xmem q₀ hq₀)) openI (xmem q₀ hq₀)
    (show 0<R/4 by positivity) (show R/4≤1 by linarith)
  let f (z:E×E) := ‖y z.1-y z.2‖
  obtain ⟨B,hB⟩ := ((Vcompact.prod Qcompact).image (f:=f) (by dsimp [f]; fun_prop)).bddAbove
  obtain ⟨D,hD,prop⟩ := occupied_rows_uniform x.toLinearMap y.toLinearMap e hx hinj x.continuous y.continuous
    (l:=l) (r:=r) (M:=M) hm hR R₁ (show 0≤max 0 B from le_max_left ..)
  refine ⟨N,openN,memN,R/4,by positivity,D,hD,τ,hτ,densityLo*c,mul_pos density hc,2*F.card,?_⟩
  intro q qN qQ t ht hτt h regular bounds
  obtain ⟨Ps,card,ms,occ⟩ := P q qN t ht hτt
  refine ⟨Ps,card,?_,?_⟩
  · intro A hA
    obtain ⟨meas,lower,strip⟩ := ms A hA
    exact ⟨meas,by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left lower density.le).trans (law A meas strip),strip⟩
  · intro S hfin sub hit
    apply prop h regular bounds q (levels (xmem q qQ)) ht S hfin _ (F:Set U) hull (occ S hit)
    intro p hp
    exact ⟨rangeV _ (sub hp),(hB (mem_image_of_mem f (show (p,q)∈V×ˢQ from ⟨sub hp,qQ⟩))).trans (le_max_right ..)⟩

omit [FiniteDimensional ℝ E] in
theorem local_window {V Q : Set E} {I : Set ℝ} (x : E →L[ℝ] ℝ) (y : E →L[ℝ] U) (e : E)
    (hx : ∀ p, x p=⟪e,p⟫_ℝ) (hinj : Function.Injective (x.toLinearMap.prod y.toLinearMap))
    (sectionMap : U →L[ℝ] E) (flat : ∀ w, x (sectionMap w)=0) (rightInv : ∀ w, y (sectionMap w)=w)
    (Vcompact : IsCompact V) (Qcompact : IsCompact Q) (inside : Q ⊆ interior (convexHull ℝ V))
    (openI : IsOpen I) (QI : x '' Q ⊆ I) {l r : ℝ} (levels : I ⊆ Ioo l r)
    (rangeV : ∀ p ∈ V, x p ∈ Icc l r)
    (fills : ∀ q∈Q, ∀ p∈convexHull ℝ V, x p=x q → p ∈ convexHull ℝ {a∈V | x a=x q})
    (charts : ∀ p:V, x p∈I → ∃ c : PatchChart (ℝ×W) V, p ∈ c.parametrization.target ∧
      ∀ z ∈ c.parametrization.source, x (c.parametrization z:E)=z.1)
    (h : ℝ→ℝ) {m M : ℝ} (regular : ContDiffOn ℝ 2 h (Icc l r)) (hm : 0<m)
    (bounds : ∀ z∈Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M)
    (ν : Measure V) {densityLo : ℝ} (density : 0<densityLo)
    (law : ∀ A : Set V, MeasurableSet A → (∀ p∈A, x (p:E)∈I) → densityLo*(Hm : Measure V).real A ≤ ν.real A) :
    ∀ q₀∈Q, ∃ N : Set E, IsOpen N ∧ q₀∈N ∧
      ∃ ρ > (0:ℝ), ∃ D > (0:ℝ), ∃ τ > (0:ℝ), ∃ c > (0:ℝ), ∃ J : ℕ,
        ∀ q∈N, q∈Q → ∀ t : ℝ, 0<t → t≤τ → Good x y (fun p => h (x p)) V ν I q t ρ D c J := by
  intro q₀ hq₀
  obtain ⟨N,hN,hq,ρ,hρ,D,hD,τ,hτ,c,hc,J,ok⟩ := local_window_uniform x y e hx hinj
    sectionMap flat rightInv Vcompact Qcompact inside openI QI levels rangeV fills charts (M:=M) hm
    ν density law q₀ hq₀
  exact ⟨N,hN,hq,ρ,hρ,D,hD,τ,hτ,c,hc,J,fun q h1 h2 t h3 h4 => ok q h1 h2 t h3 h4 h regular bounds⟩

end Crossings.SliceWindowLemma
