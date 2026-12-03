-- The compact slice-window lemma in standard Euclidean coordinates.
import Crossings.SliceWindowLemma
import Crossings.SliceCompact

noncomputable section

namespace Crossings.SliceWindowTheorem

open Set Metric MeasureTheory Crossings Crossings.RegularManifold Crossings.ChartMass
open Crossings.SliceWindowLemma Crossings.Secant
open scoped InnerProductSpace Topology ENNReal

def axis {d : ℕ} : Site (d+1) →L[ℝ] ℝ := EuclideanSpace.proj 0

def transverse {d : ℕ} : Site (d+1) →L[ℝ] Site d := LinearMap.toContinuousLinearMap
  { toFun := fun p => WithLp.toLp 2 (fun i:Fin d => p i.succ)
    map_smul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

private def incl {d : ℕ} : Site d →L[ℝ] Site (d+1) := LinearMap.toContinuousLinearMap
  { toFun := fun p => WithLp.toLp 2 (Fin.cons 0 (fun i => p i))
    map_smul' := by intro c p; ext i; refine Fin.cases ?_ (fun _ => rfl) i; simp
    map_add' := by intro p q; ext i; refine Fin.cases ?_ (fun _ => rfl) i; simp }

private theorem coords_inj {d : ℕ} : Function.Injective ((axis (d:=d)).toLinearMap.prod transverse.toLinearMap) := by
  intro p q h
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg Prod.fst h
  · exact congrArg (fun w : ℝ×Site d => w.2 j) h

theorem slice_window_uniform {d k : ℕ} {ι : Type*} {V Q : Set (Site (d+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site (k+1)) V ι) (Vcompact : IsCompact V)
    (Qcompact : IsCompact Q) (inside : Q ⊆ interior (convexHull ℝ V))
    {l r : ℝ} (rangeV : ∀ p∈V, axis p ∈ Icc l r)
    (submersion : ∀ p:V, axis (p:Site (d+1)) ∈ Ioo l r →
      ∃ u∈tangent V (p:Site (d+1)), axis u≠0)
    (fills : ∀ v∈Ioo l r, (convexHull ℝ V) ∩ {p | axis p=v} =
      convexHull ℝ {p∈V | axis p=v})
    {I : Set ℝ} (openI : IsOpen I) (QI : (axis (d:=d)) '' Q ⊆ I) (levels : I⊆Ioo l r)
    {m M densityLo densityHi : ℝ} (hm : 0<m) (lo : 0<densityLo) (hi : 0<densityHi) :
    ∃ ρ > (0:ℝ), ∃ D > (0:ℝ), ∃ τ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ J : ℕ,
      ∀ (h : ℝ→ℝ), ContDiffOn ℝ 2 h (Icc l r) →
      (∀ z∈Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M) →
      ∀ ν : Measure V, (∀ A : Set V, MeasurableSet A → (∀ p∈A, axis (p:Site (d+1))∈I) →
        let H := (μH[((k+1:ℕ):ℝ)] : Measure V)
        densityLo*(H.real A/H.real univ) ≤ ν.real A ∧ ν.real A ≤ densityHi*(H.real A/H.real univ)) →
      ∀ q∈Q, ∀ t : ℝ, 0<t → t≤τ →
        Good axis transverse (fun p => h (axis p)) V ν I q t ρ D c J ∧
        let B := {p:V | |axis (p:Site (d+1))-axis q|≤D*t}
        (∀ p∈B, axis (p:Site (d+1))∈I) ∧ ν.real B ≤ C*t := by
  let H := (μH[((k+1:ℕ):ℝ)] : Measure V)
  let A := (axis (d:=d))
  let ax (p:V) := A (p:Site (d+1))
  let e : Site (d+1) := WithLp.toLp 2 (Fin.cons 1 (fun _:Fin d => (0:ℝ)))
  have hx (p:Site (d+1)) : A p=⟪e,p⟫_ℝ := by
    simp [A,axis,e,PiLp.inner_apply,Fin.sum_univ_succ]
  let : CompactSpace V := isCompact_iff_compactSpace.mp Vcompact
  have dim : Module.finrank ℝ (Site (k+1))=1+Module.finrank ℝ (Site k) := by simp [Site,Nat.add_comm]
  have hd : Module.finrank ℝ (ℝ× Site k)=k+1 := by
    simp [Module.finrank_prod,Site,Nat.add_comm]
  have charts (p:V) (hp : ax p ∈ I) : ∃ c : PatchChart (ℝ×Site k) V, p ∈ c.parametrization.target ∧
      ∀ z ∈ c.parametrization.source, ax (c.parametrization z)=z.1 :=
    Crossings.SliceSubmersion.of_tangent atlas A dim p (submersion p (levels hp))
  obtain ⟨cc,cover⟩ := embedded_chart_cover (E:=Site (k+1)) (V:=V) (by
    intro p
    obtain ⟨i,hi'⟩ := atlas.cover p
    have src := (atlas.chart i).map_target hi'
    exact ⟨atlas.chart i,hi',((atlas.smooth i).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
      ((atlas.chart i).open_source.mem_nhds src),atlas.immersion i _ src⟩)
  obtain ⟨pos,fin⟩ := total_mass_pos_finite cc (fun p => ⟨p,cover p⟩)
  have hVol : 0 < H.real univ := by
    simpa only [H,measureReal_def,Site,finrank_euclideanSpace_fin] using ENNReal.toReal_pos pos.ne' fin.ne
  have framed (q) (hq:q∈Q) (p) (hp:p∈convexHull ℝ V) (hsame:A p=A q) :
      p∈convexHull ℝ {a∈V | A a=A q} := by
    rw [←fills (A q) (levels (QI (mem_image_of_mem A hq)))]
    exact ⟨hp,hsame⟩
  let pred (q : Site (d+1)) (t ρ D c : ℝ) (J : ℕ) :=
    ∀ h:ℝ→ℝ, ContDiffOn ℝ 2 h (Icc l r) →
    (∀ z∈Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M) →
    Good A transverse (fun p => h (A p)) V H I q t ρ D c J
  have localW := local_window_uniform A transverse e hx coords_inj incl (fun _ => rfl) (fun _ => rfl)
    Vcompact Qcompact inside openI QI levels rangeV framed charts (M:=M) hm H zero_lt_one (by
      intro T meas fit
      rw [hd, one_mul])
  obtain ⟨ρ,hρ,D,hD,τ,hτ,c,hc,J,win⟩ := Crossings.SliceCompact.uniform Qcompact pred (by
    intro q t ρ D c J ρ' D' c' J' ht _ hρ hD _ hc hJ g
    exact fun h hs bounds => (g h hs bounds).mono ht.le hρ hD hc hJ) (by
      intro q₀ hq₀
      obtain ⟨N,hN,hn,ρ,hρ,D,hD,τ,hτ,c,hc,J,ok⟩ := localW q₀ hq₀
      exact ⟨N,hN,hn,ρ,hρ,D,hD,τ,hτ,c,hc,J,fun p hp => ok p hp.1 hp.2⟩)
  have cont : Continuous ax := A.continuous.comp continuous_subtype_val
  obtain ⟨K,hK,b,hb,belt⟩ := Crossings.SliceProductMass.regular_strip_belt_mass
    ax cont openI (Qcompact.image A.continuous) QI charts
  let C := densityHi/H.real univ*(K*D)
  have hC : 0<C := mul_pos (div_pos hi hVol) (mul_pos hK hD)
  refine ⟨ρ,hρ,D,hD,min τ (b/D),lt_min hτ (div_pos hb hD),densityLo/H.real univ*c,
    mul_pos (div_pos lo hVol) hc,C,hC,J,?_⟩
  intro h regular bounds ν law q hq t ht ht₀
  have lower (T : Set V) (hT:MeasurableSet T) (strip:∀ p∈T, ax p∈I) : densityLo/H.real univ*H.real T ≤ ν.real T := by
    calc
      densityLo/H.real univ*H.real T = densityLo*(H.real T/H.real univ) := by ring
      _ ≤ _ := (law T hT strip).1
  refine ⟨(win q hq t ht (ht₀.trans (min_le_left ..)) h regular bounds).changeMeasure
    (div_pos lo hVol).le lower,?_⟩
  have dt : D*t≤b := (mul_comm D t) ▸ (le_div_iff₀ hD).mp (ht₀.trans (min_le_right ..))
  let B := {p:V | |ax p-A q|≤D*t}
  have bound := belt (A q) (mem_image_of_mem A hq) (D*t) ⟨(mul_pos hD ht).le,dt⟩
  have sub : ∀p∈B, ax p∈I := fun p hp => bound.1 hp
  have meas : MeasurableSet B := (isClosed_le (cont.sub continuous_const).abs continuous_const).measurableSet
  have mH : H.real B ≤ K*(D*t) := by simpa only [hd,H] using bound.2.2
  refine ⟨sub,?_⟩
  calc
    ν.real B ≤ densityHi*(H.real B/H.real univ) := (law B meas sub).2
    _ = densityHi/H.real univ*H.real B := by ring
    _ ≤ densityHi/H.real univ*(K*(D*t)) := mul_le_mul_of_nonneg_left mH (div_pos hi hVol).le
    _ = C*t := by dsimp [C]; ring

theorem slice_window {d k : ℕ} {ι : Type*} {V Q : Set (Site (d+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site (k+1)) V ι) (Vcompact : IsCompact V)
    (Qcompact : IsCompact Q) (inside : Q ⊆ interior (convexHull ℝ V))
    {l r : ℝ} (rangeV : ∀ p∈V, axis p ∈ Icc l r)
    (submersion : ∀ p:V, axis (p:Site (d+1)) ∈ Ioo l r →
      ∃ u∈tangent V (p:Site (d+1)), axis u≠0)
    (fills : ∀ v∈Ioo l r, (convexHull ℝ V) ∩ {p | axis p=v} =
      convexHull ℝ {p∈V | axis p=v})
    {I : Set ℝ} (openI : IsOpen I) (QI : (axis (d:=d)) '' Q ⊆ I) (levels : I⊆Ioo l r)
    (h : ℝ→ℝ) {m M : ℝ} (regular : ContDiffOn ℝ 2 h (Icc l r)) (hm : 0<m)
    (bounds : ∀ z∈Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M)
    (ν : Measure V) {densityLo densityHi : ℝ} (lo : 0<densityLo) (hi : 0<densityHi)
    (law : ∀ A : Set V, MeasurableSet A → (∀ p∈A, axis (p:Site (d+1))∈I) →
      let H := (μH[((k+1:ℕ):ℝ)] : Measure V)
      densityLo*(H.real A/H.real univ) ≤ ν.real A ∧ ν.real A ≤ densityHi*(H.real A/H.real univ)) :
    ∃ ρ > (0:ℝ), ∃ D > (0:ℝ), ∃ τ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ J : ℕ,
      ∀ q∈Q, ∀ t : ℝ, 0<t → t≤τ →
        Good axis transverse (fun p => h (axis p)) V ν I q t ρ D c J ∧
        let B := {p:V | |axis (p:Site (d+1))-axis q|≤D*t}
        (∀ p∈B, axis (p:Site (d+1))∈I) ∧ ν.real B ≤ C*t := by
  obtain ⟨ρ,hρ,D,hD,τ,hτ,c,hc,C,hC,J,win⟩ := slice_window_uniform atlas Vcompact Qcompact inside
    rangeV submersion fills openI QI levels (M:=M) hm lo hi
  exact ⟨ρ,hρ,D,hD,τ,hτ,c,hc,C,hC,J,win h regular bounds ν law⟩

end Crossings.SliceWindowTheorem
