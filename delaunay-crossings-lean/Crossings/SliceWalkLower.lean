-- The lower first moment from successful, axially separated query points.
import Crossings.SliceAxialMarks
import Crossings.SliceWalkUpper
import Crossings.SliceFacetAvoidance
import Crossings.SliceSimplexInterior

noncomputable section

namespace Crossings.SliceWalkLower

open Set Metric MeasureTheory Crossings.SupportSlopes Crossings.SegmentCount Crossings.Occupancy
open Crossings.SliceWindowLemma Crossings.WindowWalk Crossings.SliceWalkUpper Crossings.SliceAxialMarks

variable {E U : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem lower_of_windows_uniform [SecondCountableTopology E] {V Q : Set E} {I : Set ℝ} (x : E →L[ℝ] ℝ) (y : E →L[ℝ] U)
    (d : ℕ) {ρ D τ c : ℝ} {J : ℕ} (hr : 0<ρ) (hD : 0<D) (hτ : 0<τ) (hc : 0<c) :
    ∃ K > (0:ℝ), ∃ n₀ : ℕ, ∀ (H : E→ℝ) (ν : Measure V) [IsProbabilityMeasure ν],
    (∀ q∈Q, ∀ t : ℝ, 0<t → t≤τ → Good x y H V ν I q t ρ D c J) →
    ∀ (rule : Selection V H d) (n : ℕ), n₀≤n →
    (∀ q∈Q, ∀ᵐ ω ∂sampleLaw ν n, q∈interior (convexHull ℝ (range (points ω))) →
        ∃ z∈rule.cells n ω, q∈interior (region ω z)) →
    ∀ a b, segment ℝ a b ⊆ Q →
      K*(1+(n:ℝ)*|x b-x a|) ≤
      ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ a b)).card:ℝ)
        ∂sampleLaw ν n := by
  classical
  obtain ⟨m,hm,success⟩ := occupation_scale (X:=V) hc J
  let Dm := 3*D*m
  have dmpos : 0<Dm := by dsimp [Dm]; positivity
  refine ⟨1/(2*(1+Dm)),by positivity, max 1 ⌈m/τ⌉₊,?_⟩
  intro H ν _ good rule n hn cover a b seg
  have hn' : 0<n := (le_max_left 1 _).trans hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn'
  let t := m/n
  have ht : 0<t := div_pos hm hnR
  have small : t≤τ := (div_le_iff₀ hnR).mpr (by
    have h := (Nat.le_ceil (m/τ)).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn))
    linarith [(div_le_iff₀ hτ).mp h])
  obtain ⟨k,q,one,extent,onseg,spaced⟩ := marks x.toLinearMap a b
    (w:=3*D*t) (by positivity)
  choose P cards mass geometry using fun i => good (q i) (seg (onseg i)) t ht small
  choose B meas half occ using fun i => success ν n hn' (P i) (cards i)
    (fun A hA => ⟨(mass i A hA).1,(mass i A hA).2.1⟩)
  let count (ω : Fin n→V) := hits (rule.cells n ω) (fun z => interior (region ω z)) (segment ℝ a b)
  let M := sampleLaw ν n
  let Y (i : Fin k) := (B i).indicator (1 : (Fin n → V) → ℝ)
  have iy (i) : Integrable (Y i) M := (integrable_const _).indicator (meas i)
  have icount : Integrable (fun ω => ((count ω).card:ℝ)) M := by
    apply (integrable_const (Fintype.card (Finset (Fin n)):ℝ)).mono'
      (Crossings.SliceWalkUpper.interior_count_meas rule (segment ℝ a b)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    simpa only [Real.norm_eq_abs,Nat.abs_cast,Nat.cast_le] using (Finset.card_le_univ (count ω))
  have typical : ∀ᵐ ω ∂M, ∀ i : Fin k, q i∈interior (convexHull ℝ (range (points ω))) →
        ∃ z∈rule.cells n ω, q i∈interior (region ω z) :=
    ae_all_iff.mpr (fun i => cover (q i) (seg (onseg i)))
  have pointwise : ∀ᵐ ω ∂M, (∑ i, Y i ω) ≤ ((count ω).card:ℝ) := by
    filter_upwards [typical] with ω inside
    let goodMarks := Finset.univ.filter (fun i => ω∈B i)
    have chooseCell (i : goodMarks) :
        ∃ z∈count ω, ∀ j∈z, |x (points ω j)-x (q i.val)| ≤ D*t := by
      have ok : ω∈B i.val := (Finset.mem_filter.mp i.property).2
      have occupied (A : Set V) (hA : A∈P i.val) : ∃ w∈A, (w:E)∈range (points ω) := by
        obtain ⟨j,hj⟩ := occ i.val ω ok A hA
        exact ⟨_,hj,mem_range_self j⟩
      obtain ⟨enc,narrow⟩ := geometry i.val (range (points ω)) (finite_range _)
        (by rintro _ ⟨j,rfl⟩; exact (ω j).property) occupied
      have own : q i.val ∈ SliceWindow.box x.toLinearMap y.toLinearMap (q i.val) ρ t := by
        exact ⟨by simp [mul_nonneg hr.le ht.le],by simp [hr.le]⟩
      obtain ⟨z,zsel,hz⟩ := inside i.val (enc own)
      obtain ⟨φ,sup,all⟩ := rule.lower n ω z zsel
      have inc : region ω z ⊆ cell (range (points ω)) H φ := by
        apply convexHull_mono
        rintro p hp
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
        exact all j hj
      exact ⟨z,Finset.mem_filter.mpr ⟨zsel,_,hz,onseg i.val⟩,fun j hj =>
        narrow φ sup ⟨_,inc (interior_subset hz),own⟩ _ (all j hj)⟩
    choose f out belt using chooseCell
    let lift (i : goodMarks) : count ω := ⟨f i,out i⟩
    have inj : Function.Injective lift := by
      intro i j same
      apply Subtype.ext
      by_contra diff
      have feq : f i=f j := congrArg Subtype.val same
      have sel := (Finset.mem_filter.mp (out i)).1
      obtain ⟨l,hl⟩ := Finset.card_pos.mp (by rw [rule.size n ω _ sel]; omega)
      have l₂ : l∈f j := feq ▸ hl
      have gap := spaced i.val j.val diff
      have tri := abs_sub_le (x (q i.val)) (x (points ω l)) (x (q j.val))
      rw [abs_sub_comm (x (q i.val)) (x (points ω l))] at tri
      change 3*D*t ≤ |x (q i.val)-x (q j.val)| at gap
      nlinarith only [belt i l hl,belt j l l₂,tri,gap,mul_pos hD ht]
    have hcard : goodMarks.card≤(count ω).card := by simpa using Fintype.card_le_of_injective lift inj
    have cast : (goodMarks.card:ℝ) ≤ ((count ω).card:ℝ) := by exact_mod_cast hcard
    simpa [Y,goodMarks,Set.indicator,Finset.sum_ite] using cast
  have lower : (k:ℝ)/2 ≤ ∫ ω, ((count ω).card:ℝ) ∂M := calc
    (k:ℝ)/2 = ∑ _ : Fin k, (1/2:ℝ) := by simp; ring
    _ ≤ ∑ i : Fin k, M.real (B i) := Finset.sum_le_sum (fun i _ => half i)
    _ = ∫ ω, ∑ i : Fin k, Y i ω ∂M := by
      rw [integral_finsetSum _ (fun i _ => iy i)]
      exact Finset.sum_congr rfl (fun i _ => (integral_indicator_one (meas i)).symm)
    _ ≤ _ := integral_mono_ae (integrable_finsetSum _ (fun i _ => iy i)) icount pointwise
  apply le_trans _ lower
  have he := (div_le_iff₀ (show 0<3*D*t by positivity)).mp extent
  have mul := mul_le_mul_of_nonneg_left he hnR.le
  have eq : (n:ℝ)*((k:ℝ)*(3*D*t)) = k*Dm := by dsimp [t,Dm]; field_simp
  rw [eq] at mul
  have den : 0 < 2*(1+Dm) := by positivity
  rw [one_div,inv_mul_eq_div,div_le_iff₀ den]
  change 1+(n:ℝ)*|x b-x a| ≤ _
  change (n:ℝ)*|x b-x a| ≤ k*Dm at mul
  linarith only [one,mul]

open Crossings.SliceSimplexInterior Crossings.SliceFacetAvoidance Crossings.SliceGeneralPosition
open Crossings.SliceWindowTheorem Crossings.Secant Crossings.RegularManifold
open scoped ENNReal

def CoversHull {V : Set E} {H : E → ℝ} {d : ℕ} (rule : Selection V H d) (n : ℕ) : Prop :=
  ∀ ω : Fin n → V, ∀ q ∈ interior (convexHull ℝ (range (points ω))),
    ∃ s ∈ rule.cells n ω, (interior (region ω s)).Nonempty ∧ q ∈ region ω s

theorem interior_coverage [FiniteDimensional ℝ E] {V : Set E} {H : E → ℝ} {d n : ℕ}
    (hd : Module.finrank ℝ E=d) (ν : Measure V) [IsProbabilityMeasure ν]
    (hyp : HyperplaneNull (ν.map ((↑) : V → E))) (rule : Selection V H d)
    (covers : CoversHull rule n) (q : E) :
    ∀ᵐ ω ∂sampleLaw ν n, q∈interior (convexHull ℝ (range (points ω))) →
      ∃ s∈rule.cells n ω, q∈interior (region ω s) := by
  filter_upwards [restricted_displacements (n:=n) ν hyp q (k:=d) hd.ge] with ω hi
  intro hq
  obtain ⟨s,sel,full,atq⟩ := covers ω q hq
  refine ⟨s,sel,interior_of_avoids_facets ω s q hd (rule.size n ω s sel) full atq ?_⟩
  intro F
  exact outside_hull _ _ (hi F)

theorem axial_walk {d k : ℕ} {ι : Type*} {V Q : Set (Site (d+1))} [Nonempty V]
    (atlas : EmbeddedAtlas (Site (k+1)) V ι) (Vcompact : IsCompact V)
    (Qcompact : IsCompact Q) (inside : Q ⊆ interior (convexHull ℝ V))
    {l r : ℝ} (rangeV : ∀ p∈V, axis p ∈ Icc l r)
    (submersion : ∀ p:V, axis (p:Site (d+1)) ∈ Ioo l r →
      ∃ u∈tangent V (p:Site (d+1)), axis u≠0)
    (fills : ∀ v∈Ioo l r, (convexHull ℝ V) ∩ {p | axis p=v} =
      convexHull ℝ {p∈V | axis p=v})
    {I : Set ℝ} (openI : IsOpen I) (QI : (axis (d:=d)) '' Q ⊆ I) (levels : I⊆Ioo l r)
    {m M densityLo densityHi : ℝ} (hm : 0<m) (lo : 0<densityLo) (hi : 0<densityHi) :
    ∃ K > (0:ℝ), ∃ L > (0:ℝ), ∃ n₀ : ℕ,
      ∀ (h : ℝ→ℝ), ContDiffOn ℝ 2 h (Icc l r) →
      (∀ z∈Ioo l r, m ≤ iteratedDeriv 2 h z ∧ iteratedDeriv 2 h z ≤ M) →
      ∀ (ν : Measure V) [IsProbabilityMeasure ν], (∀ A : Set V, MeasurableSet A →
        (∀ p∈A, axis (p:Site (d+1))∈I) →
        let H := (μH[((k+1:ℕ):ℝ)] : Measure V)
        densityLo*(H.real A/H.real univ) ≤ ν.real A ∧ ν.real A ≤ densityHi*(H.real A/H.real univ)) →
      HyperplaneNull (ν.map ((↑) : V → Site (d+1))) →
      ∀ (rule : Selection V (fun p => h (axis p)) (d+1)) (n : ℕ), n₀ ≤ n → CoversHull rule n →
      ∀ a b, segment ℝ a b ⊆ Q →
        let cost := ∫ ω, ((hits (rule.cells n ω) (fun i => interior (region ω i)) (segment ℝ a b)).card:ℝ)
          ∂sampleLaw ν n
        K*(1+(n:ℝ)*|axis b-axis a|) ≤ cost ∧ cost ≤ L*(1+(n:ℝ)*|axis b-axis a|) := by
  obtain ⟨ρ,hρ,D,hD,τ,hτ,c,hc,C,hC,J,win⟩ := slice_window_uniform atlas Vcompact Qcompact inside
    rangeV submersion fills openI QI levels (M:=M) hm lo hi
  obtain ⟨L,hL,up⟩ := upper_of_windows_uniform (V:=V) (Q:=Q) (I:=I) (D:=D) (J:=J)
    axis transverse (d+1) Qcompact hρ hτ hc hC
  obtain ⟨K,hK,n₀,low⟩ := lower_of_windows_uniform (V:=V) (Q:=Q) (I:=I) (J:=J)
    axis transverse (d+1) hρ hD hτ hc
  refine ⟨K,hK,L,hL,max 1 n₀,?_⟩
  intro h hs bounds ν _ law hyp rule n hn covers a b seg
  have w := win h hs bounds ν law
  constructor
  · apply low _ ν (fun q hq t ht ht₀ => (w q hq t ht ht₀).1) rule n ((le_max_right ..).trans hn)
      (fun q _ => interior_coverage (by simp [Site]) ν hyp rule covers q) a b seg
  · apply up _ ν (fun q hq t ht ht₀ => ⟨(w q hq t ht ht₀).1,(w q hq t ht ht₀).2.2⟩)
      rule n ((le_max_left ..).trans hn) a b seg

end Crossings.SliceWalkLower
