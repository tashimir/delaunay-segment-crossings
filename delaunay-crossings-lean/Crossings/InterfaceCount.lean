-- A two-sided counting theorem in physical coordinates from a finite contact frame.
import Crossings.InterfaceWitnesses
import Crossings.InterfacePatchMass
import Crossings.InterfaceChartOrdinary

noncomputable section

namespace Crossings.InterfaceCount

open Set Metric MeasureTheory Crossings.InterfaceWindow Crossings.InterfaceLocalization
open Crossings.SupportSlopes Crossings.SphereSupport Crossings.SegmentCount Crossings.WindowWalk
open Crossings.SamplingLaw Crossings.TangentIncidence Crossings.InterfaceCharts Crossings.Occupancy
open scoped InnerProductSpace

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

structure Constants where
  R : ℝ
  normal : ℝ
  lowerMul : ℝ
  upperMul : ℝ
  extent : ℝ
  η : ℝ
  quadratic : ℝ
  gradDiff : ℝ
  inradius : 0 < R
  normal_nonneg : 0 ≤ normal
  mul_pos : 0 < lowerMul
  mul_le : lowerMul ≤ upperMul
  extent_nonneg : 0 ≤ extent
  gap_pos : 0 < η
  quad_pos : 0 < quadratic
  grad_nonneg : 0 ≤ gradDiff

structure Configuration (V : Set E) (T : E → Submodule ℝ E) (y : E)
    (c : Constants) (μ₀ : ℝ) (j k : ℕ) where
  q : E
  z : E →ₗ[ℝ] ℝ
  u : Plane E
  v : Plane E
  supportU : IsSupport V height u
  supportV : IsSupport V height v
  lip : ∀ w, |z w| ≤ c.normal*‖w‖
  m : ℝ
  mul_lower : c.lowerMul ≤ m
  mul_upper : m ≤ c.upperMul
  diff : ∀ w, u.eval (q+w)-v.eval (q+w) = m*z w
  grad : ‖u.grad-v.grad‖ ≤ c.gradDiff
  bounded : ∀ p ∈ V, ‖p-q‖ ≤ c.extent
  pos : Fin k
  neg : Fin k
  centre : Fin k → V
  kind : Fin k → Kind
  pos_kind : kind pos = .extraLeft
  neg_kind : kind neg = .extraRight
  pos_height : 2 ≤ z ((centre pos:E)-q)
  neg_height : z ((centre neg:E)-q) ≤ -2
  μ : ℝ
  weight : μ ∈ Icc 0 μ₀
  query : y = (1-μ) • q + μ • (centre pos:E) ∨ y = (1-μ) • q + μ • (centre neg:E)
  base : Fin j → Fin k
  base_kind : ∀ i, kind (base i) = .persistent
  oneBase : Nonempty (Fin j)
  direction : Fin j → E
  tangent : ∀ i, direction i ∈ T (centre (base i):E)
  unit : ∀ i, ‖direction i‖ = 1
  ideal : ℝ → Fin j → z.ker
  ideal_eq : ∀ t i, q+(ideal t i:E) = (centre (base i):E)+t • direction i
  frame : ∀ t ∈ Ioc (0:ℝ) 1, closedBall 0 (c.R*t) ⊆ convexHull ℝ (range (ideal t))
  low : ∀ w : V, min (gap height u w) (gap height v w) < c.η → ∃ i,
    InChart (kind i) (gap height u w) (gap height v w) (dist w (centre i)) c.η c.quadratic c.η
  near : ∀ i (w : V), dist w (centre i) < c.η →
    InChart (kind i) (gap height u w) (gap height v w) (dist w (centre i)) c.η c.quadratic c.η

private theorem lower_own {k : Kind} {L R d c C β : ℝ} (h : InChart k L R d c C β) :
    BothOrOwn k (c*d^2 ≤ L) (c*d^2 ≤ R) := by
  obtain ⟨p,_⟩ := h
  cases k with
  | persistent => exact ⟨p.1.1,p.2.1⟩
  | extraLeft => exact p.1
  | extraRight => exact p.1

private theorem upper_own {k : Kind} {L R d c C β K : ℝ}
    (h : InChart k L R d c C β) (hK : C*d^2 ≤ K) : BothOrOwn k (L ≤ K) (R ≤ K) := by
  obtain ⟨p,_⟩ := h
  cases k with
  | persistent => exact ⟨p.1.2.trans hK,p.2.2.trans hK⟩
  | extraLeft => exact p.2.trans hK
  | extraRight => exact p.2.trans hK

theorem windows_of_configurations {V : Set E} [Nonempty V] (hV : IsCompact V)
    (T : E → Submodule ℝ E) (atlas : RegularTangentAtlas D V T)
    (hδ : 0 < Module.finrank ℝ D)
    (q₀ : E) (J : ℕ) (c : Constants)
    (available : ∀ μ₀ > (0:ℝ), ∃ U : Set E, IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
      ∀ y ∈ U, ∃ j k, j+k ≤ J ∧ Nonempty (Configuration V T y c μ₀ j k)) :
    ∃ U : Set E, IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
    ∀ m M : ℝ, 0 < m → 0 < M →
    ∃ b : Bounds, (∀ p ∈ V, ∀ w ∈ V, dist p w ≤ b.diameter) ∧
    ∃ a > (0:ℝ), ∃ A > (0:ℝ), ∀ y ∈ U, ∀ t ∈ Ioc 0 b.scale,
      ∃ j k, j ≤ J ∧ k ≤ J ∧ ∃ g : Data V y t b j k,
        ∀ ν : Measure E, IsProbabilityMeasure ν ∧ OnSupport V (Module.finrank ℝ D) ν m M →
          (∀ i, MeasurableSet (g.patch i) ∧ a*t^(Module.finrank ℝ D) ≤ ν.real (g.patch i)) ∧
          ∀ i, ν.real (closedBall (g.centre i) (b.factor*t)) ≤ A*t^(Module.finrank ℝ D) := by
  classical
  let K := 4*c.quadratic
  let A := c.normal
  have hK : 0 ≤ K := mul_nonneg (by norm_num) c.quad_pos.le
  obtain ⟨b,hb,μ₀,hμ₀,t₀,ht₀,make⟩ := InterfaceWitnesses.exists_envelope_of_occupied (F:=E)
    c.inradius c.normal_nonneg zero_le_one hK c.extent_nonneg c.mul_pos c.mul_le
  obtain ⟨U,hU,hq₀,hin,config⟩ := available μ₀ hμ₀
  refine ⟨U,hU,hq₀,hin,?_⟩
  intro m M hm hM
  let err := K+(K/c.lowerMul)*(K+c.upperMul*A*c.extent)
  have herr : 0 ≤ err := add_nonneg hK (mul_nonneg (div_nonneg hK c.mul_pos.le)
    (add_nonneg hK (mul_nonneg (mul_nonneg (c.mul_pos.le.trans c.mul_le) c.normal_nonneg) c.extent_nonneg)))
  let baseBounds : Bounds := {
    γ := b, error := err, curvature := c.η, gapUpper := K, distance := 1, diameter := 2*c.extent,
    separation := c.η, slopeDiff := c.gradDiff, exclusion := c.η, scale := 1,
    radius_pos := hb, error_nonneg := herr, curvature_pos := c.gap_pos, gap_nonneg := hK,
    distance_nonneg := zero_le_one, diameter_nonneg := mul_nonneg (by norm_num) c.extent_nonneg,
    separation_pos := c.gap_pos, exclusion_pos := c.gap_pos, scale_pos := one_pos }
  have hfactor : 0 < baseBounds.factor := by
    have hL : 0 ≤ baseBounds.slope := div_nonneg (mul_nonneg (by norm_num) herr) hb.le
    have hrough : 0 ≤ baseBounds.coarse := add_nonneg hK (mul_nonneg hL baseBounds.diameter_nonneg)
    have hterm := div_nonneg (add_nonneg hK (mul_nonneg
      (add_nonneg hL (mul_nonneg (div_nonneg hrough c.gap_pos.le) c.grad_nonneg))
      (add_nonneg zero_le_one baseBounds.distance_nonneg))) c.gap_pos.le
    exact add_pos_of_pos_of_nonneg one_pos hterm
  let ε := min 1 (c.R/4)
  have hε : 0 < ε := lt_min one_pos (by linarith [c.inradius])
  obtain ⟨a,ha,F,hF,τ,hτ,patches⟩ := InterfacePatchMass.uniform_patches hV T atlas hδ hε hm hM hfactor
  let scale := min (min t₀ τ) (min 1 (c.η/4))
  have hscale : 0 < scale := lt_min (lt_min ht₀ hτ) (lt_min one_pos (by linarith [c.gap_pos]))
  let bounds := { baseBounds with scale := scale, scale_pos := hscale }
  obtain ⟨j₀,k₀,_,⟨g₀⟩⟩ := config q₀ hq₀
  have diam p (hp : p ∈ V) w (hw : w ∈ V) : dist p w ≤ bounds.diameter := by
    calc dist p w ≤ dist p g₀.q + dist g₀.q w := dist_triangle _ _ _
         _ ≤ c.extent+c.extent := add_le_add (by simpa [dist_eq_norm] using g₀.bounded p hp)
           (by simpa [dist_eq_norm,norm_sub_rev g₀.q w] using g₀.bounded w hw)
         _ = _ := by change _ = 2*c.extent; ring
  refine ⟨bounds,diam,a,ha,F,hF,?_⟩
  intro y hy t ht
  have htl : t ≤ t₀ := ht.2.trans ((min_le_left ..).trans (min_le_left ..))
  have htm : t ≤ τ := ht.2.trans ((min_le_left ..).trans (min_le_right ..))
  have ht₁ : t ≤ 1 := ht.2.trans ((min_le_right ..).trans (min_le_left ..))
  have htη : t ≤ c.η/4 := ht.2.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨j,k,hjk,⟨g⟩⟩ := config y hy
  obtain ⟨tangentPatch,ballMass,collectorMass⟩ := patches t ⟨ht.1,htm⟩
  choose P hP hPV nearP massP using fun i =>
    tangentPatch (g.centre (g.base i)) (g.direction i) (g.tangent i) (g.unit i)
  let Q := fun i => V ∩ closedBall (g.centre i:E) t
  let allPatch (l : Fin (j+k)) := Sum.elim P Q (finSumFinEquiv.symm l)
  have cap (d : ℝ) (hn : 0 ≤ d) (hd : d ≤ 2*t) : c.quadratic*d^2 ≤ K*t^2 := by
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_left (sq_le_sq₀ hn (by linarith [ht.1.le]) |>.mpr hd)
      c.quad_pos.le]
  have upper (i) {x : E} (hx : x ∈ V) (hd : dist x (g.centre i:E) ≤ 2*t) :
      BothOrOwn (g.kind i) (gap height g.u x ≤ K*t^2) (gap height g.v x ≤ K*t^2) :=
    upper_own (g.near i ⟨x,hx⟩ (show dist x (g.centre i:E) < c.η by linarith [c.gap_pos]))
      (cap _ dist_nonneg hd)
  have hbase (i x) (hx : x ∈ P i) :
      ‖x-(g.q+(g.ideal t i:E))‖ ≤ (c.R/4)*t ∧
        gap height g.u x ≤ K*t^2 ∧ gap height g.v x ≤ K*t^2 := by
    have h := nearP i x hx
    have hn := norm_sub_le_norm_sub_add_norm_sub x ((g.centre (g.base i):E)+t • g.direction i)
      (g.centre (g.base i):E)
    simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,g.unit,mul_one] at hn
    have hd := mul_le_mul_of_nonneg_right (min_le_left 1 (c.R/4)) ht.1.le
    have close : dist x (g.centre (g.base i):E) ≤ 2*t := by rw [dist_eq_norm]; dsimp [ε] at h; linarith
    have hu := upper (g.base i) (hPV i hx) close
    rw [g.base_kind] at hu
    rw [g.ideal_eq]
    exact ⟨h.trans (mul_le_mul_of_nonneg_right (min_le_right ..) ht.1.le),hu⟩
  have tip (i x) (hx : x ∈ Q i) := upper i hx.1
    (show dist x (g.centre i:E) ≤ 2*t by linarith [Metric.mem_closedBall.mp hx.2,ht.1.le])
  let g' : Data V y t bounds (j+k) k := {
    u := g.u, v := g.v, leftSupport := g.supportU, rightSupport := g.supportV, slopes := g.grad,
    centre := fun i => g.centre i, kind := g.kind, patch := allPatch,
    chart := by
      intro p hp low
      obtain ⟨i,h⟩ := g.low ⟨p,hp⟩ low
      exact ⟨i,lower_own h,h.2⟩,
    occupied := by
      intro S hS hs occ
      have hP' i : (S ∩ P i).Nonempty := by simpa [allPatch] using occ (finSumFinEquiv (.inl i))
      have hQ' i : (S ∩ Q i).Nonempty := by simpa [allPatch] using occ (finSumFinEquiv (.inr i))
      have env := make g.q g.z g.lip ⟨ht.1,htl⟩ g.weight hS
        (fun x hx => g.supportU x (hs hx)) (fun x hx => g.supportV x (hs hx))
        (fun x hx => g.bounded x (hs hx)) g.mul_lower g.mul_upper g.diff (g.ideal t)
        (g.frame t ⟨ht.1,ht₁⟩) P (Q g.pos) (Q g.neg) (g.centre g.pos:E) (g.centre g.neg:E)
        g.pos_height g.neg_height (fun i x hx => hbase i x hx.2)
        (fun x hx => ⟨by simpa only [one_mul,← dist_eq_norm] using (mem_closedBall.mp hx.2.2),
          by have h := tip g.pos x hx.2; rw [g.pos_kind] at h; exact h⟩)
        (fun x hx => ⟨by simpa only [one_mul,← dist_eq_norm] using (mem_closedBall.mp hx.2.2),
          by have h := tip g.neg x hx.2; rw [g.neg_kind] at h; exact h⟩)
        hP' (hQ' g.pos) (hQ' g.neg) bounds le_rfl le_rfl
      refine ⟨?_,?_,?_⟩
      · rcases g.query with h | h
        · exact (congrArg (fun Y => Nonempty (Envelope S g.u g.v Y t bounds)) h).mpr env.1
        · exact (congrArg (fun Y => Nonempty (Envelope S g.u g.v Y t bounds)) h).mpr env.2
      · obtain ⟨i⟩ := g.oneBase
        obtain ⟨w,hw,hwp⟩ := hP' i
        exact ⟨w,hw,(hbase i w hwp).2⟩
      · intro i
        obtain ⟨w,hw,hwq⟩ := hQ' i
        exact ⟨w,hw,by change dist w (g.centre i:E) ≤ 1*t; simpa only [one_mul] using (mem_closedBall.mp hwq.2),tip i w hwq⟩ }
  refine ⟨j+k,k,hjk,by omega,g',?_⟩
  intro ν hν
  have : IsProbabilityMeasure ν := hν.1
  constructor
  · intro l
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective l
    cases i with
    | inl i => simpa [g',allPatch] using And.intro (hP i) (massP i ν hν.2)
    | inr i =>
      simpa [g',allPatch,Q] using And.intro (hV.isClosed.measurableSet.inter measurableSet_closedBall)
        (ballMass (g.centre i) ν hν.2)
  · exact fun i => collectorMass (g.centre i) ν hν.2

theorem expected_of_configurations_uniform {V : Set E} [Nonempty V] (hV : IsCompact V)
    (T : E → Submodule ℝ E) (atlas : RegularTangentAtlas D V T)
    (hδ : 0 < Module.finrank ℝ D)
    (q₀ : E) (J : ℕ) (hJ : 0 < J) (c : Constants)
    (available : ∀ μ₀ > (0:ℝ), ∃ U : Set E, IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
      ∀ y ∈ U, ∃ j k, j+k ≤ J ∧ Nonempty (Configuration V T y c μ₀ j k)) :
    ∃ U : Set E, IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
    ∀ m M : ℝ, 0 < m → 0 < M →
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ (rule : RegularTheorem.Selection V (Module.finrank ℝ E))
      (ν : Measure E) [IsProbabilityMeasure ν], OnSupport V (Module.finrank ℝ D) ν m M →
      ∀ n : ℕ, 0 < n → ∀ y ∈ U,
      let count := fun ω => ((hits (rule.cells n ω) simplex
        (ball y (b/(n:ℝ)^(1/(Module.finrank ℝ D:ℝ))))).card : ℝ)
      Integrable count (sampleLaw ν n) ∧ (∫ ω, count ω ∂sampleLaw ν n) ≤ C := by
  obtain ⟨U,hU,hq,hin,windows⟩ := windows_of_configurations hV T atlas hδ q₀ J c available
  refine ⟨U,hU,hq,hin,?_⟩
  intro m M hm hM
  obtain ⟨b,diam,a,ha,A,hA,charts⟩ := windows m M hm hM
  let laws := {ν : Measure E | IsProbabilityMeasure ν ∧ OnSupport V (Module.finrank ℝ D) ν m M}
  obtain ⟨C,hC,bound⟩ := InterfaceWindow.expected_count hV.isClosed.measurableSet
    (Module.finrank ℝ E) (Module.finrank ℝ D) J hδ hJ b diam laws (fun _ h => h.2.1)
    ha hA charts
  refine ⟨b.γ/2,half_pos b.radius_pos,C,hC,?_⟩
  intro rule ν prob hν n hn y hy
  exact bound rule ν ⟨prob,hν⟩ n hn y hy

theorem expected_of_configurations {V : Set E} [Nonempty V] (hV : IsCompact V)
    (T : E → Submodule ℝ E) (atlas : RegularTangentAtlas D V T)
    (hδ : 0 < Module.finrank ℝ D) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (q₀ : E) (J : ℕ) (hJ : 0 < J) (c : Constants)
    (available : ∀ μ₀ > (0:ℝ), ∃ U : Set E, IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
      ∀ y ∈ U, ∃ j k, j+k ≤ J ∧ Nonempty (Configuration V T y c μ₀ j k)) :
    ∃ U : Set E, IsOpen U ∧ q₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ (rule : RegularTheorem.Selection V (Module.finrank ℝ E))
      (ν : Measure E) [IsProbabilityMeasure ν], OnSupport V (Module.finrank ℝ D) ν m M →
      ∀ n : ℕ, 0 < n → ∀ y ∈ U,
      let count := fun ω => ((hits (rule.cells n ω) simplex
        (ball y (b/(n:ℝ)^(1/(Module.finrank ℝ D:ℝ))))).card : ℝ)
      Integrable count (sampleLaw ν n) ∧ (∫ ω, count ω ∂sampleLaw ν n) ≤ C := by
  obtain ⟨U,ho,hp,hi,hbounds⟩ := expected_of_configurations_uniform hV T atlas hδ q₀ J hJ c available
  exact ⟨U,ho,hp,hi,hbounds m M hm hM⟩

end Crossings.InterfaceCount
