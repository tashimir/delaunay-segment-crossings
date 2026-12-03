-- A strict empty circumsphere forces its full simplex into every Delaunay triangulation.
import Crossings.CurveQuartetSphere
import Crossings.CurveSimultaneousRates

noncomputable section
namespace Crossings.StrictDelaunayCell

open Set Metric Function SupportSlopes SphereSupport
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n d : ℕ}

structure Cover (x : Fin n → E) (d : ℕ) (cells : Finset (Finset (Fin n))) : Prop where
  covers : ∀ q∈convexHull ℝ (range x), ∃ T∈cells, q∈convexHull ℝ (x '' (T:Set (Fin n)))
  size : ∀ T∈cells, T.card=d+1
  circumsphere : ∀ T∈cells, ∃ c : E, ∃ r : ℝ, 0≤r ∧ Disjoint (range x) (ball c r) ∧
    ∀ i∈T, x i∈Metric.sphere c r

theorem unique_support {P : Set E} {H : E → ℝ} {A B : Plane E} (a : IsSupport P H A)
    (b : IsSupport P H B) {q : E} (ha : q∈interior (cell P H A)) (hb : q∈cell P H B) :
    ∀ y, B.eval y=A.eval y := by
  obtain ⟨r,hr,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  have points : cell P H A ⊆ convexHull ℝ P := convexHull_mono (fun _ h => h.1)
  have eq := (lowerHeight_eq_on_cell b hb).symm.trans (lowerHeight_eq_on_cell a (interior_subset ha))
  have s := (one_support b a hb hr (show (0:ℝ)≤0 from le_rfl) (ball.trans points)
    (fun y hy => by simpa only [add_zero] using (lowerHeight_eq_on_cell a (ball hy)).le)).1
  have grad : B.grad=A.grad := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using s))
  intro y
  simp only [Plane.eval,grad] at eq ⊢
  linarith

theorem forced {x : Fin n → E} {cells : Finset (Finset (Fin n))} (K : Cover x d cells)
    (T : Finset (Fin n)) (size : T.card≤d+1)
    (full : (interior (convexHull ℝ (x '' (T:Set (Fin n))))).Nonempty)
    {c : E} {r : ℝ} (hr : 0≤r) (through : ∀ i∈T, x i∈Metric.sphere c r)
    (strict : ∀ i, x i∈closedBall c r → i∈T) : T∈cells := by
  classical
  let A := powerPlane c (r^2)
  have empty : Disjoint (range x) (ball c r) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ inside
    exact (ne_of_lt (mem_ball.mp inside)) (mem_sphere.mp (through i (strict i (ball_subset_closedBall inside))))
  have a := (support_iff_empty_ball (range x) c hr).mpr empty
  have included : x '' (T:Set (Fin n)) ⊆ contacts (range x) height A := by
    rw [show contacts (range x) height A=range x ∩ Metric.sphere c r from contacts_eq_sphere _ _ hr]
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨mem_range_self i,through i hi⟩
  obtain ⟨q,hq⟩ := full
  have hA : q∈interior (cell (range x) height A) := interior_mono (convexHull_mono included) hq
  obtain ⟨U,hu,hqU⟩ := K.covers q ((convexHull_mono (image_subset_range x _)) (interior_subset hq))
  obtain ⟨c',r',hr',empty',through'⟩ := K.circumsphere U hu
  let B := powerPlane c' (r'^2)
  have b := (support_iff_empty_ball (range x) c' hr').mpr empty'
  have marked (i) (hi : i∈U) : x i ∈ contacts (range x) height B := by
    rw [show contacts (range x) height B=range x ∩ Metric.sphere c' r' from contacts_eq_sphere _ _ hr']
    exact ⟨mem_range_self i,through' i hi⟩
  have hB : q∈cell (range x) height B :=
    convexHull_mono (by rintro _ ⟨i,hi,rfl⟩; exact marked i hi) hqU
  have same := unique_support a b hA hB
  have sub : U⊆T := by
    intro i hi
    have hit := (marked i hi).2
    change B.eval (x i)=height (x i) at hit
    rw [same] at hit
    have qua : x i ∈ contacts (range x) height A := ⟨mem_range_self i,hit⟩
    rw [show contacts (range x) height A=range x ∩ Metric.sphere c r from contacts_eq_sphere _ _ hr] at qua
    exact strict i (sphere_subset_closedBall qua.2)
  exact Finset.eq_of_subset_of_card_le sub (size.trans_eq (K.size U hu).symm) ▸ hu

theorem forced_of_localized [FiniteDimensional ℝ E] {x : Fin n → E} (inj : Injective x)
    {cells : Finset (Finset (Fin n))} (K : Cover x d cells) (T : Finset (Fin n)) (size : T.card≤d+1)
    (full : affineSpan ℝ (x '' (T:Set (Fin n)))=⊤) {V W : Set E} (sample : range x⊆V)
    {c : E} {r : ℝ} (hr : 0≤r) (through : x '' (T:Set (Fin n)) ⊆ Metric.sphere c r)
    (localized : V ∩ closedBall c r ⊆ W) (isolated : range x ∩ W ⊆ x '' (T:Set (Fin n))) :
    T∈cells := by
  have clip := (CurveQuartetSphere.isolated_quartet_cell hr sample (image_subset_range x _)
    through localized isolated).1
  apply forced K T size (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr full) hr
    (fun i hi => through ⟨i,hi,rfl⟩)
  intro i hi
  have inHull : x i∈range x ∩ closedBall c r := ⟨mem_range_self i,hi⟩
  obtain ⟨j,hj,eq⟩ := clip ▸ inHull
  exact inj eq ▸ hj

open CurveSimultaneousQuartets CurveQuartetGuards

def commonCells (x : Fin n → E) (d : ℕ) (segments : Set (E × E)) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun T => (∀ cells, Cover x d cells → T∈cells) ∧
    ∀ p∈segments, ((interior (convexHull ℝ (x '' (T:Set (Fin n))))) ∩ segment ℝ p.1 p.2).Nonempty

def visited (x : Fin n → E) (faces : Finset (Finset (Fin n))) (p : E×E) : Finset (Finset (Fin n)) := by
  classical
  exact faces.filter (fun T : Finset (Fin n) => ((interior (convexHull ℝ (x '' (T:Set (Fin n))))) ∩ segment ℝ p.1 p.2).Nonempty)

theorem common_le_visited {x : Fin n → E} {faces : Finset (Finset (Fin n))} (K : Cover x d faces)
    {segments : Set (E×E)} {p : E×E} (hp : p∈segments) :
    (commonCells x d segments).card ≤ (visited x faces p).card := by
  classical
  apply Finset.card_le_card
  intro T hT
  obtain ⟨_,all,hit⟩ := Finset.mem_filter.mp hT
  exact Finset.mem_filter.mpr ⟨all faces K,hit p hp⟩

theorem realizes {X : Type*} {j : ℕ} (sample : Fin n → X) (φ : X → E) (P R G W : Fin j → Set X)
    (phase : Fin n → ℝ) (segments : Set (E × E)) (nonempty : segments.Nonempty)
    (geom : ∀ i (p : Pair n), sample∈assigned (P i) (R i) (G i) p → ∀ v w : Fin n,
      sample v∈W i → sample w∈W i → phase v<phase w →
      (∀ u, sample u∈W i → phase v<phase u → phase u<phase w → False) →
      let T := quartet p.val.1 p.val.2 v w
      let x := φ ∘ sample
      (∃ c : E, ∃ r : ℝ, 0≤r ∧ (∀ i∈T, x i∈Metric.sphere c r) ∧ (∀ i, x i∈closedBall c r → i∈T)) ∧
      ∀ p∈segments, ((interior (convexHull ℝ (x '' (T:Set (Fin n))))) ∩ segment ℝ p.1 p.2).Nonempty) :
    Realizes sample P R G W phase (commonCells (φ ∘ sample) 3 segments) := by
  classical
  intro i p hp v w hv hw lt adj
  obtain ⟨⟨c,r,hr,through,strict⟩,hit⟩ := geom i p hp v w hv hw lt adj
  obtain ⟨q,hq⟩ := nonempty
  obtain ⟨z,hz,_⟩ := hit q hq
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,(fun K hK => forced hK _ ?_ ⟨z,hz⟩ hr through strict),hit⟩
  unfold quartet
  exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans
    (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))))

open Filter MeasureTheory CurveSimultaneousRates Occupancy

theorem simultaneous_walk {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (φ : X → E) (segments : Set (E×E)) {ε J K a A t : ℝ}
    (he₀ : 0≤ε) (he : ε≤1/3) (hJ : 0<J) (hK : 0≤K) (ha : 0<a) (ht : 0<t)
    (grids : ∀ᶠ n : ℕ in atTop, ∃ B : GuardGrid X n, J*(n:ℝ)^(1-ε) ≤ B.count ∧
      (B.count:ℝ)≤K*n ∧ B.Valid μ (fun x => commonCells (φ ∘ x) 3 segments) a A t) :
    ∃ L>0, ∃ c>0,
      (∀ᶠ n : ℕ in atTop, (sampleLaw μ n).real {x | ∃ faces, Cover (φ ∘ x) 3 faces ∧
        ∃ p∈segments, ((visited (φ ∘ x) faces p).card:ℝ)<L*(n:ℝ)^(4/3-ε)} ≤ Real.exp (-c*(n:ℝ)^(1/3:ℝ))) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n : ℕ in atTop,
        let x := fun i : Fin n => φ (ω i)
        ∀ faces, Cover x 3 faces → ∀ p∈segments, L*(n:ℝ)^(4/3-ε) ≤ ((visited x faces p).card:ℝ)) := by
  obtain ⟨L,hL,c,hc,tail,almost⟩ := grid_conclusion μ (fun n x => commonCells (n:=n) (φ ∘ x) 3 segments)
    he₀ he hJ hK ha ht grids
  refine ⟨L,hL,c,hc,?_,?_⟩
  · filter_upwards [tail] with n hn
    apply le_trans _ hn
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro x ⟨faces,hfaces,p,hp,bad⟩
    exact (Nat.cast_le.mpr (common_le_visited hfaces hp)).trans_lt bad
  · filter_upwards [almost] with ω hω
    filter_upwards [hω] with n hn
    intro x faces hfaces p hp
    exact hn.trans (Nat.cast_le.mpr (common_le_visited hfaces hp))

end Crossings.StrictDelaunayCell
