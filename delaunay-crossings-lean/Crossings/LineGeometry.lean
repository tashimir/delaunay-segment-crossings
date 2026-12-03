-- The interiors of the full-dimensional Delaunay cells on the real line are the open intervals between consecutive distinct sample sites.
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

namespace Crossings

open scoped Classical

def HitsFrom (sites : Finset ℝ) (a b x : ℝ) : Prop :=
  ∃ y ∈ sites, x < y ∧ (∀ z ∈ sites, x < z → y ≤ z) ∧ x < b ∧ a < y

noncomputable def lineCount (sites : Finset ℝ) (a b : ℝ) : ℕ :=
  (sites.filter (HitsFrom sites a b)).card

theorem mem_open_circumball_iff (x y z : ℝ) :
    |z - (x + y) / 2| < (y - x) / 2 ↔ x < z ∧ z < y := by
  rw [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem line_circumball_eq (x y : ℝ) :
    Metric.ball ((x + y) / 2) ((y - x) / 2) = Set.Ioo x y := by
  ext z
  simpa only [Metric.mem_ball, Real.dist_eq, Set.mem_Ioo] using
    mem_open_circumball_iff x y z

theorem line_simplex_interior {x y : ℝ} (hxy : x < y) :
    interior (convexHull ℝ ({x, y} : Set ℝ)) = Set.Ioo x y := by
  rw [convexHull_pair, segment_eq_Icc hxy.le, interior_Icc]

theorem successor_iff_empty_circumball (sites : Finset ℝ) (x y : ℝ) :
    (∀ z ∈ sites, x < z → y ≤ z) ↔
      ∀ z ∈ sites, ¬ |z - (x + y) / 2| < (y - x) / 2 := by
  constructor
  · intro h z hz hin
    obtain ⟨hx, hy⟩ := (mem_open_circumball_iff x y z).mp hin
    exact (not_lt_of_ge (h z hz hx)) hy
  · intro h z hz hx
    by_contra! hzy
    exact h z hz ((mem_open_circumball_iff x y z).mpr ⟨hx, hzy⟩)

theorem interval_meets_query_iff {a b x y : ℝ} (hab : a ≤ b) (hxy : x < y) :
    (∃ q ∈ Set.Icc a b, q ∈ Set.Ioo x y) ↔ x < b ∧ a < y := by
  constructor
  · rintro ⟨q, ⟨haq, hqb⟩, hxq, hqy⟩
    exact ⟨lt_of_lt_of_le hxq hqb, lt_of_le_of_lt haq hqy⟩
  · rintro ⟨hxb, hay⟩
    by_cases hxa : x < a
    · exact ⟨a, ⟨le_rfl, hab⟩, hxa, hay⟩
    by_cases hby : b < y
    · exact ⟨b, ⟨hab, le_rfl⟩, hxb, hby⟩
    exact ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem hitsFrom_iff_geometry (sites : Finset ℝ) {a b x : ℝ} (hab : a ≤ b) :
    HitsFrom sites a b x ↔ ∃ y ∈ sites, x < y ∧
      (∀ z ∈ sites, ¬ |z - (x + y) / 2| < (y - x) / 2) ∧
      ∃ q ∈ Set.Icc a b, q ∈ Set.Ioo x y := by
  constructor
  · rintro ⟨y, hy, hxy, hs, hxb, hay⟩
    exact ⟨y, hy, hxy, (successor_iff_empty_circumball sites x y).mp hs,
      (interval_meets_query_iff hab hxy).mpr ⟨hxb, hay⟩⟩
  · rintro ⟨y, hy, hxy, he, hmeet⟩
    exact ⟨y, hy, hxy, (successor_iff_empty_circumball sites x y).mpr he,
      (interval_meets_query_iff hab hxy).mp hmeet⟩

theorem right_neighbor_unique (sites : Finset ℝ) {x y z : ℝ}
    (hy : y ∈ sites) (hz : z ∈ sites) (hxy : x < y) (hxz : x < z)
    (hnextY : ∀ t ∈ sites, x < t → y ≤ t)
    (hnextZ : ∀ t ∈ sites, x < t → z ≤ t) : y = z :=
  le_antisymm (hnextY z hz hxz) (hnextZ y hy hxy)

noncomputable def crossedCells (sites : Finset ℝ) (a b : ℝ) : Finset (ℝ × ℝ) :=
  (sites.product sites).filter fun p =>
    p.1 < p.2 ∧
    (∀ z ∈ sites, ¬ |z - (p.1 + p.2) / 2| < (p.2 - p.1) / 2) ∧
    ∃ q ∈ Set.Icc a b, q ∈ Set.Ioo p.1 p.2

private theorem mem_crossedCells {sites : Finset ℝ} {a b x y : ℝ} :
    (x, y) ∈ crossedCells sites a b ↔ x ∈ sites ∧ y ∈ sites ∧ x < y ∧
      (∀ z ∈ sites, ¬ |z - (x + y) / 2| < (y - x) / 2) ∧
      ∃ q ∈ Set.Icc a b, q ∈ Set.Ioo x y := by
  have hprod : (x, y) ∈ sites.product sites ↔ x ∈ sites ∧ y ∈ sites := Finset.mem_product
  simp only [crossedCells, Finset.mem_filter, hprod, and_assoc]

theorem crossedCells_card (sites : Finset ℝ) {a b : ℝ} (hab : a ≤ b) :
    (crossedCells sites a b).card = lineCount sites a b := by
  classical
  have himage : (crossedCells sites a b).image Prod.fst = sites.filter (HitsFrom sites a b) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hv, horder, he, hmeet⟩ := mem_crossedCells.mp huv
      exact Finset.mem_filter.mpr
        ⟨hu, (hitsFrom_iff_geometry sites hab).mpr ⟨v, hv, horder, he, hmeet⟩⟩
    · intro hx
      obtain ⟨hs, hh⟩ := Finset.mem_filter.mp hx
      obtain ⟨v, hv, horder, he, hmeet⟩ := (hitsFrom_iff_geometry sites hab).mp hh
      exact Finset.mem_image.mpr
        ⟨(x,v), mem_crossedCells.mpr ⟨hs, hv, horder, he, hmeet⟩, rfl⟩
  have hinj : Set.InjOn Prod.fst (crossedCells sites a b : Set (ℝ × ℝ)) := by
    rintro ⟨u,v⟩ huv ⟨w,z⟩ hwz heq
    change u = w at heq
    subst w
    obtain ⟨_, hv, huv', hev, _⟩ := mem_crossedCells.mp huv
    obtain ⟨_, hz, huz', hez, _⟩ := mem_crossedCells.mp hwz
    have hvz := right_neighbor_unique sites hv hz huv' huz'
      ((successor_iff_empty_circumball sites u v).mpr hev)
      ((successor_iff_empty_circumball sites u z).mpr hez)
    exact Prod.ext rfl hvz
  calc
    (crossedCells sites a b).card = ((crossedCells sites a b).image Prod.fst).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ = lineCount sites a b := congrArg Finset.card himage

private theorem impossible_before_left (sites : Finset ℝ) {a b x z : ℝ}
    (hx : HitsFrom sites a b x) (hz : z ∈ sites) (hxz : x < z) (hza : z < a) :
    False := by
  obtain ⟨y, _, _, hs, _, hay⟩ := hx
  exact (not_lt_of_ge (hs z hz hxz)) (hza.trans hay)

theorem lineCount_point_le_one (sites : Finset ℝ) (a : ℝ) : lineCount sites a a ≤ 1 := by
  classical
  unfold lineCount
  apply Finset.card_le_one.mpr
  intro x hx z hz
  obtain ⟨hxs, hxh⟩ := Finset.mem_filter.mp hx
  obtain ⟨hzs, hzh⟩ := Finset.mem_filter.mp hz
  obtain ⟨_, _, _, _, hxa, _⟩ := hxh
  obtain ⟨_, _, _, _, hza, _⟩ := hzh
  rcases lt_trichotomy x z with h | h | h
  · exact (impossible_before_left sites (Finset.mem_filter.mp hx).2 hzs h hza).elim
  · exact h
  · exact (impossible_before_left sites (Finset.mem_filter.mp hz).2 hxs h hxa).elim

theorem lineCount_at_site {sites : Finset ℝ} {a : ℝ} (ha : a ∈ sites) :
    lineCount sites a a = 0 := by
  classical
  unfold lineCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_, y, _, _, hs, hxa, hay⟩ := Finset.mem_filter.mp hx
  exact (not_lt_of_ge (hs a ha hxa)) hay

theorem lineCount_le (sites : Finset ℝ) {a b : ℝ} (_hab : a ≤ b) :
    lineCount sites a b ≤ 1 + (sites.filter (fun x => x ∈ Set.Icc a b)).card := by
  classical
  let visited := sites.filter (HitsFrom sites a b)
  let inside := sites.filter (fun x => x ∈ Set.Icc a b)
  change visited.card ≤ 1 + inside.card
  have mem_inside {x : ℝ} (hx : x ∈ visited) (hax : a ≤ x) : x ∈ inside := by
    obtain ⟨hs, y, _, _, _, hxb, _⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hs, hax, hxb.le⟩
  by_cases hex : ∃ u ∈ visited, u < a
  · obtain ⟨u, hu, hua⟩ := hex
    have hsub : visited ⊆ insert u inside := by
      intro x hx
      by_cases hxa : x < a
      · have hxu : x = u := by
          rcases lt_trichotomy x u with h | h | h
          · exact (impossible_before_left sites (Finset.mem_filter.mp hx).2
              (Finset.mem_filter.mp hu).1 h hua).elim
          · exact h
          · exact (impossible_before_left sites (Finset.mem_filter.mp hu).2
              (Finset.mem_filter.mp hx).1 h hxa).elim
        exact Finset.mem_insert.mpr (Or.inl hxu)
      · exact Finset.mem_insert.mpr (Or.inr (mem_inside hx (le_of_not_gt hxa)))
    calc
      visited.card ≤ (insert u inside).card := Finset.card_le_card hsub
      _ ≤ inside.card + 1 := Finset.card_insert_le u inside
      _ = 1 + inside.card := Nat.add_comm _ _
  · have hsub : visited ⊆ inside := by
      intro x hx
      exact mem_inside hx (le_of_not_gt (fun h => hex ⟨x, hx, h⟩))
    have hcard := Finset.card_le_card hsub
    omega

end Crossings
