-- Relative openness of the interiors of the three embedded arcs in the exact contact family.
import Crossings.ExactFamilyCharts
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Crossings.ExactFamilyArcOpenness
open Set Filter Metric Function
open scoped Topology

theorem open_image {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
    {f : ℝ → M} {U : Set ℝ} (op : IsOpen U) (ct : ContinuousOn f U) (inj : InjOn f U) :
    IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let e := chartAt ℝ (f x)
  have ex : f x∈e.source := mem_chart_source ℝ (f x)
  have nb : U ∩ (f ⁻¹' e.source)∈𝓝 x :=
    inter_mem (op.mem_nhds hx) (((ct x hx).continuousAt (op.mem_nhds hx)) (e.open_source.mem_nhds ex))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp nb
  let a := x-r/2
  let b := x+r/2
  have left : a<x := by dsimp [a]; linarith
  have right : x<b := by dsimp [b]; linarith
  have inc : Icc a b ⊆ U ∩ (f ⁻¹' e.source) := by
    intro y hy
    apply sub
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [a,b] at hy
    constructor <;> linarith [hy.1,hy.2]
  let g := fun u => e (f u)
  have cg : ContinuousOn g (Icc a b) :=
    e.continuousOn.comp (ct.mono (inc.trans inter_subset_left)) (fun _ h => (inc h).2)
  have ig : InjOn g (Icc a b) := fun a ha b hb eq =>
    inj (inc ha).1 (inc hb).1 (e.injOn (inc ha).2 (inc hb).2 eq)
  have ord := cg.strictMonoOn_of_injOn_Icc' (left.trans right).le ig
  have og : IsOpen (g '' Ioo a b) := by
    rcases ord with mono|anti
    · rw [cg.image_Ioo_of_strictMonoOn (left.trans right).le mono]; exact isOpen_Ioo
    · rw [cg.image_Ioo_of_strictAntiOn (left.trans right).le anti]; exact isOpen_Ioo
  have gy : e (f x)∈g '' Ioo a b := ⟨x,⟨left,right⟩,rfl⟩
  have target := (e.continuousAt ex) (og.mem_nhds gy)
  filter_upwards [e.open_source.mem_nhds ex,target] with z hz image
  obtain ⟨w,hw,eq⟩ := image
  have hi := inc (Ioo_subset_Icc_self hw)
  exact ⟨w,hi.1,e.injOn hi.2 hz eq⟩

theorem relative_open {X : Type*} [TopologicalSpace X] {Γ : Set X} [ChartedSpace ℝ Γ]
    {U : Set ℝ} (op : IsOpen U) {f : ℝ → X} (ct : ContinuousOn f U) (inj : InjOn f U)
    (into : MapsTo f U Γ) : IsOpen (Subtype.val ⁻¹' (f '' U) : Set Γ) := by
  classical
  by_cases ne : U.Nonempty
  · obtain ⟨x,hx⟩ := ne
    let g (u : ℝ) : Γ := if h : u∈U then ⟨f u,into h⟩ else ⟨f x,into hx⟩
    have matchF (u) (hu : u∈U) : (g u : X)=f u := by simp [g,hu]
    have cg : ContinuousOn g U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have eq : U.domRestrict g = fun v:U => (⟨f v,into v.property⟩ : Γ) :=
        funext fun v => Subtype.ext (matchF v v.property)
      rw [eq]
      exact ct.domRestrict.subtype_mk _
    have ig : InjOn g U := by
      intro u hu v hv eq
      apply inj hu hv
      simpa only [matchF u hu,matchF v hv] using congrArg Subtype.val eq
    have eq : g '' U = Subtype.val ⁻¹' (f '' U) := by
      ext y
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u,hu,(matchF u hu).symm⟩
      · rintro ⟨u,hu,he⟩
        exact ⟨u,hu,Subtype.ext ((matchF u hu).trans he)⟩
    rw [← eq]
    exact open_image op cg ig
  · simp [Set.not_nonempty_iff_eq_empty.mp ne]

theorem chart_open (g : ExactFamilyCharts.Charts) [ChartedSpace ℝ g.Γ]
    (front : ContinuousOn g.front g.J) (rear : ∀ p, ContinuousOn (g.rear p) g.J)
    (fi : InjOn g.front g.J) (ri : ∀ p, InjOn (g.rear p) g.J)
    (fg : MapsTo g.front g.J g.Γ) (rg : ∀ p, MapsTo (g.rear p) g.J g.Γ) :
    IsOpen ((↑) ⁻¹' (g.marks g.Jopen) : Set g.Γ) := by
  have sub : g.Jopen ⊆ g.J := Ioo_subset_Icc_self
  have op : IsOpen g.Jopen := isOpen_Ioo
  exact (relative_open op (front.mono sub) (fi.mono sub) (fg.mono_left sub)).union
    ((relative_open op ((rear true).mono sub) ((ri true).mono sub) ((rg true).mono_left sub)).union
      (relative_open op ((rear false).mono sub) ((ri false).mono sub) ((rg false).mono_left sub)))

end Crossings.ExactFamilyArcOpenness
