-- A realization lemma for prescribed contact arcs in three disjoint polar charts.
import Crossings.SmoothHelixAssembly

noncomputable section
namespace Crossings.SmoothHelixAssembly
open Real Set Function Filter CircleGeometry Topology
open scoped ContDiff

theorem assemble_from_germs {p : Fin 3 → Plane} (inj : Injective p)
    (R m : Fin 3 → Plane → ℝ) (φ : Fin 3 → ℝ → ℝ) (F : Fin 3 → ℝ → Space)
    (smooth : ∀ i, ∀ᶠ x in 𝓝 (p i),
      ContDiffAt ℝ ∞ (R i) x ∧ ContDiffAt ℝ ∞ (m i) x)
    (atPole : ∀ i, R i (p i)=2)
    (strict : ∀ i, ∀ᶠ x in 𝓝 (p i), x ≠ p i → 2<R i x)
    (start : ∀ i, dir (φ i 0)=p i)
    (phase : ∀ i, Tendsto (fun u => dir (φ i u)) (𝓝 0) (𝓝 (p i)))
    (agree : ∀ i, ∀ᶠ u in 𝓝 0,
      bodyPoint (dir (φ i u)) (R i (dir (φ i u))) (m i (dir (φ i u)))=F i u) :
    ∃ (γ : ℝ → Space) (hper : Periodic γ (2*π)),
      ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ IsClosedEmbedding (hper.lift : Real.Angle → Space) ∧
      (∀ i, ∀ᶠ u in 𝓝 0, γ (φ i u)=F i u) ∧
      (∀ x∈range γ, (∀ i, x≠F i 0) → 2<‖x-HelicalContact.center 0‖) := by
  classical
  obtain ⟨V,ho,dis⟩ := (finite_range p).t2_separation
  have neigh (i : Fin 3) : ∃ U : Set Plane, IsOpen U ∧ p i∈U ∧ U⊆V (p i) ∧
      ∀ x∈U, ContDiffAt ℝ ∞ (R i) x ∧ ContDiffAt ℝ ∞ (m i) x ∧ (x≠p i → 2<R i x) := by
    have h : ∀ᶠ x in 𝓝 (p i), x∈V (p i) ∧ ContDiffAt ℝ ∞ (R i) x ∧
        ContDiffAt ℝ ∞ (m i) x ∧ (x≠p i → 2<R i x) := by
      filter_upwards [(ho (p i)).2.mem_nhds (ho (p i)).1,smooth i,strict i] with x hx hy hz
      exact ⟨hx,hy.1,hy.2,hz⟩
    obtain ⟨U,sub,op,hi⟩ := mem_nhds_iff.mp h
    exact ⟨U,op,hi,fun x hx => (sub hx).1,fun x hx => (sub hx).2⟩
  choose U op hi into dat using neigh
  have apart : Pairwise (fun i j => Disjoint (U i) (U j)) := fun i j ne =>
    (dis (mem_range_self i) (mem_range_self j) (inj.ne ne)).mono (into i) (into j)
  obtain ⟨S,h,sS,sh,eqnear,lo,iff⟩ := glue_fields op hi apart
    (fun i x hx => (dat i x hx).1.contDiffWithinAt)
    (fun i x hx => (dat i x hx).2.1.contDiffWithinAt) atPole
    (fun i x hx => (dat i x hx).2.2)
  have pieces (i : Fin 3) : ∀ᶠ u in 𝓝 0, curve S h (φ i u)=F i u := by
    filter_upwards [(phase i).eventually (eqnear i).1,(phase i).eventually (eqnear i).2,agree i]
      with u hr hm eq
    change bodyPoint _ _ _=_
    rw [hr,hm]
    exact eq
  obtain ⟨sm,rg,emb⟩ := curve_geometry sS sh (fun q => by linarith [lo q])
  refine ⟨curve S h,curve_periodic S h,sm,rg,emb,pieces,?_⟩
  rintro _ ⟨t,rfl⟩ ne
  have away : dir t∉range p := by
    rintro ⟨i,eq⟩
    apply ne i
    have same : dir t=dir (φ i 0) := eq.symm.trans (start i).symm
    have eq0 : (fun u => curve S h (φ i u)) =ᶠ[𝓝 0] F i := pieces i
    exact (show curve S h t=curve S h (φ i 0) by simp [curve,same]).trans eq0.eq_of_nhds
  have strictR : 2<S (dir t) := lt_of_le_of_ne (lo _) (fun e => away ((iff _).mp e.symm))
  have e := physical_power (dir_unit t) (S (dir t)) (h (dir t))
  change ‖curve S h t-HelicalContact.center 0‖^2-4=_ at e
  nlinarith [norm_nonneg (curve S h t-HelicalContact.center 0),
    sq_pos_of_pos (sub_pos.mpr strictR)]

end Crossings.SmoothHelixAssembly
