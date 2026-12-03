-- The physical supporting ball and its full contact set throughout the phase interval.
import Crossings.HelixGlobal

noncomputable section
namespace Crossings.HelixSphereTrace
open Set Metric CircleGeometry HelicalAngularCharts HelicalContact ExactFamilyCharts HelixGlobal

theorem support {Γ : Set Space} {T η : ℝ} (h : Hyp (charts Γ T η)) :
    ∀ t∈Icc 0 T, Disjoint (ball (center t) 2) Γ ∧
      sphere (center t) 2 ∩ Γ = range (fun i : Fin 3 => helix i t) := by
  intro t ht
  let g := charts Γ T η
  have tm : t∈g.T := ht
  have tj : t∈g.J := h.time_chart tm
  have contact (i : Fin 3) : helix i t ∈ Γ ∧ power t (helix i t)=0 := by
    fin_cases i
    · refine ⟨h.front_sites tj,?_⟩
      rw [← charts_power Γ T η]
      exact (h.factorF t ht t tj).trans (by simp)
    · refine ⟨h.rear_sites true tj,?_⟩
      rw [← charts_power Γ T η]
      exact (h.factorR true t ht t tj).trans (by simp)
    · refine ⟨h.rear_sites false tj,?_⟩
      rw [← charts_power Γ T η]
      exact (h.factorR false t ht t tj).trans (by simp)
  have outside {x : Space} (hx : x∈Γ) (ne : x∉range (fun i : Fin 3 => helix i t)) :
      0<power t x := by
    rw [← charts_power Γ T η]
    apply h.strict t ht x hx
    · exact fun e => ne ⟨0,e.symm⟩
    · exact fun e => ne ⟨1,e.symm⟩
    · exact fun e => ne ⟨2,e.symm⟩
  have nonnegative {x : Space} (hx : x∈Γ) : 0≤power t x := by
    by_cases hr : x∈range (fun i : Fin 3 => helix i t)
    · obtain ⟨i,rfl⟩ := hr
      exact (contact i).2.ge
    · exact (outside hx hr).le
  constructor
  · apply disjoint_left.mpr
    intro x xb hx
    have pos := nonnegative hx
    rw [mem_ball,dist_eq_norm] at xb
    unfold power at pos
    nlinarith [norm_nonneg (x-center t)]
  · ext x
    constructor
    · rintro ⟨s,hx⟩
      by_contra hn
      have pos := outside hx hn
      rw [mem_sphere,dist_eq_norm] at s
      norm_num [power,s] at pos
    · rintro ⟨i,rfl⟩
      refine ⟨?_,(contact i).1⟩
      have z := (contact i).2
      rw [mem_sphere,dist_eq_norm]
      unfold power at z
      nlinarith [norm_nonneg (helix i t-center t)]

end Crossings.HelixSphereTrace
