-- Ordinary contacts on the model surface.
import Crossings.SoCG.TransverseCellCountOrdinary
import Crossings.SoCG.InterfaceExampleFacts
import Crossings.SoCG.InterfaceExampleGrowth

noncomputable section
namespace Crossings.SoCG.InterfaceExample
open Set Metric Real RegularManifold Secant

theorem all_ordinary {m : ℕ} {ι : Type*} (atlas : EmbeddedAtlas (Site (m+1)) (imageG m) ι)
    {c : Ambient m} {R : ℝ} (hc : ((0:Ambient m),c,R)∈SupportFamily.family (imageG m) univ)
    (p : imageG m) (hp : p.val∈sphere c R) :
    OrdinaryLocus.Ordinary atlas.chart (c,R) p := by
  obtain ⟨t,ht,rfl,rfl⟩ := centres hc
  have hpole {s : ℝ} (hs : s^2=1) (he : p.val=pole m s) :
      OrdinaryLocus.Ordinary atlas.chart (axis m t, radius t) p :=
    TransverseCellCount.ordinary_of_ambient_growth atlas _ p (η:=1/4) (by norm_num) (pole_ambient_growth hs ht he)
  have endpt {s : ℝ} (hs : s=1 ∨ s= -1) (he : t=2*s) :
      OrdinaryLocus.Ordinary atlas.chart (axis m t, radius t) p := by
    have hmem : p.val ∈ insert (point 0 (s • unit m)) (poles m) := by
      rw [← end_contacts m hs,← he]
      exact ⟨p.property,hp⟩
    rcases hmem with ex | h
    · rw [he]
      exact TransverseCellCount.ordinary_of_ambient_growth atlas _ p (η:=1/28) (by norm_num) (extra_ambient_growth hs ex)
    · rcases h with hp'|hp'
      · exact hpole (by norm_num : (1:ℝ)^2=1) hp'
      · exact hpole (by norm_num : (-1:ℝ)^2=1) (mem_singleton_iff.mp hp')
  rcases lt_or_eq_of_le ht.1 with hlo|eq
  · rcases lt_or_eq_of_le ht.2 with hhi|eq
    · obtain ⟨x,u,leaf,site⟩ := p.property
      have hx := (mid_contact_iff leaf ⟨hlo,hhi⟩).mp (site ▸ hp)
      subst u
      exact hpole (by simpa using leaf) site.symm
    · exact endpt (s:=1) (Or.inl rfl) (by linarith)
  · exact endpt (s:= -1) (Or.inr rfl) (by linarith)
end Crossings.SoCG.InterfaceExample
