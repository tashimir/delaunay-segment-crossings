-- The embedding exhibiting a change of contacts.
import Crossings.SoCG.InterfaceGraphAtlas
import Crossings.SoCG.InterfaceExample

noncomputable section
namespace Crossings.SoCG.InterfaceApplication
open Set Metric RegularManifold Secant InterfaceExample
open MovingProfileGeometry
open scoped ContDiff

theorem image_as_graph (m : ℕ) : InterfaceGraphAtlas.G '' InterfaceGraphAtlas.source m = imageG m := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,u,H,rfl⟩,rfl⟩
    refine ⟨x,u,?_,?_⟩
    · simpa [MovingProfilePower.level] using (eq_sub_iff_add_eq.mp (by simpa [MovingProfilePower.level] using H : x^2=1-‖u‖^2))
    · exact (graph_site x u).symm
  · rintro _ ⟨x,u,H,rfl⟩
    refine ⟨site (ContinuousLinearMap.id ℝ _) x u, ⟨x,u,?_,rfl⟩, graph_site x u⟩
    simp only [MovingProfilePower.level, zero_mul,zero_div,sub_zero]
    linarith

def atlas (m : ℕ) : EmbeddedAtlas (Secant.Site (m+1)) (imageG m) (Fin ((m+1)+1) × Bool) :=
  image_as_graph m ▸ InterfaceGraphAtlas.atlas m

theorem compact (m : ℕ) : IsCompact (imageG m) := by
  rw [← image_as_graph]
  exact (MovingProfileAtlas.compact 0 le_rfl (ContinuousLinearMap.id ℝ _)).image
    (InterfaceGraphAtlas.G_smooth m).continuous

def model (m : ℕ) := InterfaceGraphAtlas.coordinates m '' imageG m

theorem model_compact (m : ℕ) : IsCompact (model m) :=
  (compact m).image (InterfaceGraphAtlas.coordinates m).continuous

end Crossings.SoCG.InterfaceApplication
