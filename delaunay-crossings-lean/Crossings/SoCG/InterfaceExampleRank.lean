-- Rank conditions at the change of contacts.
import Crossings.SoCG.InterfaceExample
import Crossings.RegularContacts

noncomputable section
namespace Crossings.SoCG.InterfaceExample
open Set Real Metric MovingProfileGeometry MovingProfileCoordinates MovingProfileTangents MovingProfileSpan MovingProfilePower
open RegularContacts RegularManifold Filter
open scoped InnerProductSpace Topology

def horizontalMap (m : ℕ) : Base m →L[ℝ] Ambient m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Base m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Base m) ℝ)

def verticalMap (m : ℕ) : Ambient m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Base m) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Base m) ℝ).toContinuousLinearMap

def baseMap (m : ℕ) : Ambient m →L[ℝ] Base m :=
  (ContinuousLinearMap.fst ℝ (Base m) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Base m) ℝ).toContinuousLinearMap

def poles (m : ℕ) : Set (Ambient m) := {pole m 1,pole m (-1)}

private theorem tangent_upper (m : ℕ) (s : ℝ) :
    tangent (imageG m) (pole m s) ≤ (verticalMap m).ker := by
  let U := Secant.Site (m+1)
  let L := (param U U).comp (baseMap m)
  let p := pole m s
  let f (y : Ambient m) := (L y) 0 * ‖L y‖^2
  have L0 : L p=0 := param_site _ _ _
  have coord := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (m+1))).hasFDerivAt.comp p L.hasFDerivAt
  have dg := coord.mul (L.hasFDerivAt (x:=p)).norm_sq
  have df : HasFDerivAt f (0 : Ambient m →L[ℝ] ℝ) p := by
    convert dg using 1 <;> simp [f,Function.comp_def,L0,Pi.mul_def]
  have id : EqOn (verticalMap m) f (imageG m) := by
    rintro y ⟨x,u,leaf,rfl⟩
    have q : L (point x u)=u := param_site _ _ _
    change u 0 * ‖u‖^2 = L (point x u) 0 * ‖L (point x u)‖^2
    rw [q]
  have vp : verticalMap m p=f p := by change (0:U) 0 * ‖(0:U)‖^2 = _; simp [f,L0]
  have dv : HasFDerivWithinAt f (verticalMap m) (imageG m) p :=
    (verticalMap m).hasFDerivAt.hasFDerivWithinAt.congr id.symm vp.symm
  apply Submodule.span_le.mpr
  intro w hw
  exact dv.unique_on df.hasFDerivWithinAt hw

private theorem tangent_lower {m : ℕ} {s : ℝ} {w : Base m}
    (pr : Probe (surface 0 (ContinuousLinearMap.id ℝ (Secant.Site (m+1))))
      (site (ContinuousLinearMap.id ℝ _) s (0:Secant.Site (m+1))) w) :
    horiz w ∈ tangent (imageG m) (pole m s) := by
  obtain ⟨f,fp,df,on⟩ := pr
  let g : ℝ → Ambient m := fun t => graph (f t)
  have gp : g 0=pole m s := by simp [g,fp,pole]
  have der : HasDerivAt g (horiz w) 0 := graph_path df fp
  have img : g '' {t | f t∈surface 0 (ContinuousLinearMap.id ℝ (Secant.Site (m+1)))} ⊆ imageG m := by
    rintro y ⟨t,⟨x,u,leaf,hu⟩,rfl⟩
    exact ⟨x,u,by simp [level] at leaf; linarith,by simp [g,← hu]⟩
  have T : (1:ℝ)∈tangentConeAt ℝ {t | f t∈surface 0 (ContinuousLinearMap.id ℝ (Secant.Site (m+1)))} 0 :=
    by rw [tangentConeAt_of_mem_nhds on]; trivial
  have mem := tangentConeAt_mono img (der.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone T)
  apply Submodule.subset_span
  simpa [gp] using mem

theorem span_eq_horizontal (m : ℕ) :
    contactSpan (tangent (imageG m)) (poles m) = (verticalMap m).ker := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w (hc|ht)
    · obtain ⟨a,ha,b,hb,rfl⟩ := hc
      have hpol (p : Ambient m) (hp : p ∈ poles m) : verticalMap m p=0 := by
        rcases hp with rfl | hp
        · change (0:Secant.Site (m+1)) 0 * ‖(0:Secant.Site (m+1))‖^2 = _; simp
        · rw [mem_singleton_iff.mp hp]
          change (0:Secant.Site (m+1)) 0 * ‖(0:Secant.Site (m+1))‖^2 = _; simp
      change verticalMap m (a-b)=0
      rw [map_sub,hpol a ha,hpol b hb,sub_zero]
    · obtain ⟨a,ha⟩ := mem_iUnion.mp ht
      obtain ⟨hp,hw⟩ := mem_iUnion.mp ha
      rcases hp with rfl|hp
      · exact tangent_upper m 1 hw
      · rw [mem_singleton_iff.mp hp] at hw
        exact tangent_upper m (-1) hw
  · let U := Secant.Site (m+1)
    let P := ContinuousLinearMap.id ℝ U
    let S := contactSpan (tangent (imageG m)) (poles m)
    let W := S.comap (horizontalMap m).toLinearMap
    have ch : site P 1 (0:U)-site P (-1) (0:U) ∈ W := by
      change horizontalMap m (site P 1 0-site P (-1) 0) ∈ S
      rw [map_sub]
      apply Submodule.subset_span
      exact Or.inl ⟨_,Or.inl rfl,_,Or.inr rfl,by simp [horizontalMap,pole,point,P,U]⟩
    have top : W=⊤ := MovingProfileSpan.span P (fun z => ⟨z,rfl⟩) (by norm_num) (0:U) W ch (fun v => by
      have pos : 0<level 0 (‖(0:U)‖^2) := by simp [level]
      obtain ⟨b,up,dn⟩ := probes P 0 (0:U) v pos
      simp [level] at up dn
      have inc (s : ℝ) (hs : pole m s ∈ poles m) {w : Base m} (hw : horiz w∈tangent (imageG m) (pole m s)) : w∈W := by
        apply Submodule.subset_span
        exact Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hs,hw⟩⟩)
      exact ⟨b,inc 1 (Or.inl rfl) (tangent_lower up),inc (-1) (Or.inr rfl) (tangent_lower dn)⟩)
    intro z hz
    have inc : horizontalMap m z.ofLp.1 ∈ S := (show z.ofLp.1 ∈ W from top ▸ Submodule.mem_top)
    have e : horizontalMap m z.ofLp.1 = z := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (show 0=z.ofLp.2 from hz.symm)
    exact e ▸ inc

theorem extra_sides (m : ℕ) :
    verticalMap m (point 0 (-(unit m))) < 0 ∧ 0 < verticalMap m (point 0 (unit m)) := by
  change (-unit m) 0 * ‖-(unit m)‖^2 < 0 ∧ 0 < unit m 0 * ‖unit m‖^2
  simp [unit_coord,unit_norm]

end Crossings.SoCG.InterfaceExample
