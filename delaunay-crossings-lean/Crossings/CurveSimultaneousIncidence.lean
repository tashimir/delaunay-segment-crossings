-- The root of the physical tilt supplies one circumsphere through four affinely independent sites in the exact-family construction.
import Crossings.CurveSimultaneousTiltRoot

noncomputable section
namespace Crossings.CurveSimultaneousIncidence

open Set Filter Metric Topology Crossings.CircleGeometry Crossings.SupportSlopes Crossings.SphereSupport
open Crossings.CurveSimultaneousTilt Crossings.CurveSimultaneousTiltScale Crossings.CurveSimultaneousTiltRoot
open scoped InnerProductSpace

def tiltedPlane (H : Family) (Φ : ℝ → Plane Space) (t e F w k : ℝ) : Plane Space :=
  let B := Φ (t+k*w^3)
  let L := correction H (fun τ => gap height (Φ τ)) t e F w k
  ⟨B.grad+L.grad,B.intercept+L.intercept⟩

theorem corrected_gap (H : Family) (Φ : ℝ → Plane Space) (t e F w k u : ℝ) :
    corrected H (fun τ => gap height (Φ τ)) t e F w k u =
      gap height (tiltedPlane H Φ t e F w k) (H.front u)/(w^3)^2 := by
  let L := correction H (fun τ => gap height (Φ τ)) t e F w k
  let B := Φ (t+k*w^3)
  let z := H.front u
  change (height z-(⟪B.grad,z⟫_ℝ+B.intercept)-(⟪L.grad,z⟫_ℝ+L.intercept))/_ =
    (height z-(⟪B.grad+L.grad,z⟫_ℝ+(B.intercept+L.intercept)))/_
  rw [inner_add_left]
  ring

theorem independent_four {a b f g : Space} (ind : LinearIndependent ℝ ![a-f,b-f])
    (off : g∉affineSpan ℝ ({a,b,f}:Set Space)) :
    AffineIndependent ℝ (![a,b,f,g] : Fin 4 → Space) := by
  let L := affineSpan ℝ ({a,b,f}:Set Space)
  have mem (x : Space) (hx : x∈({a,b,f}:Set Space)) : x∈L := subset_affineSpan ℝ _ hx
  have hf := mem f (by simp)
  have ha := mem a (by simp)
  have hb := mem b (by simp)
  have outside : g-f ∉ Submodule.span ℝ (range (![a-f,b-f] : Fin 2 → Space)) := by
    intro h
    rw [show range (![a-f,b-f] : Fin 2 → Space)={a-f,b-f} by
      ext x; constructor
      · rintro ⟨i,rfl⟩; fin_cases i <;> simp
      · rintro (rfl|hx); exact ⟨0,rfl⟩; exact ⟨1,(mem_singleton_iff.mp hx).symm⟩] at h
    obtain ⟨r,s,eqn⟩ := Submodule.mem_span_pair.mp h
    have h₁ := L.smul_vsub_vadd_mem r ha hf hf
    have h₂ := L.smul_vsub_vadd_mem s hb hf h₁
    apply off
    convert! h₂ using 1
    simp only [vsub_eq_sub,vadd_eq_add]
    rw [show g=(r • (a-f)+s • (b-f))+f by rw [eqn,sub_add_cancel]]
    abel
  have tri := linearIndependent_finSnoc.mpr ⟨ind,outside⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 2,
    ←linearIndependent_equiv (finSuccAboveEquiv (2:Fin 4))]
  convert! tri using 1
  funext i
  fin_cases i <;> rfl

private theorem touch_three (H : Family) (Φ : ℝ → Plane Space) (t e F w k : ℝ)
    (ind : LinearIndependent ℝ ![H.plus t-H.front (t+F*w^2),H.minus (t+e*w^3)-H.front (t+F*w^2)]) :
    ∀ x∈({H.plus t,H.minus (t+e*w^3),H.front (t+F*w^2)}:Set Space),
      gap height (tiltedPlane H Φ t e F w k) x=0 := by
  let a := H.plus t
  let b := H.minus (t+e*w^3)
  let f := H.front (t+F*w^2)
  let P := gap height (Φ (t+k*w^3))
  let L := correction H (fun τ => gap height (Φ τ)) t e F w k
  obtain ⟨hf,ha,hb⟩ := interpolates f (a-f) (b-f) (P a) (P b) (P f) ind
  have ea : f+(a-f)=a := by abel
  have eb : f+(b-f)=b := by abel
  rw [ea] at ha
  rw [eb] at hb
  have mark : ∀ x∈({a,b,f} : Set Space), L.eval x=P x := by
    rintro x (rfl|rfl|hx)
    · exact ha
    · exact hb
    · exact (mem_singleton_iff.mp hx) ▸ hf
  intro x hx
  have eqn := mark x hx
  change L.eval x=gap height (Φ (t+k*w^3)) x at eqn
  unfold gap Plane.eval at eqn ⊢
  change _ - (⟪(Φ (t+k*w^3)).grad + L.grad,x⟫_ℝ + ((Φ (t+k*w^3)).intercept+L.intercept))=0
  rw [inner_add_left]
  linarith

private theorem sphere_of_gaps (L : Plane Space) (q : Space) {S : Set Space}
    (hq : gap height L q=0) (hz : ∀ x∈S, gap height L x=0) :
    S ⊆ Metric.sphere (center L) (dist q (center L)) := by
  intro x hx
  have ha := hz x hx
  rw [gap_eq_power_of_plane] at hq ha
  rw [mem_sphere,dist_eq_norm,dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

theorem sphere_at_root (H : Family) (Φ : ℝ → Plane Space) (t e F G w k : ℝ) (hw : w≠0) :
    let a := H.plus t
    let b := H.minus (t+e*w^3)
    let f := H.front (t+F*w^2)
    let g := H.front (t+G*w^2)
    let P := fun τ => gap height (Φ τ)
    let L := tiltedPlane H Φ t e F w k
    LinearIndependent ℝ ![a-f,b-f] →
    0<corrected H P t e F w 0 (t+G*w^2) →
    corrected H P t e F w e (t+G*w^2)<0 →
    corrected H P t e F w k (t+G*w^2)=0 →
    AffineIndependent ℝ (![a,b,f,g] : Fin 4 → Space) ∧
      ∃ r> (0:ℝ), ({a,b,f,g}:Set Space) ⊆ Metric.sphere (center L) r := by
  intro a b f g P L ind pos neg root
  have T j : ∀ x∈({a,b,f}:Set Space), gap height (tiltedPlane H Φ t e F w j) x=0 :=
    touch_three H Φ t e F w j ind
  have off : g∉affineSpan ℝ ({a,b,f}:Set Space) := by
    apply Crossings.CurveQuartetSphere.fourth_off_plane (T 0) (T e)
    intro eqn
    rw [corrected_gap] at pos neg
    change _ < gap height (tiltedPlane H Φ t e F w 0) g/_ at pos
    change gap height (tiltedPlane H Φ t e F w e) g/_ < _ at neg
    rw [eqn] at pos
    linarith
  have zg : gap height L g=0 := by
    rw [corrected_gap] at root
    exact (div_eq_zero_iff.mp root).resolve_right (pow_ne_zero _ (pow_ne_zero _ hw))
  have zf := T k f (by simp)
  have allz : ∀ x∈({a,b,f,g}:Set Space), gap height L x=0 := by
    rintro x (rfl|rfl|rfl|hx)
    · exact T k _ (by simp)
    · exact T k _ (by simp)
    · exact zf
    · exact (mem_singleton_iff.mp hx) ▸ zg
  have all := sphere_of_gaps L f zf allz
  refine ⟨independent_four ind off,dist f (center L),?_,all⟩
  by_contra! hn
  have zero := le_antisymm hn dist_nonneg
  rw [zero,Metric.sphere_zero] at all
  have bf := (mem_singleton_iff.mp (all (by simp : b∈({a,b,f,g}:Set Space)))).trans
    (mem_singleton_iff.mp (all (by simp : f∈({a,b,f,g}:Set Space)))).symm
  exact (linearIndependent_fin2.mp ind).1 (sub_eq_zero.mpr bf)

private theorem gram_iff {x y : Space} : gramDet x y≠0 ↔ LinearIndependent ℝ ![x,y] := by
  simpa [Matrix.det_fin_two,Matrix.gram_apply,gramDet,real_inner_comm y x,pow_two] using
    (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜:=ℝ) (v:=![x,y]))

private theorem triangles_at_scale (H : Family) {I : Set ℝ} (comp : IsCompact I)
    (reg : ∀ t∈I, Regular H t)
    (ind : ∀ t∈I, LinearIndependent ℝ ![H.plus t-H.front t,H.minus t-H.front t])
    (ξ : ℝ) :
    ∃ ω > (0:ℝ), ∀ t∈I, ∀ e∈Icc (1:ℝ) 2, ∀ F∈Icc (0:ℝ) ξ, ∀ w : ℝ, |w|<ω →
      LinearIndependent ℝ ![H.plus t-H.front (t+F*w^2),H.minus (t+e*w^3)-H.front (t+F*w^2)] := by
  let K : Set Window := I ×ˢ (Icc (1:ℝ) 2 ×ˢ (Icc (0:ℝ) ξ ×ˢ {0}))
  have hK : IsCompact K := comp.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton))
  let S := K ×ˢ ({0}:Set ℝ)
  have hS : IsCompact S := (show IsCompact K from hK).prod isCompact_singleton
  let G (z : TiltData) := gramDet (z.1 0) (z.1 1)
  have cG : Continuous G := by
    let E (i : Fin 3) (z : TiltData) := z.1 i
    have ce (i) : Continuous (E i) := by fun_prop
    exact (((ce 0).inner (ce 0)).mul ((ce 1).inner (ce 1))).sub (((ce 0).inner (ce 1)).pow 2)
  let V := {z : Window × ℝ | G (normalized H false z) ≠ 0}
  have inV : S ⊆ interior V := by
    rintro ⟨p,w⟩ ⟨hp,hw⟩
    have ez : w=0 := hw
    subst w
    have pt : G (normalized H false (p,0)) ≠ 0 := by
      rw [zero_scale H p false (reg _ hp.1)]
      exact gram_iff.mpr (ind _ hp.1)
    exact mem_interior_iff_mem_nhds.mpr
      ((cG.continuousAt.comp (continuous_zero H p false (reg _ hp.1))).eventually_ne pt)
  obtain ⟨ω,hω,near⟩ := hS.exists_thickening_subset_open isOpen_interior inV
  refine ⟨ω,hω,?_⟩
  intro t ht e he F hF w hw
  let p : Window := (t,e,F,0)
  have hp : (p,(0:ℝ)) ∈ S := ⟨⟨ht,he,hF,rfl⟩,rfl⟩
  have close : dist (p,w) (p,0)<ω := by simpa [Prod.dist_eq,Real.dist_eq] using hw
  exact gram_iff.mp (interior_subset (near (mem_thickening_iff.mpr ⟨_,hp,close⟩)))

theorem uniform_circumsphere (H : Family) (Φ : ℝ → Plane Space) {I J : Set ℝ}
    (comp : IsCompact I) (ne : I.Nonempty) (sub : I ⊆ interior J)
    (data : PowerOn H (fun τ => gap height (Φ τ)) J)
    (reg : ∀ t∈I, Regular H t)
    (ind : ∀ t∈I, LinearIndependent ℝ ![H.plus t-H.front t,H.minus t-H.front t])
    (sgn : ∀ t∈I, 0<Dplus (reference H t) ∧ Dminus (reference H t)<0 ∧ 0≤H.af (t,t)) :
    ∃ ξ₂ > (0:ℝ), ∃ ω > (0:ℝ), ∀ t∈I, ∀ e∈Icc (1:ℝ) 2, ∀ w∈Ioo (0:ℝ) ω,
      ∀ F∈Icc (0:ℝ) ξ₂, ∀ G∈Icc (0:ℝ) ξ₂, F<G →
        let a := H.plus t
        let b := H.minus (t+e*w^3)
        let f := H.front (t+F*w^2)
        let g := H.front (t+G*w^2)
        AffineIndependent ℝ (![a,b,f,g] : Fin 4 → Space) ∧
          ∃ k∈Ioo 0 e, corrected H (fun τ => gap height (Φ τ)) t e F w k (t+G*w^2)=0 ∧
            ∃ r> (0:ℝ), ({a,b,f,g}:Set Space) ⊆ Metric.sphere (center (tiltedPlane H Φ t e F w k)) r := by
  obtain ⟨ξ,hξ,ω₁,h₁,roots⟩ := uniform_root H _ comp ne sub data reg ind sgn
  obtain ⟨ω₂,h₂,tri⟩ := triangles_at_scale H comp reg ind ξ
  refine ⟨ξ,hξ,min ω₁ ω₂,lt_min h₁ h₂,?_⟩
  intro t ht e he w hw F hF G hG fg
  obtain ⟨pos,neg,k,hk,zero⟩ := roots t ht e he w ⟨hw.1,hw.2.trans_le (min_le_left ..)⟩ F hF G hG fg
  have htri := tri t ht e he F hF w (by rw [abs_of_pos hw.1]; exact hw.2.trans_le (min_le_right ..))
  obtain ⟨hi,r,hr,all⟩ := sphere_at_root H Φ t e F G w k hw.1.ne' htri pos neg zero
  exact ⟨hi,k,hk,zero,r,hr,all⟩

end Crossings.CurveSimultaneousIncidence
