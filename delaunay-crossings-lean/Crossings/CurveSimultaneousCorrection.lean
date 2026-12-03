-- Uniform size of the actual affine correction for every intermediate tilt.
import Crossings.CurveSimultaneousTiltRoot

noncomputable section
namespace Crossings.CurveSimultaneousCorrection

open Set Filter Metric Topology Crossings.CircleGeometry Crossings.SupportSlopes
open Crossings.CurveSimultaneousTilt Crossings.CurveSimultaneousTiltScale Crossings.CurveSimultaneousTiltRoot
open scoped InnerProductSpace

def scaled (H : Family) (z : Window × ℝ) : PlaneData :=
  let t := z.1.1
  let e := z.1.2.1
  let F := z.1.2.2.1
  let k := z.1.2.2.2
  let w := z.2
  let τ := t+k*w^3
  let r := t+e*w^3
  let f := t+F*w^2
  (![H.front f,H.plus t-H.front f,H.minus r-H.front f],
    ![H.ap (t,τ)*k^2,H.am (r,τ)*(e-k)^2,H.af (f,τ)*(F-k*w)^4*w^2])

private theorem continuous_scaled (H : Family) (s : Window) (reg : Regular H s.1) :
    ContinuousAt (scaled H) (s,0) := by
  let t (z : Window × ℝ) := z.1.1
  let e (z : Window × ℝ) := z.1.2.1
  let F (z : Window × ℝ) := z.1.2.2.1
  let k (z : Window × ℝ) := z.1.2.2.2
  let w (z : Window × ℝ) := z.2
  let τ (z : Window × ℝ) := t z+k z*w z^3
  let r (z : Window × ℝ) := t z+e z*w z^3
  let f (z : Window × ℝ) := t z+F z*w z^2
  have ct : Continuous t := by fun_prop
  have ce : Continuous e := by fun_prop
  have cF : Continuous F := by fun_prop
  have ck : Continuous k := by fun_prop
  have cw : Continuous w := by fun_prop
  have cτ : Continuous τ := by dsimp [τ]; fun_prop
  have cr : Continuous r := by dsimp [r]; fun_prop
  have cf : Continuous f := by dsimp [f]; fun_prop
  have pl : ContinuousAt (H.plus ∘ t) (s,0) := reg.plus.comp (f:=t) ct.continuousAt
  have mi : ContinuousAt (H.minus ∘ r) (s,0) := reg.minus.comp_of_eq cr.continuousAt (by simp [r,t,w])
  have fr : ContinuousAt (H.front ∘ f) (s,0) := reg.front.comp_of_eq cf.continuousAt (by simp [f,t,w])
  have cp : ContinuousAt (fun z => H.ap (t z,τ z)) (s,0) :=
    reg.ap.comp_of_eq (ct.prodMk cτ).continuousAt (by simp [τ,t,w])
  have cm : ContinuousAt (fun z => H.am (r z,τ z)) (s,0) :=
    reg.am.comp_of_eq (cr.prodMk cτ).continuousAt (by simp [r,τ,t,w])
  have cf' : ContinuousAt (fun z => H.af (f z,τ z)) (s,0) :=
    reg.af.comp_of_eq (cf.prodMk cτ).continuousAt (by simp [f,τ,t,w])
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr; intro i; fin_cases i
    · exact fr
    · exact pl.sub fr
    · exact mi.sub fr
  · apply continuousAt_pi.mpr; intro i; fin_cases i
    · exact cp.mul (ck.pow 2).continuousAt
    · exact cm.mul ((ce.sub ck).pow 2).continuousAt
    · exact (cf'.mul ((cF.sub (ck.mul cw)).pow 4).continuousAt).mul (cw.pow 2).continuousAt

private theorem physical (H : Family) (P : ℝ → Space → ℝ) {J : Set ℝ} (data : PowerOn H P J)
    (t e F k w : ℝ) (tJ : t∈J) (τJ : t+k*w^3∈J) (rJ : t+e*w^3∈J) (fJ : t+F*w^2∈J) :
    let L := correction H P t e F w k
    let q := scaled H ((t,e,F,k),w)
    (L.grad,L.intercept)=planeVector (q.1,(w^3)^2 • q.2) := by
  intro L q
  have heights : (![P (t+k*w^3) (H.plus t),P (t+k*w^3) (H.minus (t+e*w^3)),
      P (t+k*w^3) (H.front (t+F*w^2))] : Fin 3 → ℝ) = (w^3)^2 • q.2 := by
    ext i; fin_cases i <;> dsimp [q,scaled]
    · rw [data.plus _ tJ _ τJ]; ring
    · rw [data.minus _ rJ _ τJ]; ring
    · rw [data.front _ fJ _ τJ]; ring
  rw [←heights]
  rfl

theorem uniform_correction (H : Family) (P : ℝ → Space → ℝ) {I J : Set ℝ}
    (comp : IsCompact I) (ne : I.Nonempty) (sub : I⊆interior J) (data : PowerOn H P J)
    (reg : ∀ t∈I, Regular H t)
    (ind : ∀ t∈I, LinearIndependent ℝ ![H.plus t-H.front t,H.minus t-H.front t])
    {Γ : Set Space} (compact_curve : IsCompact Γ) {ξ : ℝ} (hξ : 0<ξ) :
    ∃ C > (0:ℝ), ∃ ω > (0:ℝ), ∀ t∈I, ∀ e∈Icc (1:ℝ) 2, ∀ F∈Icc (0:ℝ) ξ,
      ∀ k∈Icc (0:ℝ) e, ∀ w∈Ioo (0:ℝ) ω,
        let L := correction H P t e F w k
        ‖L.grad‖ ≤ C*(w^3)^2 ∧ |L.intercept| ≤ C*(w^3)^2 ∧
          ∀ x∈Γ, |L.eval x| ≤ C*(w^3)^2 := by
  let K : Set Window := I ×ˢ (Icc (1:ℝ) 2 ×ˢ (Icc (0:ℝ) ξ ×ˢ Icc (0:ℝ) 2))
  let S := K ×ˢ ({0}:Set ℝ)
  have compK : IsCompact K := comp.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have compS : IsCompact S := compK.prod isCompact_singleton
  have cont (z) (hz : z∈S) : ContinuousAt (scaled H) z := by
    rcases z with ⟨s,w⟩
    obtain ⟨hs,hw⟩ := hz
    have eqw : w=0 := hw
    subst w
    exact continuous_scaled H s (reg s.1 hs.1)
  let A := scaled H '' S
  have compA : IsCompact A := compS.image_of_continuousOn (fun z hz => (cont z hz).continuousWithinAt)
  obtain ⟨t₀,ht₀⟩ := ne
  have neS : S.Nonempty := ⟨((t₀,1,0,0),0),⟨ht₀,⟨le_rfl,by norm_num⟩,⟨le_rfl,hξ.le⟩,⟨le_rfl,by norm_num⟩⟩,rfl⟩
  have indA (a : PlaneData) (ha : a∈A) : LinearIndependent ℝ ![a.1 1,a.1 2] := by
    obtain ⟨⟨s,w⟩,hs,rfl⟩ := ha
    have h0 : w=0 := hs.2
    subst w
    simpa [scaled] using ind _ hs.1.1
  obtain ⟨C,hC,δ,hδ,bd⟩ := uniform_plane_bound compA (neS.image _) indA
  obtain ⟨η,hη,near⟩ := mem_uniformity_dist.mp
    (compS.uniformContinuousAt_of_continuousAt (scaled H) cont (dist_mem_uniformity hδ))
  obtain ⟨η',hη',phase⟩ := window_inside comp sub hξ
  obtain ⟨R,hR⟩ := compact_curve.isBounded.exists_norm_le
  let R' := max R 0 + 1
  have hr : 1≤R' := by dsimp [R']; linarith [le_max_right R 0]
  refine ⟨C*R',mul_pos hC (by linarith),min η η',lt_min hη hη',?_⟩
  intro t ht e he F hF k hk w hw L
  let p : Window := (t,e,F,k)
  have k2 : k≤2 := hk.2.trans he.2
  have s0 : (p,(0:ℝ))∈S := ⟨⟨ht,he,hF,hk.1,k2⟩,rfl⟩
  have close : dist (p,(0:ℝ)) (p,w)<η := by
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hw.1] using And.intro hη (hw.2.trans_le (min_le_left ..))
  have nearA : dist (scaled H (p,0)) (scaled H (p,w)) < δ := near close s0
  obtain ⟨ear,fr⟩ := phase _ ht _ ⟨hw.1,hw.2.trans_le (min_le_right ..)⟩
  have eqn := physical H P data t e F k w (interior_subset (sub ht))
    (ear _ ⟨hk.1,k2⟩) (ear _ ⟨le_trans zero_le_one he.1,he.2⟩) (fr _ hF)
  have bdp := bd _ (mem_image_of_mem _ s0) _ nearA (w^3)
  have combined : ‖(L.grad,L.intercept)‖ ≤ C*(w^3)^2 := by
    rw [eqn]
    exact bdp
  have gr := (norm_fst_le (L.grad,L.intercept)).trans combined
  have offset : |L.intercept| ≤ C*(w^3)^2 := (norm_snd_le (L.grad,L.intercept)).trans combined
  have H0 : 0≤C*(w^3)^2 := mul_nonneg hC.le (sq_nonneg _)
  have upper : C*(w^3)^2 ≤ C*R'*(w^3)^2 := by
    simpa only [mul_one,mul_right_comm C ((w^3)^2)] using mul_le_mul_of_nonneg_left hr H0
  refine ⟨gr.trans upper,offset.trans upper,?_⟩
  intro x hx
  have Hx : ‖x‖ + 1 ≤ R' := by dsimp [R']; linarith [hR x hx,le_max_left R 0]
  calc
    |L.eval x| ≤ |⟪L.grad,x⟫_ℝ|+|L.intercept| := abs_add_le ..
    _ ≤ ‖L.grad‖*‖x‖+|L.intercept| := add_le_add (abs_real_inner_le_norm L.grad x) le_rfl
    _ ≤ C*(w^3)^2*‖x‖+C*(w^3)^2 := add_le_add (mul_le_mul_of_nonneg_right gr (norm_nonneg _)) offset
    _ = (C*(w^3)^2)*(‖x‖+1) := by ring
    _ ≤ (C*(w^3)^2)*R' := mul_le_mul_of_nonneg_left Hx H0
    _ = _ := by ring
end Crossings.CurveSimultaneousCorrection
