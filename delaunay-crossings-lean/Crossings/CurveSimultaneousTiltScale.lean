-- Removing the singular powers of h from the exact-family sphere tilt.
import Crossings.CurveSimultaneousTilt

noncomputable section
namespace Crossings.CurveSimultaneousTiltScale

open Set Filter Metric Topology Crossings.CircleGeometry Crossings.CurveSimultaneousTilt

structure Family where
  plus : ℝ → Space
  minus : ℝ → Space
  front : ℝ → Space
  velocity : ℝ → Space
  ap : ℝ × ℝ → ℝ
  am : ℝ × ℝ → ℝ
  af : ℝ × ℝ → ℝ
  sf : ℝ × ℝ → ℝ

def reference (H : Family) (t : ℝ) : Model :=
  (![H.plus t-H.front t,H.minus t-H.front t,H.velocity t],
    ![H.ap (t,t),H.am (t,t),H.af (t,t)])

structure Regular (H : Family) (t : ℝ) : Prop where
  plus : ContinuousAt H.plus t
  minus : ContinuousAt H.minus t
  front : ContinuousAt H.front t
  velocity : ContinuousAt H.velocity t
  ap : ContinuousAt H.ap (t,t)
  am : ContinuousAt H.am (t,t)
  af : ContinuousAt H.af (t,t)
  sf : ContinuousAt H.sf (t,t)
  trace : H.sf (t,t) = 4*H.af (t,t)

abbrev Window := ℝ × ℝ × ℝ × ℝ

def normalized (H : Family) (side : Bool) (p : Window × ℝ) : TiltData :=
  let t := p.1.1
  let e := p.1.2.1
  let F := p.1.2.2.1
  let U := p.1.2.2.2
  let w := p.2
  let k := if side then e else 0
  let τ := t+k*w^3
  let r := t+e*w^3
  let f := t+F*w^2
  let u := t+U*w^2
  (![H.plus t-H.front f,H.minus r-H.front f,H.velocity u],
    ![H.ap (t,τ)*k^2,H.am (r,τ)*(e-k)^2,H.af (f,τ)*(F-k*w)^4*w^2],
    H.sf (u,τ)*(U-k*w)^3)

theorem zero_scale (H : Family) (p : Window) (side : Bool) (h : Regular H p.1) :
    normalized H side (p,0) = endData (reference H p.1) p.2.1 p.2.2.2 side := by
  cases side <;> simp [normalized,reference,endData,h.trace]

theorem reference_cont (H : Family) {t : ℝ} (h : Regular H t) : ContinuousAt (reference H) t := by
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact h.plus.sub h.front
    · exact h.minus.sub h.front
    · exact h.velocity
  · apply continuousAt_pi.mpr
    intro i
    have d := (continuousAt_id (x:=t)).prodMk continuousAt_id
    fin_cases i
    · exact h.ap.comp (f:=fun z:ℝ => (z,z)) d
    · exact h.am.comp (f:=fun z:ℝ => (z,z)) d
    · exact h.af.comp (f:=fun z:ℝ => (z,z)) d

theorem continuous_zero (H : Family) (s : Window) (side : Bool) (h : Regular H s.1) :
    ContinuousAt (normalized H side) (s,0) := by
  let t (p : Window × ℝ) := p.1.1
  let e (p : Window × ℝ) := p.1.2.1
  let F (p : Window × ℝ) := p.1.2.2.1
  let U (p : Window × ℝ) := p.1.2.2.2
  let k (p : Window × ℝ) := if side then e p else 0
  let w (p : Window × ℝ) := p.2
  let τ (p : Window × ℝ) := t p+k p*w p^3
  let r (p : Window × ℝ) := t p+e p*w p^3
  let f (p : Window × ℝ) := t p+F p*w p^2
  let u (p : Window × ℝ) := t p+U p*w p^2
  have ct : Continuous t := by fun_prop
  have ce : Continuous e := by fun_prop
  have cU : Continuous U := by fun_prop
  have cF : Continuous F := by fun_prop
  have cw : Continuous w := by fun_prop
  have ck : Continuous k := by cases side <;> dsimp [k] <;> fun_prop
  have cτ : Continuous τ := by dsimp [τ]; fun_prop
  have cr : Continuous r := by dsimp [r]; fun_prop
  have cf : Continuous f := by dsimp [f]; fun_prop
  have cu : Continuous u := by dsimp [u]; fun_prop
  have pl : ContinuousAt (H.plus ∘ t) (s,0) := h.plus.comp (f:=t) ct.continuousAt
  have mi : ContinuousAt (H.minus ∘ r) (s,0) := h.minus.comp_of_eq cr.continuousAt (by simp [r,t,w])
  have fr : ContinuousAt (H.front ∘ f) (s,0) := h.front.comp_of_eq cf.continuousAt (by simp [f,t,w])
  have ve : ContinuousAt (H.velocity ∘ u) (s,0) := h.velocity.comp_of_eq cu.continuousAt (by simp [u,t,w])
  have cp : ContinuousAt (fun p => H.ap (t p,τ p)) (s,0) :=
    h.ap.comp_of_eq (ct.prodMk cτ).continuousAt (by simp [τ,t,w])
  have cm : ContinuousAt (fun p => H.am (r p,τ p)) (s,0) :=
    h.am.comp_of_eq (cr.prodMk cτ).continuousAt (by simp [r,τ,t,w])
  have cf' : ContinuousAt (fun p => H.af (f p,τ p)) (s,0) :=
    h.af.comp_of_eq (cf.prodMk cτ).continuousAt (by simp [f,τ,t,w])
  have du : ContinuousAt (fun p => H.sf (u p,τ p)) (s,0) :=
    h.sf.comp_of_eq (cu.prodMk cτ).continuousAt (by simp [u,τ,t,w])
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr; intro i; fin_cases i
    · exact pl.sub fr
    · exact mi.sub fr
    · exact ve
  · apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr; intro i; fin_cases i
      · exact cp.mul (ck.pow 2).continuousAt
      · exact cm.mul ((ce.sub ck).pow 2).continuousAt
      · exact (cf'.mul ((cF.sub (ck.mul cw)).pow 4).continuousAt).mul (cw.pow 2).continuousAt
    · exact du.mul ((cU.sub (ck.mul cw)).pow 3).continuousAt

theorem uniform_physical_signs (H : Family) {I : Set ℝ} (hI : IsCompact I) (ne : I.Nonempty)
    (reg : ∀ t∈I, Regular H t)
    (ind : ∀ t∈I, LinearIndependent ℝ ![H.plus t-H.front t,H.minus t-H.front t])
    (sgn : ∀ t∈I, 0<Dplus (reference H t) ∧ Dminus (reference H t)<0 ∧ 0≤H.af (t,t)) :
    ∃ ξ₂ > (0:ℝ), ∃ ω > (0:ℝ), ∀ t∈I, ∀ e∈Icc (1:ℝ) 2,
      ∀ F∈Icc (0:ℝ) ξ₂, ∀ U∈Icc (0:ℝ) ξ₂, ∀ w : ℝ, |w|<ω →
      0<slope (normalized H false ((t,e,F,U),w)) ∧
        slope (normalized H true ((t,e,F,U),w))<0 := by
  let S := reference H '' I
  have comp : IsCompact S := hI.image_of_continuousOn
    (fun t ht => (reference_cont H (reg t ht)).continuousWithinAt)
  obtain ⟨ξ₂,hξ,δ,hδ,two⟩ := endpoint_signs comp (ne.image _)
    (by rintro _ ⟨t,ht,rfl⟩; exact ind t ht)
    (by rintro _ ⟨t,ht,rfl⟩; exact sgn t ht)
  let K : Set Window := I ×ˢ (Icc (1:ℝ) 2 ×ˢ (Icc (0:ℝ) ξ₂ ×ˢ Icc (0:ℝ) ξ₂))
  have hK : IsCompact K := hI.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let S₀ := K ×ˢ ({0}:Set ℝ)
  have hk₀ : IsCompact S₀ := hK.prod isCompact_singleton
  have close (side : Bool) : ∃ ω> (0:ℝ), ∀ p∈K, ∀ w : ℝ, |w|<ω →
      dist (endData (reference H p.1) p.2.1 p.2.2.2 side) (normalized H side (p,w)) < δ := by
    have continuous (z) (hz : z∈S₀) : ContinuousAt (normalized H side) z := by
      rcases z with ⟨p,w⟩
      obtain ⟨hp,hz⟩ := hz
      have eqw : w=0 := hz
      subst w
      exact continuous_zero H p side (reg _ hp.1)
    obtain ⟨ω,hω,estimate⟩ := mem_uniformity_dist.mp
      (hk₀.uniformContinuousAt_of_continuousAt (normalized H side) continuous (dist_mem_uniformity hδ))
    refine ⟨ω,hω,fun p hp w hw => ?_⟩
    have dist0 : dist (p,(0:ℝ)) (p,w)<ω := by
      simpa [Prod.dist_eq,Real.dist_eq] using hw
    have at0 : (p,(0:ℝ)) ∈ S₀ := ⟨hp,rfl⟩
    have bound : dist (normalized H side (p,0)) (normalized H side (p,w))<δ := estimate dist0 at0
    rwa [zero_scale H p side (reg _ hp.1)] at bound
  obtain ⟨ω₀,h₀,m₀⟩ := close false
  obtain ⟨ω₁,h₁,m₁⟩ := close true
  refine ⟨ξ₂,hξ,min ω₀ ω₁,lt_min h₀ h₁,?_⟩
  intro t ht e he F hF U hU w hw
  have ss := two _ (mem_image_of_mem (reference H) ht) e he U hU
  have win : (t,e,F,U)∈K := ⟨ht,he,hF,hU⟩
  exact ⟨ss.1 _ (m₀ _ win _ (hw.trans_le (min_le_left ..))),
    ss.2 _ (m₁ _ win _ (hw.trans_le (min_le_right ..)))⟩

theorem actual_derivative (H : Family) (P : Space → ℝ) (t e F U w : ℝ)
    (hw : w≠0) (side : Bool) :
    let k := if side then e else 0
    let τ := t+k*w^3
    let r := t+e*w^3
    let f := t+F*w^2
    let u := t+U*w^2
    let x := H.plus t-H.front f
    let y := H.minus r-H.front f
    let L := interpolant (H.front f) x y (P (H.plus t)) (P (H.minus r)) (P (H.front f))
    P (H.plus t) = H.ap (t,τ)*(t-τ)^2 →
    P (H.minus r) = H.am (r,τ)*(r-τ)^2 →
    P (H.front f) = H.af (f,τ)*(f-τ)^4 →
    HasDerivAt (fun j => P (H.front j)) (H.sf (u,τ)*(u-τ)^3) u →
    HasDerivAt H.front (H.velocity u) u →
    HasDerivAt (fun j => (P (H.front j)-L.eval (H.front j))/(w^3)^2)
      (slope (normalized H side ((t,e,F,U),w))) u := by
  intro k τ r f u x y L plus minus front pow' vel
  have eqP : P (H.plus t)/(w^3)^2 = H.ap (t,τ)*k^2 := by
    rw [plus]; dsimp [τ]; field_simp; ring
  have eqM : P (H.minus r)/(w^3)^2 = H.am (r,τ)*(e-k)^2 := by
    rw [minus]; dsimp [r,τ]; field_simp; ring
  have eqF : P (H.front f)/(w^3)^2 = H.af (f,τ)*(F-k*w)^4*w^2 := by
    rw [front]; dsimp [f,τ]; field_simp; ring
  have du : H.sf (u,τ)*(u-τ)^3/(w^3)^2 = H.sf (u,τ)*(U-k*w)^3 := by
    dsimp [u,τ]; field_simp; ring
  have deriv := normalized_derivative vel pow' (H.front f) x y (P (H.plus t)) (P (H.minus r)) (P (H.front f)) (w^3)
  change HasDerivAt _ (slope (![x,y,H.velocity u],
    ![P (H.plus t)/(w^3)^2,P (H.minus r)/(w^3)^2,P (H.front f)/(w^3)^2],
    H.sf (u,τ)*(u-τ)^3/(w^3)^2)) u at deriv
  rw [eqP,eqM,eqF,du] at deriv
  exact deriv

end Crossings.CurveSimultaneousTiltScale
