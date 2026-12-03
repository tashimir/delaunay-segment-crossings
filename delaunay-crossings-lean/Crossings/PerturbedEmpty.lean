-- Localization of the physical four-site sphere at a perturbed helical contact.
import Crossings.HelicalContact
import Crossings.CurveTiltExclusion

noncomputable section
namespace Crossings.PerturbedEmpty
open Set Metric CircleGeometry SupportSlopes SphereSupport CurveQuartet
open scoped ContDiff InnerProductSpace

def marked (b : ℝ → Space) (rear : Bool → ℝ → Space) (J : Set ℝ) : Set Space :=
  b '' J ∪ (rear true '' J ∪ rear false '' J)

def guards (rear : Bool → ℝ → Space) (J : Set ℝ) (t r d : ℝ) : Set Space :=
  rear true '' {u ∈ J | |u-t| ≤ d} ∪ rear false '' {u ∈ J | |u-r| ≤ d}

def vertices (b : ℝ → Space) (rear : Bool → ℝ → Space) (t r f g : ℝ) : Set Space :=
  {rear true t, rear false r, b f, b g}

def plane (τ : ℝ) (L : Plane Space) : Plane Space :=
  CurveTiltExclusion.correctedPlane (powerPlane (HelicalContact.center τ) 4) L

theorem plane_gap (τ : ℝ) (L : Plane Space) (x : Space) :
    gap height (plane τ L) x = HelicalContact.power τ x - L.eval x := by
  rw [plane, CurveTiltExclusion.corrected_gap, gap_eq_power]
  rfl

theorem front_signs {b : ℝ → Space} {J : Set ℝ} (conv : Convex ℝ J)
    (smooth : ∀ u ∈ J, ContDiffAt ℝ 2 b u) {a τ E B C w f g : ℝ} {L : Plane Space}
    (ha : 0<a) (hw : 0<w) (hC : 0≤C)
    (grad : ‖L.grad‖ ≤ C*(w^3)^2)
    (acc : ∀ u ∈ J, ‖iteratedDeriv 2 b u‖ ≤ B)
    (raw : ∀ u ∈ J, a*(u-τ)^2-E*(w^3)^2 ≤
      iteratedDeriv 2 (fun v => HelicalContact.power τ (b v)) u)
    (small : 3*(E+C*B)*w^2 < a*(1/2:ℝ)^2)
    (hf : f∈J) (hg : g∈J) (fg : f<g) (offset : (1/2:ℝ)*w^2 ≤ f-τ)
    (zf : HelicalContact.power τ (b f)-L.eval (b f)=0)
    (zg : HelicalContact.power τ (b g)-L.eval (b g)=0) :
    (∀ u∈J, u<f ∨ g<u → 0<HelicalContact.power τ (b u)-L.eval (b u)) ∧
    (∀ u∈Ioo f g, HelicalContact.power τ (b u)-L.eval (b u)<0) := by
  let P := fun v => HelicalContact.power τ (b v)
  let F := fun v => P v-L.eval (b v)
  let F' := fun v => deriv P v-⟪L.grad,deriv b v⟫_ℝ
  let F'' := fun v => deriv (deriv P) v-⟪L.grad,deriv (deriv b) v⟫_ℝ
  have ps (u) (hu : u∈J) : ContDiffAt ℝ 2 P u :=
    (((smooth u hu).sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const
  have second {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : ℝ→Y} {u : ℝ}
      (hs : ContDiffAt ℝ 2 v u) : DifferentiableAt ℝ (deriv v) u :=
    (hs.derivWithin (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiableAt (by norm_num)
  have d₁ (u) (hu : u∈J) : HasDerivAt F (F' u) u :=
    ((ps u hu).differentiableAt (by norm_num)).hasDerivAt.sub
      (((innerSL ℝ L.grad).hasFDerivAt.comp_hasDerivAt u
        ((smooth u hu).differentiableAt (by norm_num)).hasDerivAt).add_const _)
  have d₂ (u) (hu : u∈J) : HasDerivAt F' (F'' u) u :=
    (second (v:=P) (ps u hu)).hasDerivAt.sub
      ((innerSL ℝ L.grad).hasFDerivAt.comp_hasDerivAt u (second (v:=b) (smooth u hu)).hasDerivAt)
  have lower (u) (hu : u∈J) : a*(u-τ)^2-(E+C*B)*(w^3)^2 ≤ F'' u := by
    have ra : a*(u-τ)^2-E*(w^3)^2 ≤ deriv (deriv P) u := by
      simpa [P,iteratedDeriv_succ] using raw u hu
    have ac : ‖deriv (deriv b) u‖ ≤ B := by simpa [iteratedDeriv_succ] using acc u hu
    have bound := (real_inner_le_norm L.grad (deriv (deriv b) u)).trans
      (mul_le_mul grad ac (norm_nonneg _) (mul_nonneg hC (sq_nonneg _)))
    dsimp only [F'']
    linarith only [ra,bound]
  have margin (u : ℝ) (hfu : f≤u) : 0<a*(u-τ)^2/6-(E+C*B)*(w^3)^2/2 :=
    positive_root_margin ha hw (by norm_num : (0:ℝ)<1/2) (by linarith) small
  refine ⟨(front_exclusion conv ha.le d₁ d₂ lower hf hg fg zf zg
    (margin f le_rfl) (margin g fg.le)).2.2,?_⟩
  intro u hu
  have uj := conv.ordConnected.out hf hg (Ioo_subset_Icc_self hu)
  have use (v : ℝ) (hv : v∈J) := quartic_tangent_bound conv ha.le d₁ d₂ lower uj hv
  have hm := margin u hu.1.le
  by_cases hd : 0≤F' u
  · have z : F g=0 := zg
    have t := use g hg
    rw [z] at t
    exact lt_of_not_ge fun bad => by
      linarith only [t,bad,mul_nonneg hd (sub_nonneg.mpr hu.2.le),
        mul_pos (sq_pos_of_pos (sub_pos.mpr hu.2)) hm]
  · have z : F f=0 := zf
    have t := use f hf
    rw [z] at t
    exact lt_of_not_ge fun bad => by
      linarith only [t,bad,mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hd) (sub_nonpos.mpr hu.1.le),
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.1.ne)) hm]

def Localized (Γ : Set Space) (b : ℝ → Space) (rear : Bool → ℝ → Space)
    (J : Set ℝ) (t r f g d : ℝ) (o : Space) (R : ℝ) : Prop :=
  0<R ∧ vertices b rear t r f g ⊆ sphere o R ∧
    Γ ∩ closedBall o R ⊆ b '' (J ∩ Icc f g) ∪ guards rear J t r d ∧
    Γ ∩ ball o R ⊆ b '' (J ∩ Ioo f g) ∪ guards rear J t r d ∧
    b '' Ioo f g ⊆ ball o R

theorem localized {Γ : Set Space} {J : Set ℝ} {b : ℝ → Space} {rear : Bool → ℝ → Space}
    (compact : IsCompact Γ) (chart : IsCompact J) (conv : Convex ℝ J)
    (smooth : ∀ u∈J, ContDiffAt ℝ 2 b u) {a E C m : ℝ}
    (ha : 0<a) (hE : 0≤E) (hC : 0≤C) (hm : 0<m) :
    ∃ D>0, ∃ ω₀>0, ∀ w∈Ioo (0:ℝ) ω₀, ∀ (t e k f g : ℝ) (L : Plane Space),
      e∈Icc (1:ℝ) 2 → k∈Icc (0:ℝ) 4 → f∈J → g∈J → t+w^2≤f → f<g →
      let h := w^3
      let τ := t+k*h
      let r := t+e*h
      rear true t ≠ rear false r →
      ‖L.grad‖≤C*h^2 → |L.intercept|≤C*h^2 →
      (∀ x∈vertices b rear t r f g, HelicalContact.power τ x-L.eval x=0) →
      (∀ u∈J, a*(u-τ)^2-E*h^2 ≤ iteratedDeriv 2 (fun v => HelicalContact.power τ (b v)) u) →
      (∀ i u, u∈J → a*(u-τ)^2-E*h^2 ≤ HelicalContact.power τ (rear i u)) →
      (∀ x∈Γ \ marked b rear J, m≤HelicalContact.power τ x) →
      ∃ R, Localized Γ b rear J t r f g (D*h) (center (plane τ L)) R := by
  obtain ⟨X,hX⟩ := compact.exists_bound_of_continuousOn (continuousOn_id (s:=Γ))
  have ac : ContinuousOn (iteratedDeriv 2 b) J := by
    intro u hu
    have c := ((smooth u hu).derivWithin (by norm_num : (1:WithTop ℕ∞)+1≤2)).derivWithin
      (by norm_num : (0:WithTop ℕ∞)+1≤1)
    simpa [iteratedDeriv_succ] using c.continuousAt.continuousWithinAt
  obtain ⟨B₀,hB₀⟩ := chart.exists_bound_of_continuousOn ac
  let B := max 0 B₀
  let V := C*(max 0 X+1)
  let H := E+C*B
  have hB : 0≤B := le_max_left ..
  have hV : 0≤V := mul_nonneg hC (by linarith [le_max_left (0:ℝ) X])
  have hH : 0≤H := add_nonneg hE (mul_nonneg hC hB)
  let A := Real.sqrt ((E+V)/a)
  have hA : 0≤A := Real.sqrt_nonneg _
  have constA : E+V≤a*A^2 := by
    dsimp only [A]
    rw [Real.sq_sqrt (div_nonneg (add_nonneg hE hV) ha.le)]
    field_simp
    exact le_rfl
  let ω₀ := min (1/8:ℝ) (min (a/(12*H+1)) (m/(V+1)))
  have hω₀ : 0<ω₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨A+4,by linarith,ω₀,hω₀,?_⟩
  intro w hw t e k f g L he hk hf hg ofst fg
  dsimp only
  intro distinct grad intercept four rawF rawR ext
  let h := w^3
  let τ := t+k*h
  let r := t+e*h
  let P := plane τ L
  let R := dist (b f) (center P)
  have wp := hw.1
  have hh : 0<h := pow_pos wp _
  have sw := hw.2
  simp only [ω₀,lt_min_iff] at sw
  have w1 : w≤1 := by linarith [sw.1]
  have w2 : w^2≤w := by simpa using pow_le_pow_of_le_one wp.le w1 (show 1≤2 by decide)
  have w6 : h^2≤w := by
    dsimp only [h]
    rw [←pow_mul]
    simpa using pow_le_pow_of_le_one wp.le w1 (show 1≤3*2 by decide)
  have small : 3*H*w^2<a*(1/2:ℝ)^2 := by
    have v := (lt_div_iff₀ (show 0<12*H+1 by positivity)).mp sw.2.1
    nlinarith only [mul_le_mul_of_nonneg_left w2 hH,v,wp]
  have outside : V*h^2<m := by
    have v := (lt_div_iff₀ (show 0<V+1 by positivity)).mp sw.2.2
    nlinarith only [v,mul_le_mul_of_nonneg_left w6 hV,wp]
  have veval (x) (hx : x∈Γ) : L.eval x ≤ V*h^2 := by
    have xn : ‖x‖≤max 0 X := (hX x hx).trans (le_max_right ..)
    have dot := (real_inner_le_norm L.grad x).trans (mul_le_mul grad xn (norm_nonneg _)
      (mul_nonneg hC (sq_nonneg _)))
    dsimp only [V,Plane.eval]
    linarith only [dot,(le_abs_self _).trans intercept]
  have zf := four (b f) (by simp [vertices])
  have zg := four (b g) (by simp [vertices])
  have offset : (1/2:ℝ)*w^2 ≤ f-τ := by
    have kw : k*w≤1/2 := by linarith [mul_le_mul_of_nonneg_right hk.2 wp.le,sw.1]
    dsimp [τ,h]
    nlinarith only [ofst,mul_le_mul_of_nonneg_right kw (sq_nonneg w)]
  have sign := front_signs conv smooth ha wp hC grad
    (fun u hu => (hB₀ u hu).trans (le_max_right ..)) rawF small hf hg fg offset zf zg
  have zero (x) (hx : x∈vertices b rear t r f g) : gap height P x=0 :=
    (plane_gap τ L x).trans (four x hx)
  have z : gap height P (b f)=0 := zero _ (by simp [vertices])
  have touch : vertices b rear t r f g ⊆ sphere (center P) R := by
    intro x hx
    have zx := zero x hx
    rw [gap_eq_power_of_plane] at z zx
    change dist x (center P)=dist (b f) (center P)
    rw [dist_eq_norm,dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have positive : 0<R := by
    by_contra! bad
    have rz : R=0 := le_antisymm bad dist_nonneg
    have sa := touch (show rear true t∈vertices b rear t r f g by simp [vertices])
    have sb := touch (show rear false r∈vertices b rear t r f g by simp [vertices])
    rw [rz,Metric.sphere_zero] at sa sb
    exact distinct (sa.trans sb.symm)
  have shift₁ : |τ-t|≤4*h := by
    rw [show τ-t=k*h by dsimp [τ]; ring,abs_of_nonneg (mul_nonneg hk.1 hh.le)]
    exact mul_le_mul_of_nonneg_right hk.2 hh.le
  have shift₂ : |τ-r|≤4*h := by
    rw [show τ-r=(k-e)*h by dsimp [τ,r]; ring,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hk.1,he.2],by linarith [hk.2,he.1]⟩) hh.le
  have loc : Γ ∩ closedBall (center P) R ⊆ b '' (J ∩ Icc f g) ∪ guards rear J t r ((A+4)*h) := by
    rintro x ⟨hx,hxB⟩
    have nonpos := (CurveTiltExclusion.inside_iff z x).mp hxB
    rw [show P=plane τ L from rfl, plane_gap] at nonpos
    have inChart : x∈marked b rear J := by
      by_contra hn
      linarith only [ext x ⟨hx,hn⟩,veval x hx,outside,nonpos]
    have guard (i u v) (hu : u∈J) (site : rear i u=x) (shift : |τ-v|≤4*h) :
        |u-v|≤(A+4)*h := by
      have rr := rawR i u hu
      rw [site] at rr
      apply rear_guard ha hA hh constA shift (q:=HelicalContact.power τ x-L.eval x) _ nonpos
      linarith only [rr,veval x hx]
    rcases inChart with ⟨u,hu,rfl⟩ | ⟨u,hu,eu⟩ | ⟨u,hu,eu⟩
    · exact Or.inl ⟨u,⟨hu,le_of_not_gt (fun lt => (sign.1 u hu (Or.inl lt)).not_ge nonpos),
        le_of_not_gt (fun lt => (sign.1 u hu (Or.inr lt)).not_ge nonpos)⟩,rfl⟩
    · exact Or.inr (Or.inl ⟨u,⟨hu,guard _ _ _ hu eu shift₁⟩,eu⟩)
    · exact Or.inr (Or.inr ⟨u,⟨hu,guard _ _ _ hu eu shift₂⟩,eu⟩)
  refine ⟨R,positive,touch,loc,CurveQuartetSphere.open_front
    (touch (by simp [vertices])) (touch (by simp [vertices])) loc,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have neg : gap height P (b u)<0 := (plane_gap τ L (b u)).trans_lt (sign.2 u hu)
  rw [gap_eq_power_of_plane] at neg z
  change dist (b u) (center P)<dist (b f) (center P)
  rw [dist_eq_norm,dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

theorem sampled {Γ Y : Set Space} {J : Set ℝ} {b : ℝ → Space} {rear : Bool → ℝ → Space}
    {t r f g d R : ℝ} {o : Space} (loc : Localized Γ b rear J t r f g d o R)
    (sites : Y⊆Γ) (selected : vertices b rear t r f g⊆Y)
    (next : ∀ u∈Ioo f g, b u∉Y)
    (plus : ∀ u∈J, |u-t|≤d → rear true u∈Y → u=t)
    (minus : ∀ u∈J, |u-r|≤d → rear false u∈Y → u=r) :
    let S := vertices b rear t r f g
    Y ∩ closedBall o R = S ∧ Disjoint Y (ball o R) ∧
      (∀ x∈Y \ S, R<dist x o) ∧
      ∀ y, y∈convexHull ℝ S ↔ (y,(powerPlane o (R^2)).eval y)∈liftedHull Y height := by
  obtain ⟨hR,through,closed,_⟩ := loc
  have isolated : Y ∩ (b '' (J ∩ Icc f g) ∪ guards rear J t r d) ⊆
      vertices b rear t r f g := by
    rintro x ⟨hx,⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩⟩
    · rcases eq_or_lt_of_le hu.2.1 with eqn | lt
      · simp [←eqn,vertices]
      rcases eq_or_lt_of_le hu.2.2 with eqn | gt
      · simp [eqn,vertices]
      exact (next u ⟨lt,gt⟩ hx).elim
    · simp [plus u hu.1 hu.2 hx,vertices]
    · simp [minus u hu.1 hu.2 hx,vertices]
  obtain ⟨clip,empty,face⟩ := CurveQuartetSphere.isolated_quartet_cell hR.le sites selected through closed isolated
  refine ⟨clip,empty,?_,face⟩
  intro x hx
  exact lt_of_not_ge fun h => hx.2 (clip ▸ (show x∈Y ∩ closedBall o R from ⟨hx.1,mem_closedBall.mpr h⟩))

end Crossings.PerturbedEmpty
