-- Uniform exclusion for the tilted circumsphere on any compact spatial curve with a fourth-order front contact and two separated quadratic rear contacts.
import Crossings.CurveSimultaneousIncidence
import Crossings.CurveSimultaneousCorrection
import Crossings.CurveFrontInterval

noncomputable section
namespace Crossings.ExactFamilyEnclosure
open Set Filter Metric CircleGeometry CurveQuarticTaylor CurveQuartet CurveSimultaneousTilt
open CurveSimultaneousTiltScale CurveSimultaneousTiltRoot CurveSimultaneousIncidence SupportSlopes SphereSupport
open scoped Topology InnerProductSpace

def allowed (H : Family) (t D h f g : ℝ) : Set Space :=
  H.front '' Icc f g ∪ (H.plus '' Icc (t-D*h) (t+D*h) ∪ H.minus '' Icc (t-D*h) (t+D*h))

def Marked (H : Family) (J : Set ℝ) : Set Space := H.front '' J ∪ (H.plus '' J ∪ H.minus '' J)

def physical (Φ : ℝ→Plane Space) (t : ℝ) (x : Space) := gap height (Φ t) x

def frontPower (H : Family) (Φ : ℝ→Plane Space) (p : ℝ×ℝ) := physical Φ p.1 (H.front p.2)
def frontCoeff (H : Family) (p : ℝ×ℝ) := H.af p.swap

structure Data (H : Family) (Φ : ℝ→Plane Space) (Γ : Set Space) (K T J U : Set ℝ) where
  curve : IsCompact Γ
  band : IsCompact K
  nonempty : K.Nonempty
  sub : K⊆interior T
  time : IsCompact T
  time_chart : T⊆J
  chart : J⊆U
  convex : Convex ℝ J
  front_sites : MapsTo H.front J Γ
  rear_sites : MapsTo H.plus J Γ ∧ MapsTo H.minus J Γ
  power : PowerOn H (physical Φ) T
  regular : ∀ t∈K, Regular H t
  independent : ∀ t∈K, LinearIndependent ℝ ![H.plus t-H.front t,H.minus t-H.front t]
  signs : ∀ t∈K, 0<Dplus (reference H t) ∧ Dminus (reference H t)<0 ∧ 0≤H.af (t,t)
  taylor : Contact (frontPower H Φ) (frontCoeff H) T U
  factor : ∀ t∈T, ∀ u∈J, frontPower H Φ (t,u)=H.af (u,t)*(u-t)^4
  lower : ℝ
  positive : 0<lower
  front_lower : ∀ t∈T, ∀ u∈J, lower≤H.af (u,t)
  rear_lower : ∀ t∈T, ∀ u∈J, lower*(u-t)^2≤physical Φ t (H.plus u) ∧
                                      lower*(u-t)^2≤physical Φ t (H.minus u)
  acceleration : ℝ→Space
  front' : ∀ u∈J, HasDerivAt H.front (H.velocity u) u
  velocity' : ∀ u∈J, HasDerivAt H.velocity (acceleration u) u
  accBound : ℝ
  acc_nonneg : 0≤accBound
  acc : ∀ u∈J, ‖acceleration u‖≤accBound
  margin : ℝ
  margin_pos : 0<margin
  exterior : ∀ t∈T, ∀ x∈Γ \ Marked H J, margin≤physical Φ t x

private theorem offsets {ξ r w k F : ℝ} (hp : 0<ξ) (_hr : 0<r) (hw : 0<w)
    (hw1 : w≤1) (small : w < ξ/8) (close : w < r/(ξ+2))
    (hk : k∈Icc (0:ℝ) 2) (hF : F∈Icc (ξ/2) ξ) (t : ℝ) :
    dist (t+F*w^2) (t+k*w^3)<r ∧ (ξ/4)*w^2≤(t+F*w^2)-(t+k*w^3) := by
  have w2 : w^2≤w := by simpa using pow_le_pow_of_le_one hw.le hw1 (show 1≤2 by decide)
  have w3 : w^3≤w := by simpa using pow_le_pow_of_le_one hw.le hw1 (show 1≤3 by decide)
  have kw : k*w≤ξ/4 := by nlinarith [mul_le_mul_of_nonneg_right hk.2 hw.le]
  have pos : 0≤F := by linarith [hF.1]
  have low := mul_le_mul_of_nonneg_right (by linarith [hF.1] : ξ/4≤F-k*w) (sq_nonneg w)
  have sz := (lt_div_iff₀ (by linarith : 0<ξ+2)).mp close
  have fw := mul_le_mul hF.2 w2 (sq_nonneg w) hp.le
  have kww := mul_le_mul hk.2 w3 (pow_nonneg hw.le _) (by norm_num)
  rw [Real.dist_eq,abs_lt]
  exact ⟨⟨by nlinarith [mul_nonneg pos (sq_nonneg w),mul_nonneg hp.le hw.le],
    by nlinarith [mul_nonneg hk.1 (pow_nonneg hw.le 3)]⟩,by linarith only [low]⟩

def Localized (H : Family) (Φ : ℝ → Plane Space) (Γ : Set Space) (K : Set ℝ) : Prop :=
    ∃ ξ₁>0, ∃ ξ₂>ξ₁, ∃ D>0, ∃ ω₀>0,
      ∀ t∈K, ∀ e∈Icc (1:ℝ) 2, ∀ w∈Ioo (0:ℝ) ω₀, ∀ F∈Icc ξ₁ ξ₂, ∀ G∈Icc ξ₁ ξ₂, F<G →
        let f := t+F*w^2
        let g := t+G*w^2
        let a := H.plus t
        let b := H.minus (t+e*w^3)
        let c := H.front f
        let z := H.front g
        AffineIndependent ℝ (![a,b,c,z] : Fin 4 → Space) ∧
          ∃ k∈Ioo 0 e, ∃ R> (0:ℝ),
            let o := SphereSupport.center (tiltedPlane H Φ t e F w k)
            ({a,b,c,z}:Set Space)⊆sphere o R ∧ Γ ∩ closedBall o R ⊆ allowed H t D (w^3) f g

theorem localized {H Φ Γ K T J U} (d : Data H Φ Γ K T J U) : Localized H Φ Γ K := by
  let P := physical Φ
  obtain ⟨ξ,hξ,ω₁,h₁,inc⟩ := uniform_circumsphere H Φ d.band d.nonempty d.sub d.power d.regular d.independent d.signs
  obtain ⟨C,hC,ω₂,h₂,cor⟩ := CurveSimultaneousCorrection.uniform_correction H P
    d.band d.nonempty d.sub d.power d.regular d.independent d.curve hξ
  obtain ⟨r,hr,η,hη,front⟩ := CurveFrontInterval.interval d.taylor d.time Subset.rfl d.time_chart d.chart d.convex
    d.positive d.front_lower d.factor H.front H.velocity d.acceleration d.front' d.velocity'
    d.acc_nonneg hC.le (show 0<ξ/4 by positivity) d.acc
  obtain ⟨ν,hν,fit⟩ := window_inside d.band d.sub hξ
  let a := d.lower
  have ha : 0<a := d.positive
  let V := Real.sqrt (C/a)
  have hV : 0≤V := Real.sqrt_nonneg _
  have sV : C≤a*V^2 := by
    rw [show V^2=C/a from Real.sq_sqrt (div_nonneg hC.le ha.le)]
    apply le_of_eq
    field_simp
  let ε := d.margin/(C+1)
  have hε : 0<ε := div_pos d.margin_pos (by positivity)
  let W := min ω₁ (min ω₂ (min η (min ε (min 1 (min (ξ/8) (min (r/(ξ+2)) ν))))))
  have h : 0<W := by dsimp only [W]; positivity
  refine ⟨ξ/2,by positivity,ξ,by linarith,V+2,by linarith,W,h,?_⟩
  intro t ht e he w hw F hF G hG FG
  have small := hw.2
  dsimp only [W] at small
  simp only [lt_min_iff] at small
  obtain ⟨w₁,w₂,wη,wε,w1,wx,wr,wν⟩ := small
  have inside (u : ℝ) (hu : u∈Icc (ξ/2) ξ) : u∈Icc (0:ℝ) ξ := ⟨by linarith [hu.1],hu.2⟩
  obtain ⟨ind,k,hk,root,R,hR,sph⟩ := inc t ht e he w ⟨hw.1,w₁⟩ F (inside _ hF) G (inside _ hG) FG
  dsimp only
  refine ⟨ind,k,hk,R,hR,sph,?_⟩
  let τ := t+k*w^3
  let f := t+F*w^2
  let g := t+G*w^2
  let L := correction H P t e F w k
  let M := tiltedPlane H Φ t e F w k
  let o := SphereSupport.center M
  have k2 : k∈Icc (0:ℝ) 2 := ⟨hk.1.le,hk.2.le.trans he.2⟩
  have lifts := fit t ht w ⟨hw.1,wν⟩
  have hτ : τ∈T := lifts.1 k k2
  have cf : f∈J := d.time_chart (lifts.2 F (inside _ hF))
  have cg : g∈J := d.time_chart (lifts.2 G (inside _ hG))
  have foff := offsets hξ hr hw.1 w1.le wx wr k2 hF t
  have goff := offsets hξ hr hw.1 w1.le wx wr k2 hG t
  have fg : f<g := by dsimp [f,g]; linarith [mul_lt_mul_of_pos_right FG (sq_pos_of_pos hw.1)]
  have bound := cor t ht e he F (inside _ hF) k ⟨hk.1.le,hk.2.le⟩ w ⟨hw.1,w₂⟩
  have val (x : Space) (hx : x∈Γ) : L.eval x≤C*(w^3)^2 := (le_abs_self _).trans (bound.2.2 x hx)
  have zero : gap height M (H.front g)=0 := by
    rw [CurveSimultaneousIncidence.corrected_gap] at root
    exact (div_eq_zero_iff.mp root).resolve_right (pow_ne_zero _ (pow_ne_zero _ hw.1.ne'))
  have og : dist (H.front g) o=R := sph (by simp : H.front (t+G*w^2) ∈
    ({H.plus t,H.minus (t+e*w^3),H.front (t+F*w^2),H.front (t+G*w^2)}:Set Space))
  have ofront : dist (H.front f) o=R := sph (by simp : H.front (t+F*w^2) ∈
    ({H.plus t,H.minus (t+e*w^3),H.front (t+F*w^2),H.front (t+G*w^2)}:Set Space))
  have power (x : Space) : gap height M x=P τ x-L.eval x := CurveTiltExclusion.corrected_gap (Φ τ) L x
  have first : gap height M (H.front f)=0 := by
    rw [gap_eq_power_of_plane,←dist_eq_norm] at zero ⊢
    change dist (H.front g) o ^ 2 - _ = 0 at zero
    change dist (H.front f) o ^ 2 - _ = 0
    rw [ofront,←og]
    exact zero
  have heights := front τ hτ w ⟨hw.1,wη⟩ f cf g cg foff.1 goff.1 foff.2 fg L bound.1
    (fun u hu => val _ (d.front_sites hu)) (sub_eq_zero.mp ((power _).symm.trans first))
    (sub_eq_zero.mp ((power _).symm.trans zero))
  have weak : (w^3)^2≤w := by simpa only [←pow_mul] using
      (show w^(3*2)≤w from by simpa using pow_le_pow_of_le_one hw.1.le w1.le (show 1≤3*2 by decide))
  have margin : C*(w^3)^2<d.margin := by
    have ww := (lt_div_iff₀ (show 0<C+1 by positivity)).mp wε
    nlinarith [mul_le_mul_of_nonneg_left weak hC.le,hw.1]
  have shift : |τ-t|≤2*w^3 := by
    rw [show τ-t=k*w^3 by dsimp [τ]; ring,abs_of_nonneg (mul_nonneg hk.1.le (pow_nonneg hw.1.le 3))]
    exact mul_le_mul_of_nonneg_right k2.2 (pow_nonneg hw.1.le 3)
  intro x hx
  obtain ⟨hx,hb⟩ := hx
  change x∈closedBall o R at hb
  rw [←og] at hb
  have nonpos := (CurveTiltExclusion.inside_iff zero x).mp hb
  rw [power] at nonpos
  have marked : x∈Marked H J := by
    by_contra nope
    linarith [d.exterior τ hτ x ⟨hx,nope⟩,val x hx]
  have guard (u : ℝ) (lo : a*(u-τ)^2≤P τ x) : u∈Icc (t-(V+2)*w^3) (t+(V+2)*w^3) := by
    have hbnd := rear_guard ha hV (pow_pos hw.1 3) sV shift
      (q:=P τ x-L.eval x) (by linarith [val x hx]) nonpos
    exact ⟨by linarith [(abs_le.mp hbnd).1],by linarith [(abs_le.mp hbnd).2]⟩
  rcases marked with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · have good : u∈Icc f g := by
      by_contra outside
      have out : u<f ∨ g<u := by simpa only [mem_Icc,not_and_or,not_le] using outside
      exact (heights _ hu out).not_ge nonpos
    exact Or.inl ⟨u,good,rfl⟩
  · exact Or.inr (Or.inl ⟨u,guard _ (d.rear_lower τ hτ u hu).1,rfl⟩)
  · exact Or.inr (Or.inr ⟨u,guard _ (d.rear_lower τ hτ u hu).2,rfl⟩)

end Crossings.ExactFamilyEnclosure
