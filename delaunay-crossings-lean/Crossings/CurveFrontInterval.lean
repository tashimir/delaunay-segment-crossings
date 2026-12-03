-- Localization of the front intersection on the full marked phase interval.
import Crossings.CurveFrontLocalization
import Crossings.CurveTiltExclusion

noncomputable section
namespace Crossings.CurveFrontInterval
open Set Metric CircleGeometry CurveQuarticTaylor SupportSlopes
open scoped ContDiff

theorem interval {F a : ℝ×ℝ → ℝ} {T U K J : Set ℝ} (h : Contact F a T U)
    (compact : IsCompact K) (sub : K⊆T) (kj : K⊆J) (js : J⊆U) (jc : Convex ℝ J)
    {m : ℝ} (hm : 0<m) (pos : ∀ t∈K, ∀ u∈J, m≤a (t,u))
    (factor : ∀ t∈K, ∀ u∈J, F (t,u)=a (t,u)*(u-t)^4)
    (b v acc : ℝ → Space) (b' : ∀ u∈J, HasDerivAt b (v u) u)
    (v' : ∀ u∈J, HasDerivAt v (acc u) u) {B C ξ : ℝ} (bp : 0≤B) (cp : 0≤C)
    (xp : 0<ξ) (bdd : ∀ u∈J, ‖acc u‖≤B) :
    ∃ r>0, ∃ scale>0, ∀ t∈K, ∀ w∈Ioo (0:ℝ) scale,
      ∀ f∈J, ∀ g∈J, dist f t<r → dist g t<r → ξ*w^2≤f-t → f<g →
      ∀ A : Plane Space, ‖A.grad‖≤C*(w^3)^2 → (∀ u∈J, A.eval (b u)≤C*(w^3)^2) →
      F (t,f)=A.eval (b f) → F (t,g)=A.eval (b g) →
      ∀ u∈J, u<f ∨ g<u → 0<F (t,u)-A.eval (b u) := by
  obtain ⟨r,hr,near⟩ := CurveFrontLocalization.front h compact sub hm fun t ht => pos t ht t (kj ht)
  let scale := min 1 (min (m*r^4/(C+1)) (6*m*ξ^2/(3*C*B+1)))
  have op : 0<scale := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨r,hr,scale,op,?_⟩
  intro t ht w hw f hf g hg nf ng xf fg A grad height zf zg u hu outside
  have w1 : w≤1 := (hw.2.trans_le (min_le_left ..)).le
  have ws : w^2≤w := by simpa using pow_le_pow_of_le_one hw.1.le w1 (show 1≤2 by decide)
  have w6 : (w^3)^2≤w := by
    rw [←pow_mul]
    simpa using pow_le_pow_of_le_one hw.1.le w1 (show 1≤3*2 by decide)
  have lim₁ := (lt_div_iff₀ (show 0<C+1 by positivity)).mp
      (hw.2.trans_le ((min_le_right ..).trans (min_le_left ..)) : w < m*r^4/(C+1))
  have lim₂ := (lt_div_iff₀ (show 0<3*C*B+1 by positivity)).mp
      (hw.2.trans_le ((min_le_right ..).trans (min_le_right ..)) : w < 6*m*ξ^2/(3*C*B+1))
  have small : 3*(C*B)*w^2<6*m*ξ^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ws (show 0≤3*(C*B) by positivity),hw.1,lim₂]
  by_cases inside : dist u t<r
  · let S := J ∩ ball t r
    exact near t ht S (jc.inter (convex_ball ..)) (fun _ hx => js hx.1) (fun _ hx => hx.2)
      b v acc (fun _ hx => b' _ hx.1) (fun _ hx => v' _ hx.1) A B C w ξ f g
      (fun _ hx => bdd _ hx.1) bp grad hw.1 xp xf fg small ⟨hf,nf⟩ ⟨hg,ng⟩ zf zg u ⟨hu,inside⟩ outside
  · have dist₀ : r≤|u-t| := by simpa [Real.dist_eq] using le_of_not_gt inside
    have pow₀ : r^4 ≤ (u-t)^4 := by
      calc
        _ ≤ |u-t|^4 := pow_le_pow_left₀ hr.le dist₀ 4
        _ = (u-t)^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
    have lo := (mul_le_mul_of_nonneg_left pow₀ hm.le).trans (mul_le_mul_of_nonneg_right (pos t ht u hu) (by positivity))
    rw [factor t ht u hu]
    nlinarith only [lo,height u hu,mul_le_mul_of_nonneg_left w6 cp,lim₁,hw.1]

end Crossings.CurveFrontInterval
