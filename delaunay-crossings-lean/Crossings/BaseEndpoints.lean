-- Physical endpoint spheres of the moving ordinary secant pencil.
import Crossings.BasePencil
import Crossings.EndpointEmptiness
import Crossings.PencilInterval

noncomputable section

namespace Crossings.BaseEndpoints

open Set Filter Metric Crossings.Secant Crossings.BasePencil Crossings.EndpointEmptiness
open Crossings.OrdinaryPower Crossings.EndpointPower Crossings.FiniteContacts
open Crossings.SupportSlopes Crossings.SphereSupport Crossings.PencilInterval
open scoped Topology InnerProductSpace

variable {δ r d : ℕ} {V : Set (Site d)}

abbrev Charts (δ r : ℕ) (V : Set (Site d)) := Fin (r+1) → OpenPartialHomeomorph (Site δ) V

def sites (e : Charts δ r V) (x : Tuple δ r) (i : Fin (r+1)) : Site d := e i (x i)
def anchor (e : Charts δ r V) (x : Tuple δ r) := sites e x (Fin.last r)
def sphere (C P N : Site d) (a : ℝ) : Site d × ℝ :=
  (C+(a/2) • N,‖P-(C+(a/2) • N)‖)

structure Endpoint (e : Charts δ r V) (x : Tuple δ r) (B : Site d × ℝ) where
  extra : OpenPartialHomeomorph (Site δ) V
  u : Site δ
  mem_source : u ∈ extra.source
  smooth : ContDiffAt ℝ 2 (fun y => (extra y : Site d)) u
  support : IsSupport V height (powerPlane B.1 (B.2^2))
  base_zero : ∀ i, chartPower id (B,sites e x i) = 0
  power_zero : chartPower id (B,(extra u : Site d)) = 0
  ordinary : ∀ v : Site δ, ‖v‖ = 1 →
    0 < curvature (chartPower (fun y => (extra y : Site d))) (B,u) (0,v)
  ordinary_base : ∀ i (v : Site δ), ‖v‖ = 1 →
    0 < curvature (chartPower (fun y => (e i y : Site d))) (B,x i) (0,v)
  cover : ∀ y : V, chartPower id (B,(y:Site d)) = 0 → y = extra u ∨ ∃ i, e i (x i) = y

structure Continued (e : Charts δ r V) (x₀ : Tuple δ r) (c ν : Tuple δ r → Site d)
    (a₀ : ℝ) (p : Site d) where
  param : Tuple δ r → ℝ
  site : Tuple δ r → Site d
  param_at : param x₀ = a₀
  site_at : site x₀ = p
  param_smooth : ContDiffAt ℝ 1 param x₀
  site_smooth : ContDiffAt ℝ 1 site x₀
  site_in : ∀ x, site x ∈ V
  valid : ∀ᶠ x in 𝓝 x₀, let B := sphere (c x) (anchor e x) (ν x) (param x)
    Disjoint V (ball B.1 B.2) ∧ ballContacts V B = insert (site x) (range (sites e x))

private theorem continue_one (e : Charts δ r V) (x₀ : Tuple δ r) (c ν : Tuple δ r → Site d)
    (a : ℝ) (E : Endpoint e x₀ (sphere (c x₀) (anchor e x₀) (ν x₀) a))
    (hV : IsCompact V) (hc : ContDiffAt ℝ 1 c x₀) (hn : ContDiffAt ℝ 1 ν x₀)
    (hφ : ∀ i, ContDiffAt ℝ 2 (fun y => (e i y : Site d)) (x₀ i))
    (hsrc : ∀ i, x₀ i ∈ (e i).source)
    (hb : ∀ᶠ x in 𝓝 x₀, ∀ a i,
      power (c x) (anchor e x) (ν x) a (sites e x i) = 0 ∧
      fderiv ℝ (fun y => power (c x) (anchor e x) (ν x) a (e i y)) (x i) = 0)
    (ht : ⟪ν x₀,(E.extra E.u : Site d)-anchor e x₀⟫_ℝ ≠ 0) :
    Nonempty (Continued e x₀ c ν a (E.extra E.u)) := by
  let B := ballData c (anchor e) ν
  let w₀ := (x₀,a)
  have hw : ∀ᶠ w in 𝓝 w₀, ∀ i,
      chartPower id (B w,sites e w.1 i) = 0 ∧
      fderiv ℝ (fun y => chartPower id (B w,(e i y : Site d))) (w.1 i) = 0 :=
    continuous_fst.continuousAt.tendsto.eventually (hb.mono fun x hx => hx) |>.mono
      fun w h => h w.2
  let base (i : Fin (r+1)) : OrdinaryBranch (Site δ) V B w₀ := {
    chart := e i, coord := fun w => w.1 i, source_mem := hsrc i
    coord_cont := ((continuous_apply i).comp continuous_fst).continuousAt
    smooth := hφ i, initial_zero := (hw.self_of_nhds i).1, hessian := E.ordinary_base i
    critical := hw.mono fun w h => (h i).2 }
  have hz : ∀ᶠ w in 𝓝 w₀, ∀ i, chartPower id (B w,((base i).site w : Site d)) = 0 :=
    hw.mono fun w h i => (h i).1
  have hp : ContDiffAt ℝ 1 (anchor e) x₀ :=
    ((hφ (Fin.last r)).of_le (show 1 ≤ (2 : WithTop ℕ∞) by norm_num)).comp (f := fun x : Tuple δ r => x (Fin.last r)) x₀
      (show ContDiffAt ℝ 1 (fun x : Tuple δ r => x (Fin.last r)) x₀ by fun_prop)
  obtain ⟨z,t,hz₀,hzs,ht₀,hts,_,hcontact⟩ :=
    ordinary_endpoint_spheres hV c (anchor e) ν w₀ hc hp hn base hz E.extra E.u E.mem_source
      E.support E.smooth E.power_zero E.ordinary ht E.cover
  let p (x : Tuple δ r) : Site d := E.extra (z (x,t x))
  have heq : (x₀,t x₀) = w₀ := Prod.ext rfl ht₀
  have zgraph : ContDiffAt ℝ 1 (fun x => z (x,t x)) x₀ :=
    (heq.symm ▸ hzs).comp (f := fun x => (x,t x)) x₀ (contDiffAt_id.prodMk hts)
  have extraS := E.smooth.of_le (show 1 ≤ (2 : WithTop ℕ∞) by norm_num)
  have hze : z (x₀,t x₀) = E.u := heq ▸ hz₀
  have hps : ContDiffAt ℝ 1 p x₀ :=
    (hze.symm ▸ extraS).comp (f := fun x => z (x,t x)) x₀ zgraph
  refine ⟨⟨t,p,ht₀,?_,hts,hps,fun x => (E.extra _).property,?_⟩⟩
  · simp only [p,heq,hz₀]
  · exact hcontact.mono fun x h => ⟨h.2.1,h.2.2⟩

theorem continued_exact_interval (e : Charts δ r V) (x₀ : Tuple δ r) (c ν : Tuple δ r → Site d)
    (hn : ContinuousAt ν x₀) (hp : ContinuousAt (anchor e) x₀)
    {l h : ℝ} {pL pR : Site d} (hlh : l < h)
    (L : Continued e x₀ c ν l pL) (R : Continued e x₀ c ν h pR)
    (hL : ⟪ν x₀,pL-anchor e x₀⟫_ℝ < 0) (hR : 0 < ⟪ν x₀,pR-anchor e x₀⟫_ℝ) :
    ∀ᶠ x in 𝓝 x₀, L.param x < R.param x ∧
      {a | let B := sphere (c x) (anchor e x) (ν x) a; Disjoint V (ball B.1 B.2)} =
        Icc (L.param x) (R.param x) := by
  have hle := L.param_smooth.continuousAt.eventually_lt R.param_smooth.continuousAt
    (by simpa [L.param_at,R.param_at] using hlh)
  have hneg := (hn.inner (L.site_smooth.continuousAt.sub hp)).eventually_lt
    (g := fun _ => (0:ℝ)) continuousAt_const (by simpa [L.site_at] using hL)
  have hpos := (continuousAt_const (y := (0:ℝ))).eventually_lt
    (hn.inner (R.site_smooth.continuousAt.sub hp)) (by simpa [R.site_at] using hR)
  filter_upwards [L.valid,R.valid,hle,hneg,hpos] with x hl hr hi hnL hnR
  refine ⟨hi,?_⟩
  have hpow {a : ℝ} {p : Site d} (H : p ∈ ballContacts V (sphere (c x) (anchor e x) (ν x) a)) :
      power (c x) (anchor e x) (ν x) a p = 0 := (mem_ballContacts.mp H).2
  have hlz := hpow (hl.2 ▸ mem_insert (L.site x) _)
  have hrz := hpow (hr.2 ▸ mem_insert (R.site x) _)
  simpa only [sphere,dist_eq_norm] using exact_interval
    ((empty_iff_power (c x) (anchor e x) (ν x) _).mp (by simpa [sphere,dist_eq_norm] using hl.1))
    ((empty_iff_power (c x) (anchor e x) (ν x) _).mp (by simpa [sphere,dist_eq_norm] using hr.1))
    (L.site_in x) (R.site_in x) hlz hrz hnL hnR

private theorem initial_equations (e : Charts δ r V) (z : Parameters δ r) (C N : Site d)
    (hn : N ∈ (chordTangents (fun i y => (e i y : Site d)) z)ᗮ)
    (hφ : ∀ i, ContDiffAt ℝ 2 (fun y => (e i y : Site d)) (z.1 i))
    (a : ℝ) (L : Endpoint e z.1 (sphere C (anchor e z.1) N a)) :
    (∀ i, ‖sites e z.1 i-C‖^2 = ‖anchor e z.1-C‖^2) ∧
    (∀ i v, ⟪fderiv ℝ (fun y => (e i y : Site d)) (z.1 i) v,C-sites e z.1 i⟫_ℝ = 0) := by
  let φ (i : Fin (r+1)) (y : Site δ) : Site d := e i y
  let P := anchor e z.1
  let c := C+(a/2) • N
  have horth := (Submodule.mem_orthogonal _ _).mp hn
  constructor
  · intro i
    have hch : sites e z.1 i - P ∈ chordTangents φ z := by
      rw [chordTangents_eq_at_base φ z (Fin.last r)]
      exact Submodule.subset_span (Or.inl ⟨i,rfl⟩)
    have hn' : ⟪N,sites e z.1 i - P⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth _ hch
    have hz := L.base_zero i
    change power C P N a (sites e z.1 i) = 0 at hz
    rw [power_increment C P N _ 0 a,hn'] at hz
    simpa [power,P,sub_eq_zero] using hz
  · intro i v
    have hn' : ⟪fderiv ℝ (φ i) (z.1 i) v,N⟫_ℝ = 0 :=
      horth _ (Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨i,v,rfl⟩)))
    have hm : IsLocalMin (fun y => ‖φ i y-c‖^2) (z.1 i) := by
      apply Filter.Eventually.of_forall
      intro y
      have he := L.base_zero i
      change ‖φ i (z.1 i)-c‖^2-‖P-c‖^2 = 0 at he
      have hh := sub_nonneg.mpr (L.support (φ i y) (e i y).property)
      change 0 ≤ gap height (powerPlane c (‖P-c‖^2)) (φ i y) at hh
      rw [gap_eq_power] at hh
      linarith
    have hd := (((hφ i).differentiableAt (by norm_num)).hasFDerivAt.sub_const c).norm_sq.fderiv
    have h0 := hm.fderiv_eq_zero
    rw [hd] at h0
    have hval := DFunLike.congr_fun h0 v
    change (2:ℕ) • ⟪φ i (z.1 i)-c,fderiv ℝ (φ i) (z.1 i) v⟫_ℝ = 0 at hval
    rw [real_inner_comm,inner_sub_right] at hval
    dsimp only [c] at hval
    rw [inner_add_right,real_inner_smul_right,hn'] at hval
    change ⟪fderiv ℝ (φ i) (z.1 i) v, C-φ i (z.1 i)⟫_ℝ = 0
    rw [inner_sub_right]
    simp only [two_nsmul] at hval
    linarith

theorem secant_endpoint_interval (e : Charts δ r V) (z : Parameters δ r) (C N : Site d)
    (hV : IsCompact V) (hd : d = (r+1)*(δ+1))
    (hrank : Module.finrank ℝ (chordTangents (fun i y => (e i y : Site d)) z) = d-1)
    (hn : N ∈ (chordTangents (fun i y => (e i y : Site d)) z)ᗮ)
    (hφ : ∀ i, ContDiffAt ℝ 2 (fun y => (e i y : Site d)) (z.1 i))
    (hsrc : ∀ i, z.1 i ∈ (e i).source) (l h : ℝ) (hlh : l < h)
    (L : Endpoint e z.1 (sphere C (anchor e z.1) N l))
    (R : Endpoint e z.1 (sphere C (anchor e z.1) N h))
    (hneg : ⟪N,(L.extra L.u : Site d)-anchor e z.1⟫_ℝ < 0)
    (hpos : 0 < ⟪N,(R.extra R.u : Site d)-anchor e z.1⟫_ℝ) :
    ∃ c ν : Tuple δ r → Site d, c z.1 = C ∧ ν z.1 = N ∧
      ContDiffAt ℝ 1 c z.1 ∧ ContDiffAt ℝ 1 ν z.1 ∧
      ∃ (left : Continued e z.1 c ν l (L.extra L.u))
        (right : Continued e z.1 c ν h (R.extra R.u)),
      ∀ᶠ x in 𝓝 z.1, left.param x < right.param x ∧
        {a | let B := sphere (c x) (anchor e x) (ν x) a; Disjoint V (ball B.1 B.2)} =
          Icc (left.param x) (right.param x) := by
  let φ (i : Fin (r+1)) (y : Site δ) : Site d := e i y
  have hN : N ≠ 0 := by rintro rfl; simp at hpos
  obtain ⟨hq,ht⟩ := initial_equations e z C N hn hφ l L
  obtain ⟨c,ν,hc₀,hn₀,hcs,hns,hb⟩ := base_contact_pencil φ z C N hN hd hrank hn hφ hq ht
  subst C N
  obtain ⟨lc⟩ := continue_one e z.1 c ν l L hV hcs hns hφ hsrc
    (hb.mono fun x h => h.2) hneg.ne
  obtain ⟨rc⟩ := continue_one e z.1 c ν h R hV hcs hns hφ hsrc
    (hb.mono fun x h => h.2) hpos.ne'
  have hp := ((hφ (Fin.last r)).continuousAt).comp (f := fun x : Tuple δ r => x (Fin.last r))
    ((continuous_apply (Fin.last r)).continuousAt (x := z.1))
  refine ⟨c,ν,rfl,rfl,hcs,hns,lc,rc,?_⟩
  exact continued_exact_interval e z.1 c ν hns.continuousAt hp hlh lc rc
    hneg hpos

end Crossings.BaseEndpoints
