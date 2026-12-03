-- The transverse variation of sphere power at an extra contact of a pencil.
import Crossings.ContactContinuation

noncomputable section

namespace Crossings.EndpointPower

open Set Filter Crossings.OrdinaryPower Crossings.ContactContinuation
open scoped Topology InnerProductSpace

variable {F D X : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup X] [NormedSpace ℝ X]

def power (c₀ p₁ ν : F) (a : ℝ) (p : F) : ℝ :=
  ‖p-(c₀+(a/2) • ν)‖^2 - ‖p₁-(c₀+(a/2) • ν)‖^2

theorem power_increment (c₀ p₁ ν p : F) (a t : ℝ) :
    power c₀ p₁ ν t p = power c₀ p₁ ν a p - (t-a)*⟪ν,p-p₁⟫_ℝ := by
  simp only [power,norm_sub_sq_real,inner_add_right,real_inner_smul_right,inner_sub_right,
    real_inner_comm ν p, real_inner_comm ν p₁]
  ring

theorem value_derivative (c₀ p₁ ν : F) (φ : D → F) (z : ℝ → D) (a : ℝ)
    (hφ : ContDiffAt ℝ 1 φ (z a)) (hz : DifferentiableAt ℝ z a)
    (hm : IsLocalMin (fun y => power c₀ p₁ ν a (φ y)) (z a)) :
    HasDerivAt (fun t => power c₀ p₁ ν t (φ (z t))) (-⟪ν,φ (z a)-p₁⟫_ℝ) a := by
  let g (y : D) := power c₀ p₁ ν a (φ y)
  have hg : ContDiffAt ℝ 1 g (z a) := ((hφ.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const
  have hval := (hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt a hz.hasDerivAt
  have hc : fderiv ℝ g (z a) = 0 := hm.fderiv_eq_zero
  rw [hc] at hval
  let height (t : ℝ) := ⟪ν,φ (z t)-p₁⟫_ℝ
  have hsite := (hφ.differentiableAt one_ne_zero).comp a hz
  have hh : DifferentiableAt ℝ height a := (differentiableAt_const ν).inner ℝ (hsite.sub_const p₁)
  have prod := ((hasDerivAt_id a).sub_const a).mul hh.hasDerivAt
  have hp := hval.sub prod
  change HasDerivAt (fun t => power c₀ p₁ ν t (φ (z t))) _ a
  convert hp using 1
  · funext t
    exact power_increment c₀ p₁ ν (φ (z t)) a t
  · simp [height]
def branchValue (c₀ p₁ ν : X → F) (φ : D → F) (z : X × ℝ → D) (w : X × ℝ) : ℝ :=
  power (c₀ w.1) (p₁ w.1) (ν w.1) w.2 (φ (z w))

def normalHeight (p₁ ν : X → F) (φ : D → F) (z : X × ℝ → D) (w : X × ℝ) : ℝ :=
  ⟪ν w.1,φ (z w)-p₁ w.1⟫_ℝ

private theorem scalar_endpoint [CompleteSpace X] {h : X × ℝ → ℝ} {w : X × ℝ}
    (hs : ContDiffAt ℝ 1 h w) (hz : h w = 0) {t : ℝ} (ht : t ≠ 0)
    (hd : HasDerivAt (fun a => h (w.1,a)) t w.2) :
    ∃ e : X → ℝ, e w.1 = w.2 ∧ ContDiffAt ℝ 1 e w.1 ∧
      (∀ᶠ x in 𝓝 w.1, h (x,e x) = 0) ∧ (∀ᶠ b in 𝓝 w, h b = 0 ↔ e b.1 = b.2) := by
  let L := fderiv ℝ h w ∘L ContinuousLinearMap.inr ℝ X ℝ
  have hL : HasFDerivAt (fun a => h (w.1,a)) L w.2 :=
    ((hs.differentiableAt one_ne_zero).hasFDerivAt).comp w.2 (hasFDerivAt_prodMk_right _ _)
  have h1 : L 1 = t := hL.hasDerivAt.unique hd
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro a ha
    have eqn := L.map_smul a (1:ℝ)
    simp only [smul_eq_mul,mul_one,ha,h1] at eqn
    exact (mul_eq_zero.mp eqn.symm).resolve_right ht
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mp hinj
  have hi : L.IsInvertible :=
    ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv,rfl⟩
  exact ⟨hs.implicitFunction one_ne_zero hi, hs.implicitFunction_apply_self one_ne_zero hi,
    hs.contDiffAt_implicitFunction one_ne_zero hi, hz ▸ hs.eventually_apply_implicitFunction one_ne_zero hi,
    hz ▸ hs.eventually_apply_eq_iff_implicitFunction one_ne_zero hi⟩

theorem endpoint_of_minimum_branch [CompleteSpace X] (c₀ p₁ ν : X → F) (φ : D → F)
    (z : X × ℝ → D) (w₀ : X × ℝ) (hc : ContDiffAt ℝ 1 c₀ w₀.1)
    (hp : ContDiffAt ℝ 1 p₁ w₀.1) (hn : ContDiffAt ℝ 1 ν w₀.1)
    (hs : ContDiffAt ℝ 1 φ (z w₀)) (hz : ContDiffAt ℝ 1 z w₀)
    (hm : ∀ᶠ w in 𝓝 w₀, IsLocalMin (fun u => power (c₀ w.1) (p₁ w.1) (ν w.1) w.2 (φ u)) (z w))
    (hzero : branchValue c₀ p₁ ν φ z w₀ = 0) (height : normalHeight p₁ ν φ z w₀ ≠ 0) :
    ∃ e : X → ℝ, e w₀.1 = w₀.2 ∧ ContDiffAt ℝ 1 e w₀.1 ∧
      (∀ᶠ x in 𝓝 w₀.1, branchValue c₀ p₁ ν φ z (x,e x) = 0) ∧
      (∀ᶠ b in 𝓝 w₀, branchValue c₀ p₁ ν φ z b = 0 ↔ e b.1 = b.2) ∧
      ∀ᶠ b in 𝓝 w₀, HasDerivAt (fun a => branchValue c₀ p₁ ν φ z (b.1,a))
        (-normalHeight p₁ ν φ z b) b.2 ∧
        0 < normalHeight p₁ ν φ z w₀ * normalHeight p₁ ν φ z b ∧
        |normalHeight p₁ ν φ z w₀|/2 < |normalHeight p₁ ν φ z b| := by
  let H := normalHeight p₁ ν φ z
  have Hcont : ContinuousAt H w₀ := by
    exact ((hn.comp w₀ contDiffAt_fst).inner ℝ ((hs.comp w₀ hz).sub
      (hp.comp w₀ contDiffAt_fst))).continuousAt
  have Hval : 0 < H w₀ * H w₀ := mul_self_pos.mpr height
  have Hsign : ∀ᶠ b in 𝓝 w₀, 0 < H w₀ * H b :=
    (continuousAt_const.mul Hcont).tendsto.eventually (isOpen_Ioi.mem_nhds Hval)
  have Hsize : ∀ᶠ b in 𝓝 w₀, |H w₀|/2 < |H b| :=
    Hcont.abs.tendsto.eventually (isOpen_Ioi.mem_nhds (half_lt_self (abs_pos.mpr height)))
  have valSmooth : ContDiffAt ℝ 1 (branchValue c₀ p₁ ν φ z) w₀ := by
    unfold branchValue power
    apply ContDiffAt.sub <;> apply ContDiffAt.norm_sq ℝ <;> fun_prop
  have along : ∀ᶠ b in 𝓝 w₀,
      HasDerivAt (fun a => branchValue c₀ p₁ ν φ z (b.1,a)) (-H b) b.2 := by
    filter_upwards [hz.eventually (by norm_num), hz.continuousAt.tendsto.eventually
      (hs.eventually (by norm_num)), hm] with b hb hφ hmin
    apply value_derivative _ _ _ φ (fun a => z (b.1,a)) b.2 hφ _ hmin
    exact (hb.differentiableAt one_ne_zero).comp b.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) b.1 b.2).differentiableAt
  obtain ⟨e,he,he₁,heq,hu⟩ := scalar_endpoint valSmooth hzero (neg_ne_zero.mpr height) along.self_of_nhds
  exact ⟨e,he,he₁,heq,hu,along.and (Hsign.and Hsize)⟩

def ballData (c₀ p₁ ν : X → F) (b : X × ℝ) : F × ℝ :=
  let c := c₀ b.1 + (b.2/2) • ν b.1
  (c,‖p₁ b.1-c‖)

theorem ordinary_transverse_endpoint [CompleteSpace X] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ D] (c₀ p₁ ν : X → F) (φ : D → F) (b₀ : X × ℝ) (u₀ : D)
    (hc : ContDiffAt ℝ 1 c₀ b₀.1) (hp : ContDiffAt ℝ 1 p₁ b₀.1)
    (hn : ContDiffAt ℝ 1 ν b₀.1) (hφ : ContDiffAt ℝ 2 φ u₀)
    (hzero : power (c₀ b₀.1) (p₁ b₀.1) (ν b₀.1) b₀.2 (φ u₀) = 0)
    (hmin : IsLocalMin (fun u => power (c₀ b₀.1) (p₁ b₀.1) (ν b₀.1) b₀.2 (φ u)) u₀)
    (hord : ∀ u : D, ‖u‖ = 1 →
      0 < curvature (chartPower φ) (ballData c₀ p₁ ν b₀,u₀) (0,u))
    (htrans : ⟪ν b₀.1,φ u₀-p₁ b₀.1⟫_ℝ ≠ 0) :
    ∃ (z : X × ℝ → D) (e : X → ℝ), z b₀ = u₀ ∧ ContDiffAt ℝ 1 z b₀ ∧
      e b₀.1 = b₀.2 ∧ ContDiffAt ℝ 1 e b₀.1 ∧
      (∀ᶠ x in 𝓝 b₀.1, branchValue c₀ p₁ ν φ z (x,e x) = 0) ∧
      (∀ᶠ b in 𝓝 b₀, branchValue c₀ p₁ ν φ z b = 0 ↔ e b.1 = b.2) ∧
      ∀ᶠ b in 𝓝 b₀,
        IsLocalMin (fun u => power (c₀ b.1) (p₁ b.1) (ν b.1) b.2 (φ u)) (z b) ∧
        HasDerivAt (fun t => branchValue c₀ p₁ ν φ z (b.1,t)) (-normalHeight p₁ ν φ z b) b.2 ∧
        0 < normalHeight p₁ ν φ z b₀ * normalHeight p₁ ν φ z b ∧
        |normalHeight p₁ ν φ z b₀|/2 < |normalHeight p₁ ν φ z b| := by
  let c (b : X × ℝ) := c₀ b.1 + (b.2/2) • ν b.1
  have hc' : ContDiffAt ℝ 1 c b₀ := by unfold c; fun_prop
  have haway : p₁ b₀.1 - c b₀ ≠ 0 := by
    intro he
    have hp0 := sub_eq_zero.mp he
    change ‖φ u₀-c b₀‖^2 - ‖p₁ b₀.1-c b₀‖^2 = 0 at hzero
    rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hzero
    have hpoint : φ u₀ = c b₀ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [hzero]))
    apply htrans
    rw [hpoint,hp0,sub_self,inner_zero_right]
  have hdata : ContDiffAt ℝ 1 (ballData c₀ p₁ ν) b₀ :=
    hc'.prodMk (((hp.comp b₀ contDiffAt_fst).sub hc').norm ℝ haway)
  let data := ballData c₀ p₁ ν
  obtain ⟨branch,hroot,hbranch,_,r,hr,m,hm,M,hM,hlocal⟩ := continue_ordinary_minimum
    (chartPower φ) (data b₀) u₀ (chartPower_contDiffAt _ _ hφ) hmin hord
  let z := branch ∘ data
  have hz₀ : z b₀ = u₀ := hroot
  have hz : ContDiffAt ℝ 1 z b₀ := hbranch.comp b₀ hdata
  have local' : ∀ᶠ b in 𝓝 b₀, IsLocalMin
      (fun u => power (c₀ b.1) (p₁ b.1) (ν b.1) b.2 (φ u)) (z b) :=
    hdata.continuousAt.tendsto.eventually (hlocal.mono fun _ h => h.1)
  have hs' : ContDiffAt ℝ 1 φ (z b₀) := hz₀ ▸ hφ.of_le (by norm_num)
  obtain ⟨e,he,hes,hzero',huniq,hnear⟩ := endpoint_of_minimum_branch c₀ p₁ ν φ z b₀
    hc hp hn hs' hz local' (by simpa only [branchValue,hz₀] using hzero)
    (by simpa only [normalHeight,hz₀] using htrans)
  exact ⟨z,e,hz₀,hz,he,hes,hzero',huniq,local'.and hnear⟩

end Crossings.EndpointPower
