-- Spatial jets and parameter derivatives for the powers and plane equations of moving sites.
import Crossings.FlatContactIncidence

noncomputable section
namespace Crossings.IncidenceFamilyJets

open Function Filter
open scoped ContDiff Topology InnerProductSpace

variable {D E P B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem smooth_spatial_jet (k : ℕ) (g : P → D → B) {a : P} {x : D}
    (hg : ContDiffAt ℝ ∞ (uncurry g) (a,x)) :
    ContDiffAt ℝ ∞ (fun q : P × D => iteratedFDeriv ℝ k (g q.1) q.2) (a,x) := by
  induction k with
  | zero =>
    exact hg.continuousLinearMap_comp
      (continuousMultilinearCurryFin0 ℝ D B).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ k ih =>
    let H (q : P × D) (y : D) := iteratedFDeriv ℝ k (g q.1) y
    have hs : ContDiffAt ℝ ∞ (uncurry H) ((a,x),x) :=
      ih.comp ((a,x),x) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hd := hs.fderiv (g := fun q : P × D => q.2) contDiffAt_snd (m:=∞) (by simp)
    exact hd.continuousLinearMap_comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => D) B).symm.toContinuousLinearEquiv.toContinuousLinearMap

def power (f : D → E) (c : E) (R : ℝ) (y : D) := ‖f y-c‖^2-R^2

def powerVariation (f Y : D → E) (c : E) (y : D) := 2*⟪f y-c,Y y⟫_ℝ

def plane (f : D → E) (ν : E) (h : ℝ) (y : D) := ⟪ν,f y⟫_ℝ-h

def shift (f Y : D → E) (t : ℝ) (y : D) := f y+t • Y y

private theorem power_smooth {f : D → E} {x : D} (hf : ContDiffAt ℝ ∞ f x) (c : E) (R : ℝ) :
    ContDiffAt ℝ ∞ (power f c R) x :=
  ((hf.sub contDiffAt_const).norm_sq (𝕜:=ℝ)).sub contDiffAt_const

private theorem variation_smooth {f Y : D → E} {x : D} (hf : ContDiffAt ℝ ∞ f x)
    (hY : ContDiffAt ℝ ∞ Y x) (c : E) : ContDiffAt ℝ ∞ (powerVariation f Y c) x :=
  contDiffAt_const.mul ((hf.sub contDiffAt_const).inner ℝ hY)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem power_quadratic (f Y : D → E) (t : ℝ) (c : E) (R : ℝ) :
    power (shift f Y t) c R =
      (power f c R+t • powerVariation f Y c)+(t^2) • (fun y => ‖Y y‖^2) := by
  funext y
  change ‖(f y+t • Y y)-c‖^2-R^2 =
    (‖f y-c‖^2-R^2+t*(2*⟪f y-c,Y y⟫_ℝ))+t^2*‖Y y‖^2
  rw [show f y+t • Y y-c=(f y-c)+t • Y y by abel,
    norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs]
  nlinarith [sq_abs t, mul_pow |t| ‖Y y‖ 2, congrArg (fun q : ℝ => q*‖Y y‖^2) (sq_abs t)]

theorem power_jet_line (k : ℕ) {f Y : D → E} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (hY : ContDiffAt ℝ ∞ Y x) (c : E) (R : ℝ) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k (power (shift f Y t) c R) x)
      (iteratedFDeriv ℝ k (powerVariation f Y c) x) 0 := by
  have ha := (power_smooth hf c R).of_le (m:=k) (by exact_mod_cast le_top)
  have hb := (variation_smooth hf hY c).of_le (m:=k) (by exact_mod_cast le_top)
  have hc := (hY.norm_sq (𝕜:=ℝ)).of_le (m:=k) (by exact_mod_cast le_top)
  let J (g : D → ℝ) := iteratedFDeriv ℝ k g x
  have eq (t : ℝ) : J (power (shift f Y t) c R) =
      J (power f c R) + t • J (powerVariation f Y c) + t^2 • J (fun y => ‖Y y‖^2) := by
    rw [power_quadratic]
    unfold J
    rw [iteratedFDeriv_add_apply (f := power f c R+t • powerVariation f Y c) (g := t^2 • (fun y => ‖Y y‖^2)) (ha.add (hb.const_smul t)) (hc.const_smul (t^2)),
      iteratedFDeriv_add_apply (g := t • powerVariation f Y c) ha (hb.const_smul t),
      iteratedFDeriv_const_smul_apply hb, iteratedFDeriv_const_smul_apply hc]
  change HasDerivAt (fun t : ℝ => J (power (shift f Y t) c R)) _ 0
  simp_rw [eq]
  simpa [Pi.add_def,J] using ((((hasDerivAt_id (0:ℝ)).smul_const (J (powerVariation f Y c))).const_add
    (J (power f c R))).add (((hasDerivAt_id (0:ℝ)).pow 2).smul_const (J (fun y => ‖Y y‖^2))))

theorem plane_jet_line (k : ℕ) {f Y : D → E} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (hY : ContDiffAt ℝ ∞ Y x) (ν : E) (h : ℝ) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k (plane (shift f Y t) ν h) x)
      (iteratedFDeriv ℝ k (fun y => ⟪ν,Y y⟫_ℝ) x) 0 := by
  let L (y : D) := ⟪ν,Y y⟫_ℝ
  have hf' : ContDiffAt ℝ k (plane f ν h) x :=
    ((contDiffAt_const.inner ℝ hf).sub contDiffAt_const).of_le (by exact_mod_cast le_top)
  have hL : ContDiffAt ℝ k L x :=
    (contDiffAt_const.inner ℝ hY).of_le (by exact_mod_cast le_top)
  have eq (t : ℝ) : plane (shift f Y t) ν h = plane f ν h + t • L := by
    funext y
    change ⟪ν,f y+t • Y y⟫_ℝ-h=(⟪ν,f y⟫_ℝ-h)+t*⟪ν,Y y⟫_ℝ
    rw [inner_add_right,real_inner_smul_right]
    ring
  have eqJ (t : ℝ) : iteratedFDeriv ℝ k (plane (shift f Y t) ν h) x =
      iteratedFDeriv ℝ k (plane f ν h) x + t • iteratedFDeriv ℝ k L x := by
    rw [eq t,iteratedFDeriv_add_apply (g := t • L) hf' (hL.const_smul t),iteratedFDeriv_const_smul_apply hL]
  simp_rw [eqJ]
  simpa [L] using (((hasDerivAt_id (0:ℝ)).smul_const (iteratedFDeriv ℝ k L x)).const_add
    (iteratedFDeriv ℝ k (plane f ν h) x))

open Secant ExtraContacts

def firstJet {δ : ℕ} (g : Site δ → ℝ) (x : Site δ) : Jet δ :=
  (g x, fun i => fderiv ℝ g x (EuclideanSpace.single i 1))

theorem sphere_firstJet {δ d : ℕ} {f : Site δ → Site d} {x : Site δ}
    (hf : DifferentiableAt ℝ f x) (c : Site d) (R : ℝ) :
    sphereJet f x c R = firstJet (power f c R) x := by
  refine Prod.ext (by rfl) ?_
  funext i
  have h := (((hf.hasFDerivAt.sub_const c).norm_sq).sub_const (R^2)).fderiv
  change _ = fderiv ℝ (fun y => ‖f y-c‖^2-R^2) x (EuclideanSpace.single i 1)
  rw [h]
  simp [two_mul, sphereJet, inner_sub_left]

theorem power_jet_line_apply (k : ℕ) {f Y : D → E} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (hY : ContDiffAt ℝ ∞ Y x) (c : E) (R : ℝ) (v : Fin k → D) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k (power (shift f Y t) c R) x v)
      (iteratedFDeriv ℝ k (powerVariation f Y c) x v) 0 :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => D) ℝ v).hasFDerivAt.comp_hasDerivAt
    0 (power_jet_line k hf hY c R)

theorem sphereJet_line {δ d : ℕ} {f Y : Site δ → Site d} {x : Site δ}
    (hf : ContDiffAt ℝ ∞ f x) (hY : ContDiffAt ℝ ∞ Y x) (c : Site d) (R : ℝ) :
    HasDerivAt (fun t : ℝ => sphereJet (shift f Y t) x c R)
      (firstJet (powerVariation f Y c) x) 0 := by
  have sm (t : ℝ) : DifferentiableAt ℝ (shift f Y t) x :=
    (hf.add (hY.const_smul t)).differentiableAt (by simp)
  simp_rw [sphere_firstJet (sm _) c R]
  apply HasDerivAt.prodMk
  · simpa [firstJet] using (power_jet_line_apply 0 hf hY c R (fun _ => 0))
  · apply hasDerivAt_pi.mpr
    intro i
    simpa [firstJet] using (power_jet_line_apply 1 hf hY c R (fun _ => EuclideanSpace.single i 1))

theorem parameter_component {n : ℕ} {G : (Fin n → ℝ) × P → B} {a : Fin n → ℝ} {z : P} {v : Fin n → B}
    (diff : DifferentiableAt ℝ G (a,z))
    (h : ∀ i, HasDerivAt (fun t : ℝ => G (a + t • Pi.single i 1,z)) (v i) 0) (c : Fin n → ℝ) :
    fderiv ℝ G (a,z) (c,0) = ∑ i, c i • v i := by
  classical
  let e (i : Fin n) : (Fin n → ℝ) × P := (Pi.single i 1,0)
  have basis (i : Fin n) : fderiv ℝ G (a,z) (e i)=v i := by
    let l (t : ℝ) : (Fin n → ℝ) × P := (a+t • Pi.single i 1,z)
    have line : HasDerivAt l (e i) 0 := by
      simpa [l,e] using ((((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add a).prodMk
        (hasDerivAt_const (0:ℝ) z))
    have g : HasFDerivAt G (fderiv ℝ G (a,z)) (l 0) := by simpa [l] using diff.hasFDerivAt
    exact (g.comp_hasDerivAt 0 line).unique (h i)
  have decomp : (c,(0:P)) = ∑ i, c i • e i := by
    have dc : c = ∑ i, c i • Pi.single i (1:ℝ) := by
      simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
    have ins := congrArg (ContinuousLinearMap.inl ℝ (Fin n → ℝ) P) dc
    simpa only [map_sum,map_smul,ContinuousLinearMap.inl_apply] using ins
  rw [decomp,map_sum]
  simp only [map_smul,basis]

theorem smooth_sphereJet {δ d : ℕ} (f : P → Site δ → Site d) (ξ : P → Site δ)
    (c : P → Site d) (R : P → ℝ) {z : P} (hf : ContDiffAt ℝ ∞ (uncurry f) (z,ξ z))
    (hx : ContDiffAt ℝ ∞ ξ z) (hc : ContDiffAt ℝ ∞ c z) (hR : ContDiffAt ℝ ∞ R z) :
    ContDiffAt ℝ ∞ (fun q => sphereJet (f q) (ξ q) (c q) (R q)) z := by
  have eval : ContDiffAt ℝ ∞ (fun q => f q (ξ q)) z := by
    convert hf.comp z (contDiffAt_id.prodMk hx) using 1
    rfl
  have df := hf.fderiv hx (m:=∞) (by simp)
  apply ContDiffAt.prodMk
  · exact ((eval.sub hc).norm_sq (𝕜:=ℝ)).sub (hR.pow 2)
  · apply contDiffAt_pi.mpr
    intro i
    exact contDiffAt_const.mul ((eval.sub hc).inner ℝ (df.clm_apply (g:=fun _ => EuclideanSpace.single i 1) contDiffAt_const))

end Crossings.IncidenceFamilyJets
