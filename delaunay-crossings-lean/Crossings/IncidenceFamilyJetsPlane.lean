-- Parameter derivatives of the normalized sphere-plane and coplanar extra-contact systems.
import Crossings.IncidenceFamilyJetsTwo
import Crossings.CoplanarContactPhysical

noncomputable section
namespace Crossings.IncidenceFamilyJetsPlane

open Set Function Secant ExtraContacts SmoothEmbeddingSpace IncidenceFamilyJets IncidenceFamilyJetsTwo
open scoped ContDiff Topology InnerProductSpace

variable {δ d k r N : ℕ} {X ι : Type*} [TopologicalSpace X]
  {C : ι → OpenPartialHomeomorph (Site δ) X}

def planeVariation (Y : Site δ → Site d) (ν : Site d) (x : Site δ) := ⟪ν,Y x⟫_ℝ

theorem plane_firstJet {f : Site δ → Site d} {x : Site δ}
    (hf : DifferentiableAt ℝ f x) (ν : Site d) (h : ℝ) :
    planeJet f x ν h = firstJet (plane f ν h) x := by
  refine Prod.ext (by rfl) ?_
  funext i
  have hr := (((innerSL ℝ ν).hasFDerivAt.comp x hf.hasFDerivAt).sub_const h).fderiv
  change _ = fderiv ℝ (fun w => ⟪ν,f w⟫_ℝ-h) x (EuclideanSpace.single i 1)
  change fderiv ℝ (fun w => ⟪ν,f w⟫_ℝ-h) x = _ at hr
  rw [hr]
  rfl

theorem planeJet_line {f Y : Site δ → Site d} {x : Site δ}
    (hf : ContDiffAt ℝ ∞ f x) (hY : ContDiffAt ℝ ∞ Y x) (ν : Site d) (h : ℝ) :
    HasDerivAt (fun t : ℝ => planeJet (shift f Y t) x ν h)
      (firstJet (planeVariation Y ν) x) 0 := by
  have sm (t : ℝ) : DifferentiableAt ℝ (shift f Y t) x :=
    (hf.add (hY.const_smul t)).differentiableAt (by simp)
  simp_rw [plane_firstJet (sm _) ν h]
  have comp (l : ℕ) (v : Fin l → Site δ) :
      HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ l (plane (shift f Y t) ν h) x v)
        (iteratedFDeriv ℝ l (planeVariation Y ν) x v) 0 :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => Site δ) ℝ v).hasFDerivAt.comp_hasDerivAt
      0 (plane_jet_line l hf hY ν h)
  apply HasDerivAt.prodMk
  · simpa [firstJet] using comp 0 (fun _ => 0)
  · apply hasDerivAt_pi.mpr
    intro i
    simpa [firstJet] using comp 1 (fun _ => EuclideanSpace.single i 1)

private theorem smooth_planeJet {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → Site δ → Site d) (ξ : P → Site δ) (ν : P → Site d) (h : P → ℝ)
    {z : P} (hf : ContDiffAt ℝ ∞ (uncurry f) (z,ξ z)) (hx : ContDiffAt ℝ ∞ ξ z)
    (hn : ContDiffAt ℝ ∞ ν z) (hh : ContDiffAt ℝ ∞ h z) :
    ContDiffAt ℝ ∞ (fun q => planeJet (f q) (ξ q) (ν q) (h q)) z := by
  have ev : ContDiffAt ℝ ∞ (fun q => f q (ξ q)) z := by
    convert hf.comp z (contDiffAt_id.prodMk hx) using 1
    rfl
  have df := hf.fderiv hx (m:=∞) (by simp)
  exact ((hn.inner ℝ ev).sub hh).prodMk (contDiffAt_pi.mpr fun i =>
    hn.inner ℝ (df.clm_apply (g:=fun _ => EuclideanSpace.single i 1) contDiffAt_const))

section Rows

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem rows_smooth (f : Map C (Site d)) (Y : Fin N → Map C (Site d)) (i : ι)
    (coeff : P → Fin N → ℝ) (ξ : P → Site δ) (c ν : P → Site d) (R h : P → ℝ) {u : P}
    (hs : ξ u∈(C i).source) (ha : ContDiffAt ℝ ∞ coeff u) (hx : ContDiffAt ℝ ∞ ξ u)
    (hc : ContDiffAt ℝ ∞ c u) (hn : ContDiffAt ℝ ∞ ν u) (hR : ContDiffAt ℝ ∞ R u)
    (hh : ContDiffAt ℝ ∞ h u) :
    ContDiffAt ℝ ∞ (fun p => (sphereJet (chartMap (perturb f Y (coeff p)) i) (ξ p) (c p) (R p),
      planeJet (chartMap (perturb f Y (coeff p)) i) (ξ p) (ν p) (h p))) u :=
  (smooth_sphereJet _ _ _ _ (chart_family_smooth f Y i coeff ha hs) hx hc hR).prodMk
    (smooth_planeJet _ _ _ _ (chart_family_smooth f Y i coeff ha hs) hx hn hh)

private theorem rows_line (f : Map C (Site d)) (Y : Fin N → Map C (Site d)) (t : Fin N → ℝ) (i : ι)
    (j : Fin N) {x : Site δ} (hx : x∈(C i).source) (c ν : Site d) (R h : ℝ) :
    HasDerivAt (fun s : ℝ =>
      let φ := chartMap (perturb f Y (t+s • Pi.single j 1)) i
      (sphereJet φ x c R, planeJet φ x ν h))
      (firstJet (powerVariation (chartMap (perturb f Y t) i) (chartMap (Y j) i) c) x,
        firstJet (planeVariation (chartMap (Y j) i) ν) x) 0 := by
  simp_rw [chart_line]
  exact (sphereJet_line (chart_smooth _ i hx) (chart_smooth _ i hx) c R).prodMk
    (planeJet_line (chart_smooth _ i hx) (chart_smooth _ i hx) ν h)

end Rows

open SubcriticalSecantsConstraints in
def supercriticalEval (a : Fin (r+1) → ι) (b : Fin d) (f : Map C (Site d)) :=
  equations (fun i => chartMap f (a i)) (SubcriticalSecantsCharts.chart b)

open SubcriticalSecantsConstraints in
def supercriticalVariation (a : Fin (r+1) → ι) (b : Fin d) (f : Map C (Site d))
    (z : Config δ r d) (Y : Map C (Site d)) : Constraints δ r := fun i =>
  let g := SubcriticalSecantsCharts.chart b
  (firstJet (powerVariation (chartMap f (a i)) (chartMap Y (a i)) (g.center z.2)) (z.1.1 i),
   firstJet (planeVariation (chartMap Y (a i)) (g.normal z.2)) (z.1.1 i))

private def components (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2*d) := finSumFinEquiv.trans (finCongr (by omega))

theorem chart_parameters_smooth (b : Fin d) :
    let T := SubcriticalSecantsCharts.chart b
    ContDiff ℝ ∞ T.center ∧ ContDiff ℝ ∞ T.normal ∧ ContDiff ℝ ∞ T.radius ∧ ContDiff ℝ ∞ T.offset := by
  let T := SubcriticalSecantsCharts.chart b
  have n : ContDiff ℝ ∞ T.normal := by
    apply (contDiff_piLp 2).mpr
    intro i
    change ContDiff ℝ ∞ (fun x : Site (2*d) => if i=b then 1 else x (components d (.inl i)))
    split_ifs <;> fun_prop
  refine ⟨?_,n,?_,?_⟩
  · apply (contDiff_piLp 2).mpr
    intro i
    change ContDiff ℝ ∞ (fun x : Site (2*d) => if i=b then
      -(∑ j∈Finset.univ.erase b, T.normal x j*x (components d (.inr j))) else x (components d (.inr i)))
    split_ifs
    · refine (ContDiff.sum fun j _ => ?_).neg
      exact ((contDiff_piLp 2).mp n j).mul (EuclideanSpace.proj (𝕜:=ℝ) (components d (.inr j))).contDiff
    · exact (EuclideanSpace.proj (𝕜:=ℝ) (components d (.inr i))).contDiff
  · exact (EuclideanSpace.proj (𝕜:=ℝ) (components d (.inr b))).contDiff
  · exact (EuclideanSpace.proj (𝕜:=ℝ) (components d (.inl b))).contDiff

set_option maxHeartbeats 650000 in
open SubcriticalSecantsConstraints in
theorem supercriticalAlong (a : Fin (r+1) → ι) (b : Fin d) (f : Map C (Site d))
    (Y : Fin N → Map C (Site d)) (t : Fin N → ℝ) (z : Config δ r d)
    (U : ∀ i, z.1.1 i∈(C (a i)).source) :
    let G := fun u : (Fin N → ℝ) × Config δ r d => supercriticalEval a b (perturb f Y u.1) u.2
    ContDiffAt ℝ ∞ G (t,z) ∧ ∀ v, fderiv ℝ G (t,z) (v,0) =
      ∑ j, v j • supercriticalVariation a b (perturb f Y t) z (Y j) := by
  let G := fun u : (Fin N → ℝ) × Config δ r d => supercriticalEval a b (perturb f Y u.1) u.2
  let T := SubcriticalSecantsCharts.chart b
  let P := (Fin N → ℝ) × Config δ r d
  let geom (u : P) := u.2.2
  have hgeom : ContDiffAt ℝ ∞ geom (t,z) := by dsimp [geom]; fun_prop
  obtain ⟨hc,hn,hR,hh⟩ := chart_parameters_smooth b
  have smooth : ContDiffAt ℝ ∞ G (t,z) := by
    change ContDiffAt ℝ ∞ (fun u : (Fin N → ℝ) × Config δ r d => fun i =>
      (sphereJet (chartMap (perturb f Y u.1) (a i)) (u.2.1.1 i) (T.center u.2.2) (T.radius u.2.2),
       planeJet (chartMap (perturb f Y u.1) (a i)) (u.2.1.1 i) (T.normal u.2.2) (T.offset u.2.2))) (t,z)
    apply contDiffAt_pi.mpr
    intro i
    exact rows_smooth (P:=P) (u:=(t,z)) f Y (a i) Prod.fst (fun u => u.2.1.1 i)
      (fun u => T.center u.2.2) (fun u => T.normal u.2.2)
      (fun u => T.radius u.2.2) (fun u => T.offset u.2.2) (U i) contDiffAt_fst (by fun_prop)
      (hc.contDiffAt.fun_comp (f:=geom) (t,z) hgeom) (hn.contDiffAt.fun_comp (f:=geom) (t,z) hgeom)
      (hR.contDiffAt.fun_comp (f:=geom) (t,z) hgeom) (hh.contDiffAt.fun_comp (f:=geom) (t,z) hgeom)
  refine ⟨smooth,parameter_component (smooth.differentiableAt (by simp)) ?_⟩
  intro j
  exact hasDerivAt_pi.mpr (fun i => rows_line f Y t (a i) j (U i) (T.center z.2) (T.normal z.2) (T.radius z.2) (T.offset z.2))

def coplanarEval (a : Fin (r+1) → ι) (b : ι) (j : Fin (k+1)) (f : Map C (Site (k+1))) :=
  planeTests (fun i => chartMap f (a i)) (chartMap f b)
    (CoplanarContactPhysical.normal j) (CoplanarContactPhysical.offset j)

def coplanarVariation (a : Fin (r+1) → ι) (b : ι) (j : Fin (k+1)) (f : Map C (Site (k+1)))
    (z : Coplanar δ r (k+1)) (Y : Map C (Site (k+1))) : CoplanarTests δ r :=
  let c := z.2.2.1.1
  let ν := CoplanarContactPhysical.normal j z.2.2.2
  let rows i x := (firstJet (powerVariation (chartMap f i) (chartMap Y i) c) x,
      firstJet (planeVariation (chartMap Y i) ν) x)
  (fun i => rows (a i) (z.1.1 i), (rows b z.2.1).1, (rows b z.2.1).2.1)

set_option maxHeartbeats 650000 in
theorem coplanarAlong (a : Fin (r+1) → ι) (b : ι) (j : Fin (k+1))
    (f : Map C (Site (k+1))) (Y : Fin N → Map C (Site (k+1)))
    (t : Fin N → ℝ) (z : Coplanar δ r (k+1))
    (U : ∀ i, z.1.1 i∈(C (a i)).source) (W : z.2.1∈(C b).source) :
    let G := fun u : (Fin N → ℝ) × Coplanar δ r (k+1) => coplanarEval a b j (perturb f Y u.1) u.2
    ContDiffAt ℝ ∞ G (t,z) ∧ ∀ v, fderiv ℝ G (t,z) (v,0) =
      ∑ k, v k • coplanarVariation a b j (perturb f Y t) z (Y k) := by
  let G := fun u : (Fin N → ℝ) × Coplanar δ r (k+1) => coplanarEval a b j (perturb f Y u.1) u.2
  let P := (Fin N → ℝ) × Coplanar δ r (k+1)
  let c (u : P) := u.2.2.2.1.1
  let R (u : P) := u.2.2.2.1.2
  let ν (u : P) := CoplanarContactPhysical.normal j u.2.2.2.2
  let h (u : P) := CoplanarContactPhysical.offset j u.2.2.2.2
  let geom (u : P) := u.2.2.2.2
  have hgeom : ContDiffAt ℝ ∞ geom (t,z) := by dsimp [geom]; fun_prop
  have smoothRow (a' : ι) (ξ : P → Site δ) (hξ : ContDiffAt ℝ ∞ ξ (t,z)) (H : ξ (t,z)∈(C a').source) :=
    rows_smooth (P:=P) (u:=(t,z)) f Y a' Prod.fst ξ c ν R h H contDiffAt_fst hξ (by dsimp [c]; fun_prop)
      ((CoplanarContactPhysical.smooth_normal j).contDiffAt.fun_comp (f:=geom) (t,z) hgeom) (by dsimp [R]; fun_prop)
      ((CoplanarContactPhysical.smooth_offset j).contDiffAt.fun_comp (f:=geom) (t,z) hgeom)
  have smooth : ContDiffAt ℝ ∞ G (t,z) := by
    have ex := smoothRow b (fun u => u.2.2.1) (by fun_prop) W
    exact (contDiffAt_pi.mpr fun i => smoothRow (a i) (fun u => u.2.1.1 i) (by fun_prop) (U i)).prodMk
      (ex.fst.prodMk ex.snd.fst)
  refine ⟨smooth,parameter_component (smooth.differentiableAt (by simp)) ?_⟩
  intro l
  have ex := rows_line f Y t b l W (c (t,z)) (ν (t,z)) (R (t,z)) (h (t,z))
  exact (hasDerivAt_pi.mpr (fun i => rows_line f Y t (a i) l (U i) (c (t,z)) (ν (t,z)) (R (t,z)) (h (t,z)))).prodMk
    (ex.fst.prodMk ex.snd.fst)

end Crossings.IncidenceFamilyJetsPlane
