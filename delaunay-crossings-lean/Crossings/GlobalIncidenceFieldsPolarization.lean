-- Polarization of the full marked-contact test through two translates of an arbitrary smooth map in the topology of all its derivatives.
import Crossings.GlobalIncidenceFieldsFlat
import Crossings.IncidenceFamilyJets

noncomputable section
namespace Crossings.GlobalIncidenceFieldsPolarization

open Set Filter Function Secant ExtraContacts FlatContactIncidence SmoothEmbeddingSpace
open GlobalIncidenceFields GlobalIncidenceFieldsFlat IncidenceFamilyJets
open scoped ContDiff Topology InnerProductSpace

variable {δ d r : ℕ} {X I : Type*} [TopologicalSpace X]

def translate {k : ℕ} {C : I → OpenPartialHomeomorph (Site k) X}
    (Y : Map C (Site d)) (t : ℝ) (f : Map C (Site d)) : Map C (Site d) where
  f p := f.f p + t • Y.f p
  smooth i := (f.smooth i).add ((Y.smooth i).const_smul t)

theorem translate_continuous {k : ℕ} {C : I → OpenPartialHomeomorph (Site k) X}
    (Y : Map C (Site d)) (t : ℝ) : Continuous (translate Y t) := by
  apply (map_continuous_iff _).mpr
  intro i n
  apply ContinuousMap.continuous_of_continuous_uncurry
  have eq (w : Map C (Site d) × (C i).source) :
      jet (translate Y t w.1) i n w.2 = jet w.1 i n w.2 + t • jet Y i n w.2 := by
    have sm (f : Map C (Site d)) : ContDiffAt ℝ n (coord f i) w.2 :=
      ((f.smooth i).contDiffAt ((C i).open_source.mem_nhds w.2.property)).of_le (by simp)
    change iteratedFDeriv ℝ n (fun x => coord w.1 i x+t • coord Y i x) w.2 = _
    rw [fun_iteratedFDeriv_add_apply (sm _) ((sm Y).const_smul t),iteratedFDeriv_const_smul_apply' (sm Y)]
    rfl
  exact ((eval_jet (E:=Site d) i n).add ((continuous_const (y:=t)).smul ((jet Y i n).continuous.comp continuous_snd))).congr
    (fun w => (eq w).symm)

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem polar_jet (n : ℕ) {f Y : D → E} {x : D} (hf : ContDiffAt ℝ ∞ f x)
    (hY : ContDiffAt ℝ ∞ Y x) (c : E) (R : ℝ) (v : Fin n → D) :
    iteratedFDeriv ℝ n (powerVariation f Y c) x v = (1/2:ℝ) *
      (iteratedFDeriv ℝ n (power (shift f Y 1) c R) x v -
       iteratedFDeriv ℝ n (power (shift f Y (-1)) c R) x v) := by
  let P := power (shift f Y 1) c R
  let Q := power (shift f Y (-1)) c R
  have sm (t : ℝ) : ContDiffAt ℝ n (power (shift f Y t) c R) x :=
    ((((hf.add (hY.const_smul t)).sub contDiffAt_const).norm_sq (𝕜:=ℝ)).sub contDiffAt_const).of_le (by simp)
  have eq : powerVariation f Y c = (1/2 : ℝ) • (P-Q) := by
    funext y
    change 2*⟪f y-c,Y y⟫_ℝ=(1/2:ℝ) * ((‖f y+(1:ℝ) • Y y-c‖^2-R^2) -
                                       (‖f y+(-1:ℝ) • Y y-c‖^2-R^2))
    simp only [one_smul,neg_one_smul]
    rw [show f y+Y y-c=(f y-c)+Y y by abel,
      show f y+ -Y y-c=(f y-c)-Y y by abel,norm_add_sq_real (f y-c) (Y y),norm_sub_sq_real (f y-c) (Y y)]
    ring
  rw [eq,iteratedFDeriv_const_smul_apply (f:=P-Q) (a:=(1/2:ℝ)) ((sm 1).sub (sm (-1))),iteratedFDeriv_sub_apply (f:=P) (g:=Q) (sm 1) (sm (-1))]
  rfl

variable {C : I → OpenPartialHomeomorph (Site (δ+1)) X}

def test (a : Fin (r+1) → I) (i : Fin (r+1)) (dir : Site δ → Site (δ+1))
    (f : Map C (Site d)) (z : Config δ r d) : Tests δ r :=
  equations (fun l => coord f (a l)) i dir z

theorem polar_test (m : Embeddings C (Site d)) (Y : Map C (Site d))
    (a : Fin (r+1) → I) (i : Fin (r+1)) (dir : Site δ → Site (δ+1)) (z : Config δ r d)
    (src : ∀ j, z.1.1 j∈(C (a j)).source) :
    variation m a i dir z Y = (1/2:ℝ) • (test a i dir (translate Y 1 m.val) z -
      test a i dir (translate Y (-1) m.val) z) := by
  let f l := coord m.val (a l)
  let W l := coord Y (a l)
  let u := z.1.1
  let c := z.2.1.1
  let R := z.2.1.2
  let v := dir z.2.2
  have sm (b : Map C (Site d)) (l) : ContDiffAt ℝ ∞ (coord b (a l)) (u l) :=
    (b.smooth (a l)).contDiffAt ((C (a l)).open_source.mem_nhds (src l))
  have h (l n) (w : Fin n → Site (δ+1)) := polar_jet n (sm m.val l) (sm Y l) c R w
  have idj (l) (s : ℝ) : sphereJet (coord (translate Y s m.val) (a l)) (u l) c R =
      firstJet (power (shift (f l) (W l) s) c R) (u l) :=
    sphere_firstJet ((sm (translate Y s m.val) l).differentiableAt (by simp)) c R
  refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun j => ?_) ?_)
  · change firstJet (powerVariation (f l) (W l) c) (u l) = (1/2 : ℝ) •
      (sphereJet (coord (translate Y 1 m.val) (a l)) (u l) c R -
       sphereJet (coord (translate Y (-1) m.val) (a l)) (u l) c R)
    rw [idj,idj]
    apply Prod.ext
    · change powerVariation (f l) (W l) c (u l)=(1/2:ℝ)*(power (shift (f l) (W l) 1) c R (u l)-power (shift (f l) (W l) (-1)) c R (u l))
      simpa only [iteratedFDeriv_zero_apply] using h l 0 (fun _ => 0)
    · funext j
      let e := EuclideanSpace.single j (1:ℝ)
      change fderiv ℝ (powerVariation (f l) (W l) c) (u l) e = (1/2:ℝ)*(fderiv ℝ (power (shift (f l) (W l) 1) c R) (u l) e-fderiv ℝ (power (shift (f l) (W l) (-1)) c R) (u l) e)
      simpa only [iteratedFDeriv_one_apply] using h l 1 (fun _ => EuclideanSpace.single j 1)
  · let e := EuclideanSpace.single j (1:ℝ)
    let H (q : Site (δ+1) → ℝ) := fderiv ℝ (fderiv ℝ q) (u i) v e
    change H (powerVariation (f i) (W i) c)=(1/2:ℝ)*(H (power (shift (f i) (W i) 1) c R)-H (power (shift (f i) (W i) (-1)) c R))
    simpa only [H,e,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
      using h i 2 ![v,EuclideanSpace.single j 1]
  · exact h i 3 (fun _ => v)

theorem variation_cont_of_translates
    (m : Embeddings C (Site d)) (Y : Map C (Site d)) (a : Fin (r+1) → I)
    (i : Fin (r+1)) (dir : Site δ → Site (δ+1)) (z : Config δ r d)
    (src : ∀ j, z.1.1 j∈(C (a j)).source)
    (h : ∀ t : ℝ, ContinuousAt (fun w : Embeddings C (Site d) × Config δ r d =>
      test a i dir (translate Y t w.1.val) w.2) (m,z)) :
    ContinuousAt (fun w : Embeddings C (Site d) × Config δ r d =>
      variation w.1 a i dir w.2 Y) (m,z) := by
  apply ((continuousAt_const (y:=(1/2:ℝ))).smul ((h 1).sub (h (-1)))).congr_of_eventuallyEq
  have near (j) : ∀ᶠ w : Embeddings C (Site d) × Config δ r d in 𝓝 (m,z),
      w.2.1.1 j∈(C (a j)).source :=
    (show Continuous (fun w : Embeddings C (Site d) × Config δ r d => w.2.1.1 j) by fun_prop).continuousAt
      ((C (a j)).open_source.mem_nhds (src j))
  filter_upwards [eventually_all.mpr near] with w hw
  exact polar_test w.1 Y a i dir w.2 hw

end Crossings.GlobalIncidenceFieldsPolarization
