-- An explicit spherical embedding for the positive-codimension ellipse-product construction.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

noncomputable section

namespace Crossings.ProductSphericalFactor

open Set Metric Topology
open scoped InnerProductSpace ContDiff
open WithLp

abbrev A (a : ℕ) := EuclideanSpace ℝ (Fin (a+2))
abbrev B (a b : ℕ) := EuclideanSpace ℝ (Fin (a+2) ⊕ Fin b)

def raw {a : ℕ} (b : ℕ) (u : A a) : B a b :=
  toLp 2 (Sum.elim (fun i => u i) (fun j => (u 0)^(2*j.val+3)))

def normalize {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u : Y) : Y := ‖u‖⁻¹ • u

def embed {a : ℕ} (b : ℕ) (u : A a) : B a b := normalize (raw b u)

def project {a b : ℕ} (y : B a b) : A a := toLp 2 (fun i => y (.inl i))

private theorem raw_ne_zero {a b : ℕ} {u : A a} (hu : u ≠ 0) : raw b u ≠ 0 := by
  intro h
  apply hu
  ext i
  exact congrArg (fun z : B a b => z (.inl i)) h

private theorem normalize_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : Y} (h : u≠0) :
    ‖normalize u‖ = 1 := by
  simp [normalize,norm_smul,h]

theorem analytic_raw {a b : ℕ} : ContDiff ℝ ω (raw (a:=a) b) := by
  apply (contDiff_piLp 2).mpr
  rintro (i|j)
  · exact (EuclideanSpace.proj i : A a →L[ℝ] ℝ).contDiff
  · exact (EuclideanSpace.proj 0 : A a →L[ℝ] ℝ).contDiff.pow _

theorem analytic_embed {a b : ℕ} {u : A a} (hu : u≠0) : ContDiffAt ℝ ω (embed b) u := by
  exact ((analytic_raw.contDiffAt.norm ℝ (raw_ne_zero hu)).inv (norm_ne_zero_iff.mpr (raw_ne_zero hu))).smul
    analytic_raw.contDiffAt

theorem analytic_recovery {a b : ℕ} {u : B a b} (hu : project u≠0) :
    ContDiffAt ℝ ω (fun z : B a b => normalize (project z)) u := by
  have p : ContDiff ℝ ω (project (a:=a) (b:=b)) := (contDiff_piLp 2).mpr
    (fun i => (EuclideanSpace.proj (Sum.inl i) : B a b →L[ℝ] ℝ).contDiff)
  exact ((p.contDiffAt.norm ℝ hu).inv (norm_ne_zero_iff.mpr hu)).smul p.contDiffAt

theorem unit_embed {a b : ℕ} {u : A a} (hu : ‖u‖=1) : ‖embed b u‖ = 1 :=
  normalize_norm (raw_ne_zero (fun h => by simp [h] at hu))

theorem project_embed {a b : ℕ} (u : A a) : project (embed b u) = ‖raw b u‖⁻¹ • u := by
  ext i
  rfl

theorem recover {a b : ℕ} {u : A a} (hu : ‖u‖=1) : normalize (project (embed b u)) = u := by
  have h := norm_pos_iff.mpr (raw_ne_zero (b:=b) (show u≠0 by intro e; simp [e] at hu))
  rw [project_embed,normalize,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),hu,mul_one,
    inv_inv,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem embedding_on_sphere (a b : ℕ) :
    IsEmbedding (fun u : sphere (0:A a) 1 => embed b u.val) := by
  have cont : Continuous (fun u : sphere (0:A a) 1 => embed b u.val) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hn := mem_sphere_zero_iff_norm.mp u.property
    exact (analytic_embed (fun h => by simp [h] at hn)).continuousAt.comp continuous_subtype_val.continuousAt
  apply Topology.IsClosedEmbedding.isEmbedding
  apply cont.isClosedEmbedding
  intro u v e
  have hu := recover (b:=b) (mem_sphere_zero_iff_norm.mp u.property)
  have hv := recover (b:=b) (mem_sphere_zero_iff_norm.mp v.property)
  exact Subtype.ext (hu.symm.trans ((congrArg (fun z : B a b => normalize (project z)) e).trans hv))

private theorem odd_coefficients {b : ℕ} (c : ℝ) (w : Fin b → ℝ)
    (rel : ∀ t ∈ Icc (-1:ℝ) 1, c*t + ∑ i, w i * t^(2*i.val+3) = 0) :
    c=0 ∧ ∀ i, w i=0 := by
  classical
  let n (j : Fin b) := 2*j.val+3
  let P : Polynomial ℝ := Polynomial.monomial 1 c + ∑ j, Polynomial.monomial (n j) (w j)
  have zero : P=0 := P.eq_zero_of_infinite_isRoot ((Set.Icc_infinite (by norm_num : (-1:ℝ)<1)).mono (by
    intro t ht
    change P.eval t=0
    simpa [P,n,Polynomial.eval_finsetSum,Polynomial.eval_monomial] using rel t ht))
  have coeff (j : ℕ) := congrArg (fun p : Polynomial ℝ => p.coeff j) zero
  constructor
  · have h := coeff 1
    have ne (i : Fin b) : n i≠1 := by dsimp [n]; omega
    simpa [P,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,ne,Ne.symm] using h
  · intro j
    have h := coeff (n j)
    have ne : n j≠1 := by dsimp [n]; omega
    have eq (i : Fin b) : n i=n j ↔ i=j := by dsimp [n]; constructor <;> intro h <;> omega
    simpa [P,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,ne,Ne.symm,eq] using h

private def meridian {a : ℕ} (t : ℝ) : A a :=
  toLp 2 (Fin.cons t (Fin.cons (Real.sqrt (1-t^2)) (fun _ => (0:ℝ))))

private theorem meridian_norm {a : ℕ} {t : ℝ} (ht : t∈Icc (-1:ℝ) 1) :
    ‖meridian (a:=a) t‖ = 1 := by
  have h := Real.sq_sqrt (x:=1-t^2) (by nlinarith [ht.1,ht.2,mul_nonneg (by linarith [ht.1]:0≤t+1) (by linarith [ht.2]:0≤1-t)])
  have v := EuclideanSpace.real_norm_sq_eq (meridian (a:=a) t)
  simp [meridian,Fin.sum_univ_succ] at v
  change ‖meridian (a:=a) t‖^2=t^2+(Real.sqrt (1-t^2))^2 at v
  nlinarith [norm_nonneg (meridian (a:=a) t)]

private theorem inner_raw {a b : ℕ} (w : B a b) (u : A a) :
    ⟪w,raw b u⟫_ℝ =
      (∑ i, w (.inl i)*u i) + ∑ j, w (.inr j)*(u 0)^(2*j.val+3) := by
  simp [PiLp.inner_apply,Fintype.sum_sum_type,raw,mul_comm]

theorem spans_linearly {a b : ℕ} (w : B a b)
    (h : ∀ u : A a, ‖u‖=1 → ⟪w,embed b u⟫_ℝ=0) : w=0 := by
  classical
  have kill (u : A a) (hu : ‖u‖=1) :
      (∑ i, w (.inl i)*u i)+(∑ j, w (.inr j)*(u 0)^(2*j.val+3))=0 := by
    have nonzero := norm_ne_zero_iff.mpr (raw_ne_zero (b:=b) (show u≠0 by intro e; simp [e] at hu))
    have wh := h u hu
    rw [embed,normalize,real_inner_smul_right,inner_raw] at wh
    exact (mul_eq_zero.mp wh).resolve_left (inv_ne_zero nonzero)
  have transverse (i : Fin (a+2)) (hi : i≠0) : w (.inl i)=0 := by
    have zero := kill (PiLp.single 2 i 1) (by simp)
    simpa [PiLp.single_apply,Ne.symm hi] using zero
  have poly (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) :
      w (.inl 0)*t + ∑ j, w (.inr j)*t^(2*j.val+3)=0 := by
    have all := kill (meridian t) (meridian_norm ht)
    have first : ∑ i, w (.inl i)*(meridian (a:=a) t) i=w (.inl 0)*t := by
      rw [Finset.sum_eq_single 0]
      · rfl
      · intro j _ hj; simp [transverse j hj]
      · simp
    rwa [first] at all
  obtain ⟨constant,rest⟩ := odd_coefficients _ _ poly
  ext (i|j)
  · by_cases hi : i=0
    · simpa [hi] using constant
    · exact transverse i hi
  · exact rest j

theorem neg_embed {a b : ℕ} (u : A a) : embed b (-u) = -embed b u := by
  have neg : raw b (-u) = -raw b u := by
    ext (i|j)
    · rfl
    · change (-u 0)^(2*j.val+3) = -(u 0)^(2*j.val+3)
      exact (show Odd (2*j.val+3) from ⟨j.val+1,by omega⟩).neg_pow _
  simp [embed,normalize,neg]

def image (a b : ℕ) := embed b '' sphere (0:A a) 1

theorem image_on_sphere (a b : ℕ) : image a b ⊆ sphere (0:B a b) 1 := by
  rintro _ ⟨u,hu,rfl⟩
  exact mem_sphere_zero_iff_norm.mpr (unit_embed (mem_sphere_zero_iff_norm.mp hu))

theorem compact_image (a b : ℕ) : IsCompact (image a b) :=
  (isCompact_sphere _ _).image_of_continuousOn (fun _ hu =>
    (analytic_embed (fun he => by simp [he] at hu)).continuousAt.continuousWithinAt)

theorem full_affine_span (a b : ℕ) : affineSpan ℝ (image a b) = ⊤ := by
  classical
  let P := vectorSpan ℝ (image a b)
  have Vne : (image a b).Nonempty := by
    refine ⟨_,⟨PiLp.single 2 0 (1:ℝ),?_,rfl⟩⟩
    simp
  apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (B a b) (B a b) Vne).mpr
  change P=⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro w hw
  apply spans_linearly w
  intro u hu
  have memP : embed b u-embed b (-u) ∈ P := vsub_mem_vectorSpan ℝ
    (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hu))
    (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr (by simpa using hu)))
  have inner := (Submodule.mem_orthogonal' P w).mp hw _ memP
  rw [neg_embed,inner_sub_right,inner_neg_right] at inner
  linarith

end Crossings.ProductSphericalFactor
