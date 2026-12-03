-- Perturbing lifted heights to resolve cospherical ties.
import Crossings.SoCG.PhysicalCoverRule
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace Crossings.SoCG.CoherentTie
open Set Filter Function Polynomial
open scoped Topology Polynomial
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

def perturb (h : Fin n → ℝ) (r : ℝ) (i : Fin n) := h i+r^(i.val+1)

def Lower (x : Fin n → E) (h : Fin n → ℝ) (I : Finset (Fin n)) : Prop :=
  ∃ f : E →ᵃ[ℝ] ℝ, (∀ j, f (x j)≤h j) ∧ ∀ j ∈ I, f (x j)=h j

def Through (x : Fin n → E) (h : Fin n → ℝ) (I : Finset (Fin n)) : Prop :=
  ∃ f : E →ᵃ[ℝ] ℝ, ∀ j ∈ I, f (x j)=h j

private def ptPoly (h : Fin n → ℝ) (i : Fin n) : ℝ[X] := C (h i)+X^(i.val+1)

private def gap (h : Fin n → ℝ) (I : Finset (Fin n)) (w : I → ℝ) (j : Fin n) : ℝ[X] :=
  ptPoly h j - ∑ i : I, C (w i)*ptPoly h i

private theorem gap_nonzero (h : Fin n → ℝ) (I : Finset (Fin n)) (w : I → ℝ)
    (j : Fin n) (hj : j∉I) : gap h I w j≠0 := by
  have other (i : I) : j.val ≠ i.val.val := by
    intro eq
    exact hj (Fin.ext eq ▸ i.property)
  have value : (gap h I w j).coeff (j.val+1)=1 := by
    simp [gap,ptPoly,finsetSum_coeff,coeff_C_mul,coeff_X_pow,other]
  intro zero
  simp [zero] at value

private theorem eval_gap (h : Fin n → ℝ) (I : Finset (Fin n)) (w : I → ℝ)
    (j : Fin n) (r : ℝ) :
    (gap h I w j).eval r=perturb h r j-∑ i : I,w i * perturb h r i := by
  simp [gap,ptPoly,perturb,eval_finsetSum]

private theorem good_poly (p : ℝ[X]) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (0≤p.eval r → 0≤p.eval 0) ∧ (p≠0 → p.eval r≠0) := by
  have A : ∀ᶠ r : ℝ in 𝓝[>] 0, 0≤p.eval r → 0≤p.eval 0 := by
    by_cases ha : 0≤p.eval 0
    · exact Eventually.of_forall fun _ _ => ha
    have lc : ∀ᶠ r : ℝ in 𝓝 0, p.eval r<0 := p.continuous.continuousAt.eventually_lt_const (lt_of_not_ge ha)
    filter_upwards [lc.filter_mono nhdsWithin_le_nhds] with r hr using fun q => False.elim (not_lt_of_ge q hr)
  have B : ∀ᶠ r : ℝ in 𝓝[>] 0, p≠0 → p.eval r≠0 := by
    by_cases hp : p=0
    · simp [hp]
    have l : 𝓝[>] (0:ℝ) ≤ cofinite := (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ e => ne_of_gt e)).trans (nhdsNE_le_cofinite 0)
    filter_upwards [(p.eventually_eval_ne_zero_cofinite hp).filter_mono l] with r hr using fun _ => hr
  exact A.and B

omit [FiniteDimensional ℝ E] in
private def interp {I : Finset (Fin n)} (B : AffineBasis I ℝ E) (h : Fin n → ℝ) : E →ᵃ[ℝ] ℝ :=
  ∑ i : I, h i • B.coord i

omit [FiniteDimensional ℝ E] in
private theorem interp_apply {I : Finset (Fin n)} (B : AffineBasis I ℝ E) (h : Fin n → ℝ)
    (q : E) : interp B h q=∑ i : I,B.coord i q*h i := by
  let ev : (E →ᵃ[ℝ] ℝ) →+ ℝ := ⟨⟨fun f => f q,rfl⟩,fun _ _ => rfl⟩
  change ev (∑ i : I,h i • B.coord i)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

omit [FiniteDimensional ℝ E] in
private theorem interp_node {I : Finset (Fin n)} (B : AffineBasis I ℝ E) (h : Fin n → ℝ)
    (j : I) : interp B h (B j)=h j := by
  classical
  simp [interp_apply,B.coord_apply]

omit [FiniteDimensional ℝ E] in
private theorem plane_unique {I : Finset (Fin n)} (B : AffineBasis I ℝ E)
    (h : Fin n → ℝ) (f : E →ᵃ[ℝ] ℝ) (eqn : ∀ i : I, f (B i)=h i) :
    f=interp B h := by
  apply AffineMap.ext_on B.tot
  rintro _ ⟨i,rfl⟩
  exact (eqn i).trans (interp_node B h i).symm

omit [FiniteDimensional ℝ E] in
private theorem for_basis (x : Fin n → E) (h : Fin n → ℝ) (I : Finset (Fin n))
    (B : AffineBasis I ℝ E) (bx : ∀ i : I, B i=x i) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (Lower x (perturb h r) I → Lower x h I) ∧
      ∀ j∉I, ¬Through x (perturb h r) (insert j I) := by
  classical
  let p (j : Fin n) := gap h I (fun i => B.coord i (x j)) j
  have finite_all := (Filter.eventually_all).mpr (fun j : Fin n => good_poly (p j))
  filter_upwards [finite_all] with r good
  have eval (j : Fin n) (u : ℝ) : (p j).eval u = perturb h u j-interp B (perturb h u) (x j) := by
    rw [interp_apply]
    exact eval_gap _ _ _ _ _
  have atzero (j : Fin n) : (p j).eval 0=h j-interp B h (x j) := by
    rw [eval]
    rw [show perturb h 0=h from funext fun z => by simp [perturb]]
  constructor
  · rintro ⟨f,leH,heq⟩
    have fe := plane_unique B _ f fun i => bx i ▸ heq i i.property
    refine ⟨interp B h,?_,?_⟩
    · intro j
      have g := (good j).1 (show 0≤(p j).eval r from by rw [eval,←fe]; exact sub_nonneg.mpr (leH j))
      rw [atzero] at g
      exact sub_nonneg.mp g
    · intro j hj
      exact bx ⟨j,hj⟩ ▸ interp_node B h ⟨j,hj⟩
  · intro j hj
    rintro ⟨f,e⟩
    have fe := plane_unique B _ f fun i => bx i ▸ e i (Finset.mem_insert_of_mem i.property)
    apply (good j).2 (gap_nonzero _ _ _ _ hj)
    rw [eval,←fe,e j (Finset.mem_insert_self _ _),sub_self]

omit [FiniteDimensional ℝ E] in

theorem eventually_generic (x : Fin n → E) (h : Fin n → ℝ) (d : ℕ)
    (hd : Module.finrank ℝ E=d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ I : Finset (Fin n), I.card=d+1 →
      affineSpan ℝ (x '' (I : Set (Fin n)))=⊤ →
      (Lower x (perturb h r) I → Lower x h I) ∧ ∀ j∉I, ¬Through x (perturb h r) (insert j I) := by
  classical
  apply Filter.eventually_all.mpr
  intro I
  by_cases H : I.card=d+1 ∧ affineSpan ℝ (x '' (I:Set (Fin n)))=⊤
  · let X (i : I) := x i
    have ir : range X=x '' (I:Set (Fin n)) := by ext z; exact ⟨fun ⟨i,e⟩ => ⟨i,i.property,e⟩, fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩
    have span : affineSpan ℝ (range X)=⊤ := ir ▸ H.2
    have ind : AffineIndependent ℝ X := by
      apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ X (n:=d) (by simpa using H.1)).mpr
      rw [← direction_affineSpan,span,AffineSubspace.direction_top,finrank_top,hd]
    let B : AffineBasis I ℝ E := ⟨X,ind,span⟩
    filter_upwards [for_basis x h I B (fun _ => rfl)] with r good using fun _ _ => good
  · exact Eventually.of_forall fun _ a b => False.elim (H ⟨a,b⟩)

omit [FiniteDimensional ℝ E] in
theorem eventually_refines (x : Fin n → E) (h : Fin n → ℝ) (d : ℕ)
    (hd : Module.finrank ℝ E=d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ I : Finset (Fin n), I.card=d+1 →
      affineSpan ℝ (x '' (I : Set (Fin n)))=⊤ → Lower x (perturb h r) I →
      Lower x h I ∧ ∀ j∉I, ¬Lower x (perturb h r) (insert j I) := by
  filter_upwards [eventually_generic x h d hd] with r good
  intro I card full lower
  obtain ⟨refine,strict⟩ := good I card full
  exact ⟨refine lower,fun j hj ⟨f,_,e⟩ => strict j hj ⟨f,e⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem basis_indices (x : Fin n → E) {J : Finset (Fin n)}
    (full : affineSpan ℝ (x '' (J : Set (Fin n))) = ⊤) :
    ∃ I ⊆ J, ∃ B : AffineBasis I ℝ E, (∀ i : I, B i=x i) ∧
      I.card=Module.finrank ℝ E+1 ∧ affineSpan ℝ (x '' (I:Set (Fin n)))=⊤ := by
  classical
  obtain ⟨U,sub,B,bx⟩ := AffineBasis.exists_affine_subbasis full
  have fin : U.Finite := (J.finite_toSet.image x).subset sub
  let : Fintype U := fin.fintype
  choose ix inside eqn using fun p : U => sub p.property
  have inj : Injective ix := by
    intro p q e
    exact Subtype.ext ((eqn p).symm.trans ((congrArg x e).trans (eqn q)))
  let I := Finset.univ.image ix
  have eqU : x '' (I : Set (Fin n))=U := by
    ext y
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
      exact (eqn p) ▸ p.property
    · intro hy
      exact ⟨ix ⟨y,hy⟩,Finset.mem_image_of_mem ix (Finset.mem_univ _),eqn _⟩
  let Y (i : I) := x i
  have ir : range Y=x '' (I:Set (Fin n)) := by
    ext z; exact ⟨fun ⟨i,e⟩ => ⟨i,i.property,e⟩,fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩
  have spanU : affineSpan ℝ U=⊤ := by simpa only [bx,Subtype.range_coe] using B.tot
  have span : affineSpan ℝ (range Y)=⊤ := by rw [ir,eqU,spanU]
  have card : I.card=Module.finrank ℝ E+1 := by simpa only [I,Finset.card_image_of_injective _ inj,Finset.card_univ] using B.card_eq_finrank_add_one
  have ind : AffineIndependent ℝ Y := by
    apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ Y (n:=Module.finrank ℝ E) (by simpa using card)).mpr
    rw [← direction_affineSpan,span,AffineSubspace.direction_top,finrank_top]
  refine ⟨I,?_,⟨Y,ind,span⟩,(fun _ => rfl),card,eqU ▸ spanU⟩
  intro j hj
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hj
  exact inside p

omit [FiniteDimensional ℝ E] in
private theorem lifted_full (x : Fin n → E) (g : Fin n → ℝ) {I J : Finset (Fin n)}
    (sub : I ⊆ J) (B : AffineBasis I ℝ E) (bx : ∀ i : I,B i=x i)
    (span : affineSpan ℝ (x '' (I:Set (Fin n)))=⊤) {j : Fin n} (hj : j ∈ J)
    (extra : ¬Through x g (insert j I)) :
    affineSpan ℝ ((fun i => (x i,g i)) '' (J:Set (Fin n)))=⊤ := by
  let f := interp B g
  let F := (AffineMap.id ℝ E).prod f
  let A := affineSpan ℝ ((fun i => (x i,g i)) '' (J:Set (Fin n)))
  have atnode (i : Fin n) (hi : i ∈ I) : f (x i)=g i := bx ⟨i,hi⟩ ▸ interp_node B g ⟨i,hi⟩
  have node (i : Fin n) (hi : i∈J) : (x i,g i) ∈ A := mem_affineSpan ℝ ⟨i,hi,rfl⟩
  have incl : affineSpan ℝ (x '' (I:Set (Fin n))) ≤ A.comap F := by
    apply affineSpan_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change (x i,f (x i))∈A
    rw [atnode i hi]
    exact node i (sub hi)
  have all (z : E) : (z,f z)∈A := incl (span ▸ AffineSubspace.mem_top ℝ E z)
  have ne : g j-f (x j)≠0 := by
    intro eq
    apply extra
    refine ⟨f,fun l hl => ?_⟩
    obtain rfl|mem := Finset.mem_insert.mp hl
    · exact (sub_eq_zero.mp eq).symm
    · exact atnode _ mem
  have vert : (0,g j-f (x j)) ∈ A.direction := by
    simpa [vsub_eq_sub,Prod.mk_sub_mk] using A.vsub_mem_direction (node j hj) (all (x j))
  change A=⊤
  apply top_unique
  rintro ⟨z,u⟩ _
  have lifted := A.vadd_mem_of_mem_direction (A.direction.smul_mem ((u-f z)/(g j-f (x j))) vert) (all z)
  simpa [vadd_eq_add,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,div_mul_cancel₀ _ ne] using lifted

omit [FiniteDimensional ℝ E] in

theorem eventually_lifted_span (x : Fin n → E) (h : Fin n → ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ J : Finset (Fin n), Module.finrank ℝ E+1<J.card →
      affineSpan ℝ (x '' (J:Set (Fin n)))=⊤ →
      affineSpan ℝ ((fun i => (x i,perturb h r i)) '' (J:Set (Fin n)))=⊤ := by
  classical
  filter_upwards [eventually_generic x h _ rfl] with r generic
  intro J size span
  obtain ⟨I,sub,B,bx,card,full⟩ := basis_indices x span
  obtain ⟨j,hj,off⟩ := Finset.exists_mem_notMem_of_card_lt_card (show I.card<J.card by omega)
  exact lifted_full x _ sub B bx full hj ((generic I card full).2 j off)

omit [FiniteDimensional ℝ E] in

theorem exists_rational (x : Fin n → E) (h : Fin n → ℝ) {cap : ℝ} (hc : 0<cap) :
    ∃ r : ℚ, 0<(r:ℝ) ∧ (r:ℝ)<cap ∧
      (∀ I : Finset (Fin n), I.card=Module.finrank ℝ E+1 →
        affineSpan ℝ (x '' (I:Set (Fin n)))=⊤ → Lower x (perturb h r) I → Lower x h I) ∧
      (∀ J : Finset (Fin n), Module.finrank ℝ E+1<J.card →
        affineSpan ℝ (x '' (J:Set (Fin n)))=⊤ →
        affineSpan ℝ ((fun i => (x i,perturb h r i)) '' (J:Set (Fin n)))=⊤) := by
  have joint := (eventually_generic x h _ rfl).and (eventually_lifted_span x h)
  obtain ⟨R,pos,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp joint
  obtain ⟨r,left,right⟩ := exists_rat_btwn (lt_min pos hc)
  have obs := good (a:=(r:ℝ)) ⟨left,(lt_min_iff.mp right).1⟩
  exact ⟨r,left,(lt_min_iff.mp right).2,fun I card span => (obs.1 I card span).1,obs.2⟩

omit [FiniteDimensional ℝ E] in

theorem eventually_reciprocal (x : Fin n → E) (h : Fin n → ℝ) (d : ℕ)
    (hd : Module.finrank ℝ E=d) :
    ∀ᶠ k : ℕ in atTop, ∀ I : Finset (Fin n), I.card=d+1 →
      affineSpan ℝ (x '' (I:Set (Fin n)))=⊤ → Lower x (perturb h (1/((k:ℝ)+1))) I →
      Lower x h I ∧ ∀ j∉I, ¬Lower x (perturb h (1/((k:ℝ)+1))) (insert j I) := by
  have lim : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun k =>
      show 0 < 1/((k:ℝ)+1) by positivity⟩
  exact lim.eventually (eventually_refines x h d hd)

omit [FiniteDimensional ℝ E] in
theorem exists_reciprocal (x : Fin n → E) (h : Fin n → ℝ) (d : ℕ)
    (hd : Module.finrank ℝ E=d) :
    ∃ k : ℕ, ∀ I : Finset (Fin n), I.card=d+1 →
      affineSpan ℝ (x '' (I:Set (Fin n)))=⊤ → Lower x (perturb h (1/((k:ℝ)+1))) I →
      Lower x h I ∧ ∀ j∉I, ¬Lower x (perturb h (1/((k:ℝ)+1))) (insert j I) :=
  (eventually_reciprocal x h d hd).exists

end Crossings.SoCG.CoherentTie
