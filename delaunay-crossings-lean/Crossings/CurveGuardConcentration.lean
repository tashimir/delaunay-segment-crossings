-- Concentration for functions of a fixed number of independent sites.
import Crossings.CurveQuartetGuards

noncomputable section
namespace Crossings.CurveGuardConcentration

open Set MeasureTheory Real Crossings.Occupancy
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X]

private theorem integral_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {B : ℝ} (hf : Measurable f)
    (bound : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall bound)

private theorem exp_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {B : ℝ} (hf : Measurable f)
    (bound : ∀ x, |f x| ≤ B) (t : ℝ) : Integrable (fun x => exp (t*f x)) μ := by
  apply integral_bounded μ (Real.measurable_exp.comp (measurable_const.mul hf)) (B:=exp (|t| *B))
  intro x
  change |exp (t*f x)| ≤ _
  rw [abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact bound x)

private theorem integral_abs_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {B : ℝ} (bound : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := by
  simpa using (norm_integral_le_of_norm_le (f:=f) (μ:=μ) (integrable_const B)
    (Filter.Eventually.of_forall bound))

private theorem one_mgf {f : X → ℝ} (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : Measurable f) {B c t : ℝ} (bound : ∀ x, |f x| ≤ B) (osc : ∀ x y, |f x-f y| ≤ c)
    (small : |t| *c ≤ 1) :
    ∫ x, exp (t*f x) ∂μ ≤ exp (t*(∫ x, f x ∂μ)+(t*c)^2) := by
  let u := ∫ x, f x ∂μ
  have int := integral_bounded μ hf bound
  have clos (x : X) : |f x-u| ≤ c := by
    have h := integral_abs_bound μ (fun y => osc x y)
    simpa [integral_sub (integrable_const _) int,u] using h
  let g := fun x => t*(f x-u)
  have mg : Measurable g := measurable_const.mul (hf.sub measurable_const)
  have bg x : |g x| ≤ |t| *c := by dsimp [g]; rw [abs_mul]; gcongr; exact clos x
  have ig := integral_bounded μ mg bg
  have eg : Integrable (fun x => exp (g x)) μ := by
    simpa using exp_integrable μ mg bg 1
  have eq0 : ∫ x, g x ∂μ = 0 := by
    simp [g,integral_const_mul,integral_sub int (integrable_const u),u]
  have point (x : X) : exp (g x) ≤ 1+g x+(t*c)^2 := by
    have e := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ((bg x).trans small))
    have sq := mul_self_le_mul_self (abs_nonneg _) (bg x)
    rw [← sq_abs, pow_two] at e
    have rhs : (|t| *c)*(|t| *c)=(t*c)^2 := by
      calc
        _ = |t|^2*c^2 := by ring
        _ = _ := by rw [sq_abs]; ring
    linarith
  have mgf : ∫ x, exp (g x) ∂μ ≤ exp ((t*c)^2) := by
    have h := integral_mono eg (((integrable_const 1).add ig).add (integrable_const ((t*c)^2))) point
    have i1 : Integrable (fun x => 1+g x) μ := (integrable_const 1).add ig
    change (∫ x, exp (g x) ∂μ) ≤ ∫ x, (1+g x)+(t*c)^2 ∂μ at h
    rw [integral_add i1 (integrable_const ((t*c)^2)),
      integral_add (integrable_const 1) ig,eq0] at h
    simp at h
    linarith [Real.add_one_le_exp ((t*c)^2)]
  have rewriteExp x : exp (t*f x)=exp (t*u)*exp (g x) := by
    rw [← exp_add]; congr 1; dsimp [g]; ring
  simp_rw [rewriteExp]
  rw [integral_const_mul,exp_add]
  exact mul_le_mul_of_nonneg_left mgf (exp_pos _).le

private theorem meas_cons (n : ℕ) :
    Measurable (fun p : X × (Fin n → X) => Fin.cons (α:=fun _ : Fin (n+1) => X) p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (measurable_fst : Measurable (fun p : X × (Fin n → X) => p.1))
  · simpa [Function.comp_def] using ((measurable_pi_apply j).comp (measurable_snd : Measurable (fun p : X × (Fin n → X) => p.2)))

private theorem split_integral {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (f : (Fin (n+1) → X) → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂sampleLaw μ (n+1) = ∫ a, ∫ x, f (Fin.cons a x) ∂sampleLaw μ n ∂μ := by
  let F := fun p : X × (Fin n → X) => f (Fin.cons p.1 p.2)
  have eq : ∫ x, f x ∂sampleLaw μ (n+1) = ∫ p, F p ∂μ.prod (sampleLaw μ n) := by
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).integral_comp' f]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,F]
  exact eq.trans (integral_prod F (integral_bounded _ (hf.comp (meas_cons n)) (fun p => hb _)))

def Differences {n : ℕ} (f : (Fin n → X) → ℝ) (c : ℝ) : Prop :=
  ∀ (i : Fin n) (x y : Fin n → X), (∀ j, j≠i → x j=y j) → |f x-f y| ≤ c

theorem product_mgf (μ : Measure X) [IsProbabilityMeasure μ] {c t : ℝ}
    (small : |t| *c ≤ 1) (n : ℕ) (f : (Fin n → X) → ℝ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (hd : Differences f c) :
    ∫ x, exp (t*f x) ∂sampleLaw μ n ≤ exp (t*(∫ x, f x ∂sampleLaw μ n)+n*(t*c)^2) := by
  induction n with
  | zero =>
    let z : Fin 0 → X := Fin.elim0
    let v := f z
    have eq : f=Function.const _ v := funext fun x => congrArg f (Subsingleton.elim x z)
    rw [eq]
    simp [Function.const]
  | succ n ih =>
    let g := fun a : X => ∫ x, f (Fin.cons a x) ∂sampleLaw μ n
    have measF := hf.comp (meas_cons n)
    have mg : Measurable g := measF.stronglyMeasurable.integral_prod_right'.measurable
    have bg (a : X) : |g a| ≤ B := integral_abs_bound _ (fun x => hb (Fin.cons a x))
    have ms (a : X) : Measurable (fun x => f (Fin.cons a x)) :=
      measF.comp (measurable_const.prodMk measurable_id)
    have osc (a b : X) : |g a-g b| ≤ c := by
      have h (x : Fin n → X) : |f (Fin.cons a x)-f (Fin.cons b x)| ≤ c := by
        apply hd 0
        intro j hj
        exact Fin.cases (fun h => (h rfl).elim) (fun i _ => by simp) j hj
      have h' := integral_abs_bound (sampleLaw μ n) h
      simpa only [integral_sub (integral_bounded _ (ms a) (fun x => hb _))
        (integral_bounded _ (ms b) (fun x => hb _)),g] using h'
    have mtail (a : X) : ∫ x, exp (t*f (Fin.cons a x)) ∂sampleLaw μ n ≤
        exp (t*g a+n*(t*c)^2) := by
      apply ih _ (ms a) (fun x => hb _)
      intro i x y h
      apply hd i.succ
      intro j
      exact Fin.cases (fun _ => by simp) (fun j hj => by
        simp only [Fin.cons_succ]; exact h j (fun e => hj (congrArg Fin.succ e))) j
    have be (x) : |exp (t*f x)| ≤ exp (|t| *B) := by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hb x))
    have me : Measurable (fun x => exp (t*f x)) := Real.measurable_exp.comp (measurable_const.mul hf)
    have leftI := integral_bounded μ ((me.comp (meas_cons n)).stronglyMeasurable.integral_prod_right'.measurable)
      (fun a => integral_abs_bound (sampleLaw μ n) (fun x => be (Fin.cons a x)))
    have rightI := (exp_integrable μ mg bg t).mul_const (exp (n*(t*c)^2))
    rw [split_integral μ _ me be,split_integral μ _ hf hb]
    calc
      _ ≤ ∫ a, exp (t*g a)*exp (n*(t*c)^2) ∂μ := integral_mono leftI rightI (fun a =>
        (mtail a).trans_eq (exp_add ..))
      _ = (∫ a, exp (t*g a) ∂μ)*exp (n*(t*c)^2) := integral_mul_const ..
      _ ≤ exp (t*(∫ a, g a ∂μ)+(t*c)^2)*exp (n*(t*c)^2) :=
        mul_le_mul_of_nonneg_right (one_mgf μ mg bg osc small) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; dsimp [g]; push_cast; ring

theorem lower_tail (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
    (f : (Fin n → X) → ℝ) (hf : Measurable f) {B c t u : ℝ}
    (hb : ∀ x, |f x| ≤ B) (hd : Differences f c) (ht : 0≤t) (small : t*c≤1) :
    (sampleLaw μ n).real {x | f x ≤ u} ≤
      exp ((-t)*((∫ x, f x ∂sampleLaw μ n)-u)+n*(t*c)^2) := by
  let law := sampleLaw μ n
  let F := fun x => exp ((-t)*f x)
  have hi : Integrable F law := exp_integrable law hf hb (-t)
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=law)
    (Filter.Eventually.of_forall fun x => (exp_pos ((-t)*f x)).le) hi (exp ((-t)*u))
  have m := product_mgf μ (c:=c) (t:=-t) (by simpa [abs_of_nonneg ht] using small) n f hf hb hd
  apply le_of_mul_le_mul_left (a:=exp ((-t)*u)) _ (exp_pos _)
  calc
    _ ≤ exp ((-t)*u) * law.real {x | exp ((-t)*u) ≤ F x} :=
      mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx =>
        exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr ht))) (measure_ne_top _ _)) (exp_pos _).le
    _ ≤ ∫ x, F x ∂law := mark
    _ ≤ _ := m.trans (by rw [← exp_add]; apply exp_le_exp.mpr; ring_nf; rfl)

end Crossings.CurveGuardConcentration
