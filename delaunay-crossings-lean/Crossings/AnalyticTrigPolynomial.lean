-- Plane polynomials on the unit circle have finite real harmonic expansions.
import Crossings.AnalyticHermite

noncomputable section
namespace Crossings.AnalyticTrigPolynomial
open Real Set AnalyticHermite SmoothHelixAssembly

def cosine (j : ℤ) (x : ℝ) := cos ((j:ℝ)*x)
def sine (j : ℤ) (x : ℝ) := sin ((j:ℝ)*x)

def harmonics : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ
    (range (fun n : ℕ => cosine n) ∪ range (fun n : ℕ => sine n))

theorem cosine_mem (j : ℤ) : cosine j ∈ harmonics := by
  cases j with
  | ofNat n => exact Submodule.subset_span (Or.inl ⟨n,rfl⟩)
  | negSucc n =>
    have eq : cosine (Int.negSucc n) = cosine ((n+1:ℕ):ℤ) := by
      funext t
      simp [cosine,Int.cast_negSucc]
      rw [show (-1 + -(n:ℝ))*t = -(((n:ℝ)+1)*t) by ring, cos_neg]
    rw [eq]
    exact Submodule.subset_span (Or.inl ⟨n+1,rfl⟩)

theorem sine_mem (j : ℤ) : sine j ∈ harmonics := by
  cases j with
  | ofNat n => exact Submodule.subset_span (Or.inr ⟨n,rfl⟩)
  | negSucc n =>
    have eq : sine (Int.negSucc n) = -sine ((n+1:ℕ):ℤ) := by
      funext t
      simp [sine,Int.cast_negSucc]
      rw [show (-1 + -(n:ℝ))*t = -(((n:ℝ)+1)*t) by ring, sin_neg]
    rw [eq]
    exact harmonics.neg_mem (Submodule.subset_span (Or.inr ⟨n+1,rfl⟩))

theorem constant_mem (a : ℝ) : (fun _ : ℝ => a)∈harmonics := by
  simpa [cosine,Pi.smul_def,smul_eq_mul] using harmonics.smul_mem a (cosine_mem 0)

private theorem cc (m n : ℤ) : cosine m*cosine n ∈ harmonics := by
  have eq : cosine m*cosine n=(1/2:ℝ) • (cosine (m+n)+cosine (m-n)) := by
    funext t
    simp [cosine,add_mul,sub_mul,cos_add,cos_sub]
    ring
  rw [eq]
  exact harmonics.smul_mem _ (harmonics.add_mem (cosine_mem _) (cosine_mem _))

private theorem cs (m n : ℤ) : cosine m*sine n ∈ harmonics := by
  have eq : cosine m*sine n=(1/2:ℝ) • (sine (m+n)-sine (m-n)) := by
    funext t
    simp [cosine,sine,add_mul,sub_mul,sin_add,sin_sub]
    ring
  rw [eq]
  exact harmonics.smul_mem _ (harmonics.sub_mem (sine_mem _) (sine_mem _))

private theorem ss (m n : ℤ) : sine m*sine n ∈ harmonics := by
  have eq : sine m*sine n=(1/2:ℝ) • (cosine (m-n)-cosine (m+n)) := by
    funext t
    simp [cosine,sine,add_mul,sub_mul,cos_sub,cos_add]
    ring
  rw [eq]
  exact harmonics.smul_mem _ (harmonics.sub_mem (cosine_mem _) (cosine_mem _))

private theorem multiply {g : ℝ→ℝ} (gen : ∀ n : ℕ,
    cosine n * g ∈ harmonics ∧ sine n * g ∈ harmonics) {f : ℝ → ℝ} (h : f∈harmonics) :
    f*g ∈ harmonics := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · exact (gen n).1
    · exact (gen n).2
  | zero => simp [harmonics]
  | add f h _ _ hf hh => simpa only [add_mul] using harmonics.add_mem hf hh
  | smul a f _ hf => simpa only [smul_mul_assoc] using harmonics.smul_mem a hf

theorem times_cos {f : ℝ → ℝ} (h : f∈harmonics) :
    (fun t => f t * cos t)∈harmonics := by
  simpa [cosine,Pi.mul_def] using multiply (g:=cosine 1)
    (fun n => ⟨cc n 1,(mul_comm (sine n) (cosine 1)) ▸ cs 1 n⟩) h

theorem times_sin {f : ℝ → ℝ} (h : f∈harmonics) :
    (fun t => f t * sin t)∈harmonics := by
  simpa [sine,Pi.mul_def] using multiply (g:=sine 1) (fun n => ⟨cs n 1,ss n 1⟩) h

theorem polynomial (P : Poly) : (fun t => evalP P (dir t)) ∈ harmonics := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [evalP] using constant_mem a
  | add p q hp hq => simpa [evalP,Pi.add_def] using harmonics.add_mem hp hq
  | mul_X p i hp =>
    fin_cases i
    · simpa [evalP,dir] using times_cos hp
    · simpa [evalP,dir] using times_sin hp

end Crossings.AnalyticTrigPolynomial
