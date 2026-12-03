-- Plane and sphere sections of the two stereographic analytic circles.
import Crossings.AnalyticLinkEmbedding

noncomputable section
namespace Crossings.AnalyticLinkSections
open Set Real Metric CircleGeometry AnalyticLinkEmbedding AnalyticLinkStereography AnalyticLinkProjection AnalyticLinkHeights

theorem harmonics {c A B C D : ℝ}
    (ident : ∀ u : ℝ, c+A*cos u+B*sin u+C*cos (2*u)+D*sin (2*u)=0) :
    c=0 ∧ A=0 ∧ B=0 ∧ C=0 ∧ D=0 := by
  have h0 := ident 0
  have hπ := ident π
  have hp := ident (π/2)
  have hm := ident (-(π/2))
  simp [show 2*π=π+π by ring,cos_add,sin_add] at hπ
  simp at h0
  rw [show 2*(π/2)=π by ring] at hp
  rw [show 2*(-(π/2))= -π by ring] at hm
  simp at hp hm
  have e : c=0 ∧ A=0 ∧ B=0 ∧ C=0 := ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  have h := ident (π/4)
  rw [show 2*(π/4)=π/2 by ring] at h
  exact ⟨rfl,rfl,rfl,rfl,by simpa using h⟩

def q (A B C D e : ℝ) (y : Space) := A*‖y‖^2+B*y 0+C*y 1+D*y 2+e

private theorem transform (p : AnalyticLinkStereography.Four) (hp : quad p=1) (nz : p.2.2.1 ≠ 1)
    (A B C D e : ℝ) :
    (1-p.2.2.1)*q A B C D e (project p) =
      (A+e)+B*p.1+C*p.2.1+(A-e)*p.2.2.1+D*p.2.2.2 := by
  rw [q,norm_project p hp nz]
  dsimp [project,vec]
  field_simp [sub_ne_zero.mpr nz.symm]
  ring

theorem identity (i : Bool) {A B C D e : ℝ} (ident : ∀ u, q A B C D e (curve i u)=0) :
    A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ e=0 := by
  have za:=axes.1.ne'
  have zb:=axes.2.1.ne'
  cases i
  · have eq (u : ℝ) := transform (Y u) (unit_rear u) (by linarith [(XY_off_pole u).2]) A B C D e
    have h := harmonics (c:=A+e) (A:=a/4*(B+3*C)) (B:=a/4*(C-3*B))
      (C:=b/2*(-4*(A-e)+3*D)) (D:=b/2*(-3*(A-e)-4*D)) (by
        intro u
        have hu := ident u
        change q A B C D e (project (Y u))=0 at hu
        have h := eq u
        rw [hu,mul_zero] at h
        dsimp [Y] at h
        linear_combination -h)
    obtain ⟨z,z1,z2,z3,z4⟩ := h
    rcases mul_eq_zero.mp z1 with k|k <;> first | exact False.elim ((div_ne_zero za (by norm_num)) k) | skip
    rcases mul_eq_zero.mp z2 with l|l <;> first | exact False.elim ((div_ne_zero za (by norm_num)) l) | skip
    rcases mul_eq_zero.mp z3 with m|m <;> first | exact False.elim ((div_ne_zero zb (by norm_num)) m) | skip
    rcases mul_eq_zero.mp z4 with o|o <;> first | exact False.elim ((div_ne_zero zb (by norm_num)) o) | skip
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · have h := harmonics (c:=A+e) (A:=B*a) (B:=C*a) (C:=(A-e)*b) (D:=D*b) (by
        intro u
        have hu := ident u
        change q A B C D e (project (X u))=0 at hu
        have h := transform (X u) (unit_front u) (by linarith [(XY_off_pole u).1]) A B C D e
        rw [hu,mul_zero] at h
        dsimp [X] at h
        linear_combination -h)
    obtain ⟨z,z1,z2,z3,z4⟩ := h
    have b0 := (mul_eq_zero.mp z1).resolve_right za
    have c0 := (mul_eq_zero.mp z2).resolve_right za
    have ae := (mul_eq_zero.mp z3).resolve_right zb
    exact ⟨by linarith,b0,c0,(mul_eq_zero.mp z4).resolve_right zb,by linarith⟩

open scoped InnerProductSpace

private theorem coord_inner (v y : Space) : ⟪v,y⟫_ℝ = v 0*y 0+v 1*y 1+v 2*y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

theorem nonplanar (i : Bool) (v : Space) (nv : v≠0) (c : ℝ) : ∃ t, ⟪v,curve i t⟫_ℝ≠c := by
  by_contra! ident
  obtain ⟨_,h0,h1,h2,_⟩ := identity i (A:=0) (B:=v 0) (C:=v 1) (D:=v 2) (e:= -c) (by
    intro t
    have h := ident t
    rw [coord_inner] at h
    dsimp [q]
    linarith)
  apply nv
  ext j
  fin_cases j <;> assumption

theorem nonspherical (i : Bool) (v : Space) (r : ℝ) : ∃ t, curve i t ∉ sphere v r := by
  by_contra! ident
  have one := (identity i (A:=1) (B:= -2*v 0) (C:= -2*v 1) (D:= -2*v 2) (e:=‖v‖^2-r^2) (by
    intro t
    have h := congrArg (fun z : ℝ => z^2) (mem_sphere.mp (ident t))
    change dist (curve i t) v ^ 2 = r^2 at h
    rw [dist_eq_norm,norm_sub_sq_real,coord_inner] at h
    dsimp [q]
    linear_combination h)).1
  norm_num at one

end Crossings.AnalyticLinkSections
