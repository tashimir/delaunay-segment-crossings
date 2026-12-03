-- An affine section of the unit three-sphere with pole on the positive side gives the exterior of an explicit sphere after stereographic projection.
import Crossings.HelicalContact

noncomputable section
namespace Crossings.AnalyticLinkStereography

open Set Real Metric CircleGeometry
open scoped Topology

abbrev Four := ℝ × ℝ × ℝ × ℝ

def quad (p : Four) := p.1^2 + p.2.1^2 + p.2.2.1^2 + p.2.2.2^2
def vec (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
def project (p : Four) : Space := vec (p.1/(1-p.2.2.1)) (p.2.1/(1-p.2.2.1)) (p.2.2.2/(1-p.2.2.1))
def inverse (y : Space) : Four :=
  (2*y 0/(1+‖y‖^2),2*y 1/(1+‖y‖^2),(‖y‖^2-1)/(1+‖y‖^2),2*y 2/(1+‖y‖^2))
def affine (h : ℝ) (l p : Four) : ℝ := h+l.1*p.1+l.2.1*p.2.1+l.2.2.1*p.2.2.1+l.2.2.2*p.2.2.2
def poleValue (h : ℝ) (l : Four) := h+l.2.2.1
def center (h : ℝ) (l : Four) : Space :=
  vec (-l.1/poleValue h l) (-l.2.1/poleValue h l) (-l.2.2.2/poleValue h l)
def radius (h : ℝ) (l : Four) : ℝ := √(quad l-h^2)/poleValue h l

theorem norm_vec (x y z : ℝ) : ‖vec x y z‖^2=x^2+y^2+z^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rfl

theorem norm_three (y : Space) : ‖y‖^2=(y 0)^2+(y 1)^2+(y 2)^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]

theorem off_pole {p : Four} (unit : quad p=1) (xy : 0<p.1^2+p.2.1^2) : 0<1-p.2.2.1 := by
  dsimp [quad] at unit
  nlinarith [sq_nonneg p.2.2.2,sq_nonneg (p.2.2.1-1)]

theorem norm_project (p : Four) (unit : quad p=1) (op : p.2.2.1≠1) :
    ‖project p‖^2=(1+p.2.2.1)/(1-p.2.2.1) := by
  have nz : (1:ℝ)-p.2.2.1≠0 := sub_ne_zero.mpr op.symm
  rw [project,norm_vec]
  field_simp [nz]
  unfold quad at unit
  linear_combination unit

theorem factor_project (p : Four) (unit : quad p=1) (op : p.2.2.1≠1) :
    1+‖project p‖^2=2/(1-p.2.2.1) := by
  rw [norm_project p unit op]
  field_simp [sub_ne_zero.mpr op.symm]
  ring

theorem inverse_project (p : Four) (unit : quad p=1) (op : p.2.2.1≠1) :
    inverse (project p)=p := by
  have nz : (1:ℝ)-p.2.2.1≠0 := sub_ne_zero.mpr op.symm
  unfold inverse
  rw [factor_project p unit op,norm_project p unit op]
  ext <;> (dsimp [project,vec]; field_simp [nz] <;> ring)

theorem inverse_power (h : ℝ) (l : Four) (y : Space)
    (pole : 0<poleValue h l) (range : 0<quad l-h^2) :
    ‖y-center h l‖^2-(radius h l)^2=(1+‖y‖^2)/(poleValue h l)*affine h l (inverse y) := by
  have nr : 0 < 1+‖y‖^2 := by positivity
  let m := poleValue h l
  have hm : m≠0 := pole.ne'
  have hrad : (radius h l)^2=(quad l-h^2)/m^2 := by
    rw [radius,div_pow,Real.sq_sqrt range.le]
  have cn : ‖y-center h l‖^2=(y 0+l.1/m)^2+(y 1+l.2.1/m)^2+(y 2+l.2.2.2/m)^2 := by
    rw [norm_three]
    change (y 0-(-l.1/m))^2+(y 1-(-l.2.1/m))^2+(y 2-(-l.2.2.2/m))^2=_
    simp only [neg_div,sub_neg_eq_add]
  rw [cn,hrad]
  change _=(1+‖y‖^2)/m*affine h l (inverse y)
  have aff : (1+‖y‖^2)*affine h l (inverse y)=
      h*(1+‖y‖^2)+2*l.1*y 0+2*l.2.1*y 1+l.2.2.1*(‖y‖^2-1)+2*l.2.2.2*y 2 := by
    unfold affine inverse
    dsimp only
    field_simp [nr.ne']
  rw [div_mul_eq_mul_div,aff]
  rw [norm_three]
  dsimp [quad]
  field_simp [hm]
  dsimp [m,poleValue]
  ring

theorem physical_power (h : ℝ) (l : Four) (p : Four) (unit : quad p=1)
    (op : p.2.2.1≠1) (pole : 0<poleValue h l) (range : 0<quad l-h^2) :
    ‖project p-center h l‖^2-(radius h l)^2=
      (1+‖project p‖^2)/(poleValue h l)*affine h l p := by
  rw [inverse_power h l _ pole range,inverse_project p unit op]

theorem analyticAt_project {p : Four} (nz : 1-p.2.2.1≠0) : AnalyticAt ℝ project p := by
  let K := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let P (q : Four) : Fin 3 → ℝ := ![q.1/(1-q.2.2.1),q.2.1/(1-q.2.2.1),q.2.2.2/(1-q.2.2.1)]
  change AnalyticAt ℝ (K ∘ P) p
  apply (K.toContinuousLinearMap.analyticAt (P p)).comp
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_fst.div (analyticAt_const.sub (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))) nz
  · exact (analyticAt_fst.comp analyticAt_snd).div (analyticAt_const.sub (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))) nz
  · exact (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)).div (analyticAt_const.sub (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))) nz

end Crossings.AnalyticLinkStereography
