-- Physical coordinates for gluing the three helical contacts along a polar graph.
import Crossings.HelicalAngularCharts
import Crossings.SmoothAngularGraph
import Crossings.SmoothPolarGluing

noncomputable section
namespace Crossings.SmoothHelixAssembly
open Real Set Function Filter CircleGeometry AnalyticLinkStereography
open scoped Topology ContDiff

abbrev Plane := ℝ × ℝ
def pole (i : Fin 3) : Plane := ![((1:ℝ),0),(0,1),(0,-1)] i
def dir (t : ℝ) : Plane := (cos t,sin t)

def world (p : Space) : Space :=
  vec (p 0-1) ((p 1+p 2)/√2) ((p 1-p 2)/√2)

def bodyPoint (q : Plane) (R m : ℝ) : Space :=
  let a := R/√(1+m^2)
  world (vec (a*q.1) (a*q.2) (a*m))

theorem dir_smooth : ContDiff ℝ ∞ dir := contDiff_cos.prodMk contDiff_sin

theorem dir_periodic : Periodic dir (2*π) := by intro t; simp [dir]

theorem dir_unit (t : ℝ) : (dir t).1^2+(dir t).2^2=1 := by
  simp [dir]

private theorem coords (i : Fin 3) : ContDiff ℝ ∞ (fun p : Space => p i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff

def unworld (p : Space) : Space :=
  vec (p 0+1) ((p 1+p 2)/√2) ((p 1-p 2)/√2)

theorem smooth_world : ContDiff ℝ ∞ world := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;> simp [world,vec] <;> fun_prop

theorem smooth_unworld : ContDiff ℝ ∞ unworld := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;> simp [unworld,vec] <;> fun_prop

theorem unworld_world (p : Space) : unworld (world p)=p := by
  have hs := sq_sqrt (show 0≤(2:ℝ) by norm_num)
  have hn : √(2:ℝ)≠0 := by positivity
  ext i
  fin_cases i <;> simp [unworld,world,vec] <;> field_simp <;> rw [hs] <;> ring

theorem world_injective : Injective world :=
  (show LeftInverse unworld world from unworld_world).injective

theorem physical_power {q : Plane} (hq : q.1^2+q.2^2=1) (R m : ℝ) :
    HelicalContact.power 0 (bodyPoint q R m)=R^2-4 := by
  have h : 0<1+m^2 := by positivity
  have hs := sq_sqrt (show 0≤(2:ℝ) by norm_num)
  have hd := sq_sqrt h.le
  have hn : √(2:ℝ)≠0 := by positivity
  have he := (sqrt_pos.mpr h).ne'
  simp only [HelicalContact.power,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  simp [bodyPoint,world,vec,HelicalContact.center,HelicalContact.screw]
  field_simp
  ring_nf at *
  simp [hs,hd] at *
  nlinarith [hq]

end Crossings.SmoothHelixAssembly
