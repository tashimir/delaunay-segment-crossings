-- The powers of the physical supporting spheres on the three marked phase intervals.
import Crossings.AnalyticLinkContactOrders
import Crossings.AnalyticLinkCircles

noncomputable section
namespace Crossings.AnalyticLinkContactFamily
open Set Metric Real AnalyticLinkHeights AnalyticLinkProjection AnalyticLinkContactOrders AnalyticLinkCircles
open scoped Topology
def rectangle : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (-(1/10:ℝ)) (11/10)
def coefficients (q : ℝ × ℝ) : Fin 3 → ℝ :=
  ![weight q.1 (beta q.2)*frontCoeff (q.2-q.1),
    weight q.1 (rho q.2)*plusCoeff (q.2-q.1),
    weight q.1 (rho (q.2+phase))*minusCoeff (q.2-q.1)]

theorem powers_on_arcs {t u : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ballPower t (beta u)=coefficients (t,u) 0*(u-t)^4 ∧
    ballPower t (rho u)=coefficients (t,u) 1*(u-t)^2 ∧
    ballPower t (rho (u+phase))=coefficients (t,u) 2*(u-t)^2 := by
  obtain ⟨f,p,m⟩ := factors t u
  rw [front_height] at f
  rw [rear_height] at p m
  rw [(powers ht u).1,(powers ht u).2,(powers ht (u+phase)).2,f,p,m]
  dsimp [coefficients]
  constructor
  · ring
  constructor <;> ring

theorem positive {q : ℝ × ℝ} (hq : q∈rectangle) (i : Fin 3) : 0<coefficients q i := by
  obtain ⟨f,p,m⟩ := full_interval q.1 q.2 hq.1 hq.2
  fin_cases i
  · exact mul_pos (weight_positive _ hq.1) f
  · exact mul_pos (weight_positive _ hq.1) p
  · exact mul_pos (weight_positive _ hq.1) m

private theorem continuous_row (s : ℝ → CircleGeometry.Space) (cs : Continuous s)
    (g : ℝ → ℝ) (cg : Continuous g) :
    ContinuousOn (fun y : ℝ × ℝ => weight y.1 (s y.2)*g (y.2-y.1)) rectangle := by
  rintro ⟨t,u⟩ htu
  let F : ℝ × ℝ → ℝ × CircleGeometry.Space := fun y => (y.1,s y.2)
  have cF : Continuous F := continuous_fst.prodMk (cs.comp continuous_snd)
  have a : ContinuousAt (fun y : ℝ × ℝ => weight y.1 (s y.2)) (t,u) :=
    (continuousAt_weight t htu.1 (s u)).comp_of_eq (f:=F) cF.continuousAt rfl
  have cd : Continuous (fun y : ℝ × ℝ => y.2-y.1) := continuous_snd.sub continuous_fst
  exact (a.mul (cg.comp cd).continuousAt).continuousWithinAt

theorem continuous_coeff (i : Fin 3) : ContinuousOn (fun q => coefficients q i) rectangle := by
  have f := continuous_coefficients
  fin_cases i
  · exact continuous_row beta continuous_beta frontCoeff f.1
  · exact continuous_row rho continuous_rho plusCoeff f.2.1
  · exact continuous_row (fun u => rho (u+phase)) (continuous_rho.comp (continuous_id.add continuous_const))
      minusCoeff f.2.2

theorem uniform (i : Fin 3) : ∃ l>0, ∃ L : ℝ, ∀ q∈rectangle, l≤coefficients q i ∧ coefficients q i≤L := by
  have compact : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  have nonempty : rectangle.Nonempty := ⟨(0,0),by constructor <;> constructor <;> norm_num⟩
  obtain ⟨x,hx,lo⟩ := compact.exists_isMinOn nonempty (continuous_coeff i)
  obtain ⟨y,_,hi⟩ := compact.exists_isMaxOn nonempty (continuous_coeff i)
  exact ⟨_,positive hx i,_,fun q hq => ⟨lo hq,hi hq⟩⟩

end Crossings.AnalyticLinkContactFamily
