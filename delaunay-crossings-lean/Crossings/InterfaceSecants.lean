-- The two half-charts of an ordinary secant with its continued endpoint spheres.
import Crossings.BaseEndpoints
import Crossings.InterfaceCoordinates

noncomputable section

namespace Crossings.InterfaceSecants

open Set Filter Crossings.Secant Crossings.BasePencil Crossings.BaseEndpoints
open Crossings.FiniteContacts Crossings.InterfaceCoordinates
open scoped Topology InnerProductSpace BigOperators

variable {δ r d : ℕ} {V : Set (Site d)}

def query (e : Charts δ r V) := secantMap (fun i u => (e i u : Site d))

def weights (z : Parameters δ r) : Fin (r+1) → ℝ :=
  Fin.lastCases (1-∑ i, z.2 i) z.2

theorem weight_sum (z : Parameters δ r) : ∑ i, weights z i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [weights]

theorem query_sum (e : Charts δ r V) (z : Parameters δ r) :
    query e z = ∑ i, weights z i • sites e z.1 i := by
  simpa [query,weights,sites] using secantMap_of_sum_one
    (fun i u => (e i u : Site d)) z.1 (weights z) (weight_sum z)

private theorem query_mem_hull (e : Charts δ r V) (z : Parameters δ r)
    (pos : ∀ i, 0 ≤ weights z i) {S : Set (Site d)} (sites_inside : ∀ i, sites e z.1 i ∈ S) :
    query e z ∈ convexHull ℝ S :=
  mem_convexHull_of_exists_fintype (weights z) (sites e z.1) pos (weight_sum z)
    sites_inside (query_sum e z).symm

private theorem normal_at_query (e : Charts δ r V) (z : Parameters δ r) (N : Site d)
    (hn : N ∈ (chordTangents (fun i u => (e i u : Site d)) z)ᗮ) :
    ⟪N,query e z⟫_ℝ = ⟪N,anchor e z.1⟫_ℝ := by
  let π := innerSL ℝ N
  let φ (i : Fin (r+1)) (u : Site δ) : Site d := e i u
  have eqn (i) : π (sites e z.1 i) = π (anchor e z.1) := by
    have hch : sites e z.1 i - anchor e z.1 ∈ chordTangents φ z := by
      rw [chordTangents_eq_at_base φ z (Fin.last r)]
      exact Submodule.subset_span (Or.inl ⟨i,rfl⟩)
    have h := (Submodule.mem_orthogonal _ _).mp hn _ hch
    change ⟪N,sites e z.1 i⟫_ℝ = ⟪N,anchor e z.1⟫_ℝ
    rwa [real_inner_comm,inner_sub_right,sub_eq_zero] at h
  change π (query e z) = _
  rw [query_sum,map_sum]
  simp_rw [map_smul,eqn]
  simp only [smul_eq_mul,← Finset.sum_mul,weight_sum,one_mul]
  rfl

def Represented (e : Charts δ r V) (c ν : Tuple δ r → Site d) (a : Tuple δ r → ℝ)
    (tip : Tuple δ r → Site d) (W : Set (Parameters δ r)) (bound : ℝ) (y : Site d) : Prop :=
  ∃ z ∈ W, ∃ μ : ℝ, 0 ≤ μ ∧ μ < bound ∧ μ < 1 ∧
    (∀ i, 0 < z.2 i) ∧ 0 < 1-∑ i, z.2 i ∧
    y = (1-μ) • query e z + μ • tip z.1 ∧
    let B := sphere (c z.1) (anchor e z.1) (ν z.1) (a z.1)
    Disjoint V (Metric.ball B.1 B.2) ∧
    ballContacts V B = insert (tip z.1) (range (sites e z.1)) ∧
    y ∈ convexHull ℝ (ballContacts V B)

private theorem represented_of_inverse {e : Charts δ r V} {z₀ : Parameters δ r}
    {c ν : Tuple δ r → Site d} {a : ℝ} {p : Site d} (E : Continued e z₀.1 c ν a p)
    {W : Set (Parameters δ r)} {bound : ℝ} {y : Site d} (z : Parameters δ r) (μ : ℝ)
    (hz : z ∈ W) (hμ : 0 ≤ μ) (hbound : μ < bound) (h1 : μ < 1)
    (hfirst : ∀ i, 0 < z.2 i) (hlast : 0 < 1-∑ i, z.2 i)
    (he : sideMap (query e) (fun w => E.site w.1) (z,μ) = y)
    (hv : let B := sphere (c z.1) (anchor e z.1) (ν z.1) (E.param z.1)
      Disjoint V (Metric.ball B.1 B.2) ∧
      ballContacts V B = insert (E.site z.1) (range (sites e z.1))) :
    Represented e c ν E.param E.site W bound y := by
  have ha := (sideMap_eq_affine (query e) (fun w : Parameters δ r => E.site w.1) (z,μ)).symm.trans he
  refine ⟨z,hz,μ,hμ,hbound,h1,hfirst,hlast,ha.symm,hv.1,hv.2,?_⟩
  rw [hv.2,← ha]
  let S := insert (E.site z.1) (range (sites e z.1))
  have hp : E.site z.1 ∈ convexHull ℝ S := subset_convexHull ℝ S (mem_insert _ _)
  have hq : query e z ∈ convexHull ℝ S := query_mem_hull e z
    (fun i => Fin.lastCases (by simpa [weights] using hlast.le)
      (fun j => by simpa [weights] using (hfirst j).le) i)
    (fun i => Or.inr ⟨i,rfl⟩)
  exact (convex_convexHull ℝ S) hq hp (by linarith) hμ (by ring)

theorem continued_secant_neighbourhood (e : Charts δ r V) (z₀ : Parameters δ r)
    (c ν : Tuple δ r → Site d) (N : Site d) {a b : ℝ} {pL pR : Site d}
    (L : Continued e z₀.1 c ν a pL) (R : Continued e z₀.1 c ν b pR)
    (hd : d = (r+1)*(δ+1))
    (rank : Module.finrank ℝ (chordTangents (fun i u => (e i u : Site d)) z₀) = d-1)
    (hn : N ∈ (chordTangents (fun i u => (e i u : Site d)) z₀)ᗮ)
    (hs : ∀ i, ContDiffAt ℝ 1 (fun u => (e i u : Site d)) (z₀.1 i))
    (first : ∀ i, 0 < z₀.2 i) (last : 0 < 1-∑ i, z₀.2 i)
    (neg : ⟪N,pL-anchor e z₀.1⟫_ℝ < 0) (pos : 0 < ⟪N,pR-anchor e z₀.1⟫_ℝ)
    {W : Set (Parameters δ r)} (hW : W ∈ 𝓝 z₀) {bound : ℝ} (hb : 0 < bound) :
    ∃ U : Set (Site d), IsOpen U ∧ query e z₀ ∈ U ∧ U ⊆ interior (convexHull ℝ V) ∧
      ∀ y ∈ U, Represented e c ν R.param R.site W bound y ∨
        Represented e c ν L.param L.site W bound y := by
  let φ (i : Fin (r+1)) (u : Site δ) : Site d := e i u
  let A := fderiv ℝ (query e) z₀
  have ran : A.range = chordTangents φ z₀ :=
    secant_fderiv_range φ z₀ hs (fun i => (first i).ne') last.ne'
  have dimD : Module.finrank ℝ (Parameters δ r) = d-1 := by
    rw [finrank_parameters, hd, Nat.mul_add,Nat.mul_one]
    omega
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ A.range + _ = _ at h
    rw [ran,rank,dimD] at h
    omega
  have dimE : Module.finrank ℝ (Site d) = Module.finrank ℝ (Parameters δ r) + 1 := by
    rw [dimD]
    have hpos : 0 < d := hd ▸ Nat.mul_pos (by omega) (by omega)
    simp [Site]
    omega
  have hN (u) : (innerSL ℝ N) (A u) = 0 := by
    change ⟪N,A u⟫_ℝ = 0
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hn _ (ran ▸ LinearMap.mem_range_self A.toLinearMap u)
  have nh := normal_at_query e z₀ N hn
  let tipR (z : Parameters δ r) := R.site z.1
  let tipL (z : Parameters δ r) := L.site z.1
  have hp : 0 < (innerSL ℝ N) (tipR z₀-query e z₀) := by
    change 0 < ⟪N,R.site z₀.1-query e z₀⟫_ℝ
    rw [R.site_at,inner_sub_right,nh]
    simpa only [inner_sub_right] using pos
  have hm : (innerSL ℝ N) (tipL z₀-query e z₀) < 0 := by
    change ⟪N,L.site z₀.1-query e z₀⟫_ℝ < 0
    rw [L.site_at,inner_sub_right,nh]
    simpa only [inner_sub_right] using neg
  obtain ⟨gp,gm,_,_,lp,lm,_,hinv⟩ := secant_coordinates (query e) tipR tipL z₀ (innerSL ℝ N)
    dimE (contDiffAt_secantMap hs) (R.site_smooth.comp z₀ contDiffAt_fst)
    (L.site_smooth.comp z₀ contDiffAt_fst) inj hN hp hm
  have hwt : ∀ᶠ z : Parameters δ r in 𝓝 z₀, (∀ i, 0 < z.2 i) ∧ 0 < 1-∑ i, z.2 i := by
    have hf : ∀ᶠ z : Parameters δ r in 𝓝 z₀, ∀ i, 0 < z.2 i := by
      apply Filter.eventually_all.mpr
      intro i
      exact continuousAt_const.eventually_lt (show ContinuousAt (fun z : Parameters δ r => z.2 i) z₀ by fun_prop) (first i)
    exact hf.and (continuousAt_const.eventually_lt (show ContinuousAt (fun z : Parameters δ r => 1-∑ i, z.2 i) z₀ by fun_prop) last)
  let Good (z : Parameters δ r) := z ∈ W ∧ (∀ i, 0 < z.2 i) ∧ 0 < 1-∑ i, z.2 i
  have gc : ∀ᶠ z in 𝓝 z₀, Good z := (show ∀ᶠ z in 𝓝 z₀, z ∈ W from hW).and hwt
  have weightOK (g : Site d → Parameters δ r × ℝ) (hg : Tendsto g (𝓝 (query e z₀)) (𝓝 (z₀,0))) :
      ∀ᶠ y in 𝓝 (query e z₀), Good (g y).1 ∧ (g y).2 < bound ∧ (g y).2 < 1 := by
    have hh : Tendsto (fun y => (g y).1) (𝓝 (query e z₀)) (𝓝 z₀) := continuous_fst.continuousAt.tendsto.comp hg
    have ht : Tendsto (fun y => (g y).2) (𝓝 (query e z₀)) (𝓝 (0:ℝ)) := continuous_snd.continuousAt.tendsto.comp hg
    exact (hh.eventually gc).and ((ht.eventually (gt_mem_nhds hb)).and (ht.eventually (gt_mem_nhds one_pos)))
  have lpT : Tendsto (fun y => (gp y).1.1) (𝓝 (query e z₀)) (𝓝 z₀.1) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp lp)
  have lmT : Tendsto (fun y => (gm y).1.1) (𝓝 (query e z₀)) (𝓝 z₀.1) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp lm)
  let S := {y | Represented e c ν R.param R.site W bound y ∨ Represented e c ν L.param L.site W bound y}
  have hS : S ∈ 𝓝 (query e z₀) := by
    filter_upwards [hinv,weightOK gp lp,weightOK gm lm,lpT.eventually R.valid,lmT.eventually L.valid] with y hy hr hl hvr hvl
    rcases le_or_gt 0 (gp y).2 with h | h
    · exact Or.inl (represented_of_inverse R _ _ hr.1.1 h hr.2.1 hr.2.2 hr.1.2.1 hr.1.2.2 hy.1 hvr)
    · have hh := le_of_not_gt (mt hy.2.2.1.mpr (not_lt_of_gt h))
      exact Or.inr (represented_of_inverse L _ _ hl.1.1 hh hl.2.1 hl.2.2 hl.1.2.1 hl.1.2.2 hy.2.1 hvl)
  obtain ⟨U,hU,ho,hq⟩ := mem_nhds_iff.mp hS
  have incl (a : Tuple δ r → ℝ) (tip : Tuple δ r → Site d) (y : Site d)
      (h : Represented e c ν a tip W bound y) : y ∈ convexHull ℝ V := by
    obtain ⟨z,_,μ,_,_,_,_,_,_,_,_,hy⟩ := h
    exact convexHull_mono (fun v hv => hv.1) hy
  refine ⟨U,ho,hq,interior_maximal ?_ ho,hU⟩
  exact fun y hy => (hU hy).elim (incl _ _ y) (incl _ _ y)

theorem ordinary_secant_open_sides (e : Charts δ r V) (z₀ : Parameters δ r)
    (C N : Site d) (hV : IsCompact V) (hd : d = (r+1)*(δ+1))
    (rank : Module.finrank ℝ (chordTangents (fun i u => (e i u : Site d)) z₀) = d-1)
    (hn : N ∈ (chordTangents (fun i u => (e i u : Site d)) z₀)ᗮ)
    (hs : ∀ i, ContDiffAt ℝ 2 (fun u => (e i u : Site d)) (z₀.1 i))
    (hsrc : ∀ i, z₀.1 i ∈ (e i).source)
    (first : ∀ i, 0 < z₀.2 i) (last : 0 < 1-∑ i, z₀.2 i)
    {a b : ℝ} (hab : a < b)
    (EL : Endpoint e z₀.1 (sphere C (anchor e z₀.1) N a))
    (ER : Endpoint e z₀.1 (sphere C (anchor e z₀.1) N b))
    (neg : ⟪N,(EL.extra EL.u:Site d)-anchor e z₀.1⟫_ℝ < 0)
    (pos : 0 < ⟪N,(ER.extra ER.u:Site d)-anchor e z₀.1⟫_ℝ) :
    ∃ c ν : Tuple δ r → Site d, c z₀.1 = C ∧ ν z₀.1 = N ∧
      ContDiffAt ℝ 1 c z₀.1 ∧ ContDiffAt ℝ 1 ν z₀.1 ∧
      ∃ (L : Continued e z₀.1 c ν a (EL.extra EL.u))
        (R : Continued e z₀.1 c ν b (ER.extra ER.u)),
        (∀ᶠ x in 𝓝 z₀.1, L.param x < R.param x ∧
          {t | let B := sphere (c x) (anchor e x) (ν x) t; Disjoint V (Metric.ball B.1 B.2)} =
            Icc (L.param x) (R.param x)) ∧
        ∀ W ∈ 𝓝 z₀, ∀ bound > (0:ℝ), ∃ U : Set (Site d), IsOpen U ∧ query e z₀ ∈ U ∧
          U ⊆ interior (convexHull ℝ V) ∧ ∀ y ∈ U,
          Represented e c ν R.param R.site W bound y ∨ Represented e c ν L.param L.site W bound y := by
  obtain ⟨c,ν,hc,hn₀,hcs,hns,L,R,hinterval⟩ :=
    secant_endpoint_interval e z₀ C N hV hd rank hn hs hsrc a b hab EL ER neg pos
  refine ⟨c,ν,hc,hn₀,hcs,hns,L,R,hinterval,?_⟩
  intro W hW bound hb
  exact continued_secant_neighbourhood e z₀ c ν N L R hd rank hn
    (fun i => (hs i).of_le (show 1 ≤ (2 : WithTop ℕ∞) by norm_num)) first last neg pos hW hb

end Crossings.InterfaceSecants
