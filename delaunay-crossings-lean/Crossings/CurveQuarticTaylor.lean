-- Used in fourth-order contact on a connected analytic curve.
import Crossings.CircleGeometry
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace Crossings.CurveQuarticTaylor
open Set Filter Metric Topology
open scoped ContDiff

def spatialJet (j : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := iteratedDeriv j (fun v => F (p.1,v)) p.2

theorem spatialJet_smooth {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : ContDiffAt ℝ ∞ F p) (j : ℕ) :
    ContDiffAt ℝ ∞ (spatialJet j F) p := by
  induction j with
  | zero =>
    convert hF using 1
    funext q
    simp [spatialJet]
  | succ j ih =>
    have lift : ContDiffAt ℝ ∞ (Function.uncurry (fun q : ℝ × ℝ => fun v : ℝ => spatialJet j F (q.1,v))) (p,p.2) :=
      ih.comp (p,p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have d := (lift.fderiv (g:=Prod.snd) contDiffAt_snd (by simp : ∞+1≤(∞:ℕ∞ω))).clm_apply
      (contDiffAt_const (c:=(1:ℝ)))
    convert d using 1
    funext q
    rw [spatialJet,iteratedDeriv_succ]
    rfl

private theorem iterated_twice (i j : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv i (iteratedDeriv j f)=iteratedDeriv (i+j) f := by
  rw [iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,Function.iterate_add_apply]

private theorem leading {U : Set ℝ} (ho : IsOpen U) (hc : Convex ℝ U)
    {t u : ℝ} (ht : t∈U) (hu : u∈U) (ne : t≠u) {f : ℝ → ℝ} (k : ℕ)
    (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ i≤k, iteratedDeriv i f t=0) :
    ∃ w∈uIoo t u, f u/(u-t)^(k+1) = iteratedDeriv (k+1) f w / (k+1).factorial := by
  have su : uIcc t u⊆U := hc.ordConnected.uIcc_subset ht hu
  obtain ⟨w,hw,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=k) ne
    ((hf.mono su).of_le (by simp))
  have zero : taylorWithinEval f k (uIcc t u) t u=0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne)
      ((hf.contDiffAt (ho.mem_nhds ht)).of_le (by simp)) left_mem_uIcc,
      hz i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),smul_zero]
  rw [zero,sub_zero] at eq
  refine ⟨w,hw,?_⟩
  rw [eq]
  field_simp [sub_ne_zero.mpr ne.symm]

structure Contact (F a : ℝ×ℝ → ℝ) (T U : Set ℝ) : Prop where
  op : IsOpen U
  cv : Convex ℝ U
  sub : T ⊆ U
  smooth : ∀ t∈T, ∀ u∈U, ContDiffAt ℝ ∞ F (t,u)
  coeff : ∀ t∈T, ContinuousAt (fun u => a (t,u)) t
  factor : ∀ t∈T, ∀ᶠ u in 𝓝 t, F (t,u)=a (t,u)*(u-t)^4

def normalized (j : ℕ) (F a : ℝ×ℝ → ℝ) (p : ℝ×ℝ) : ℝ :=
  if p.2=p.1 then 24*a (p.1,p.1)/(4-j).factorial
  else spatialJet j F p / (p.2-p.1)^(4-j)

variable {F a : ℝ×ℝ → ℝ} {T U : Set ℝ}

private theorem sliceSmooth (h : Contact F a T U) {t : ℝ} (ht : t∈T) (j : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv j (fun v => F (t,v))) U := by
  intro u hu
  exact ((spatialJet_smooth (h.smooth t ht u hu) j).comp u
    (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

theorem intermediate (h : Contact F a T U) (j : ℕ) (hj : j<4) {t u : ℝ} (ht : t∈T) (hu : u∈U) :
    ∃ w∈uIcc t u, normalized j F a (t,u)=spatialJet 4 F (t,w)/(4-j).factorial := by
  let g := fun v => F (t,v)
  have sg : ContDiffOn ℝ ∞ g U := by simpa [g] using sliceSmooth h ht 0
  obtain ⟨zero,top⟩ := CircleGeometry.exact_contact_derivatives h.op h.cv (h.sub ht)
    (k:=4) (sg.of_le (by simp)) (h.coeff t ht) (h.factor t ht)
  have top' : spatialJet 4 F (t,t) = 24*a (t,t) := by
    change iteratedDeriv 4 g t = _
    simpa [Nat.factorial] using top
  by_cases eq : t=u
  · subst u
    exact ⟨t,left_mem_uIcc,by simp [normalized,top']⟩
  · let k := 3-j
    have kj : k+1+j=4 := by dsimp [k]; omega
    have kd : k+1=4-j := by dsimp [k]; omega
    obtain ⟨w,hw,val⟩ := leading h.op h.cv (h.sub ht) hu eq k (sliceSmooth h ht j)
      (fun i hi => by rw [iterated_twice]; exact zero _ (by omega))
    rw [iterated_twice,kj,kd] at val
    exact ⟨w,Ioo_subset_Icc_self hw,by simpa [normalized,Ne.symm eq,spatialJet] using val⟩

theorem continuous_normalized (h : Contact F a T U) (j : ℕ) (hj : j<4) :
    ContinuousOn (normalized j F a) (T ×ˢ U) := by
  rintro ⟨t,u⟩ ⟨ht,hu⟩
  by_cases same : u=t
  · subst u
    obtain ⟨v,hv,base⟩ := intermediate h j hj ht (h.sub ht)
    have ev : v=t := by simpa using hv
    subst v
    have cj := ((spatialJet_smooth (h.smooth t ht t (h.sub ht)) 4).continuousAt).div_const
      ((4-j).factorial:ℝ)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,close⟩ := Metric.continuousAt_iff.mp cj ε hε
    refine ⟨δ,hδ,?_⟩
    rintro ⟨z,y⟩ ⟨hz,hy⟩ d
    obtain ⟨w,hw,eq⟩ := intermediate h j hj hz hy
    rw [eq,base]
    have hh := max_lt_iff.mp d
    have wb : w∈ball t δ := (convex_ball t δ).ordConnected.uIcc_subset hh.1 hh.2 hw
    exact close (max_lt_iff.mpr ⟨hh.1,wb⟩)
  · have c := ((spatialJet_smooth (h.smooth t ht u hu) j).continuousAt).div
      ((continuousAt_snd.sub continuousAt_fst).pow (4-j)) (pow_ne_zero _ (sub_ne_zero.mpr same))
    apply (c.congr_of_eventuallyEq ?_).continuousWithinAt
    have near : ∀ᶠ q : ℝ×ℝ in 𝓝 (t,u), q.2≠q.1 :=
      (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds (x:=(t,u)) same
    exact near.mono fun q hq => by simp [normalized,hq]

theorem uniform_normalized (h : Contact F a T U) {K : Set ℝ} (compact : IsCompact K)
    (incl : K⊆T) (j : ℕ) (hj : j<4) {ε : ℝ} (eps : 0<ε) :
    ∃ r>0, ∀ t∈K, ∀ u, dist u t<r →
      dist (normalized j F a (t,u)) (24*a (t,t)/(4-j).factorial)<ε := by
  obtain ⟨δ,hδ,small⟩ := compact.exists_cthickening_subset_open h.op (incl.trans h.sub)
  have hcmp : IsCompact (K ×ˢ cthickening δ K) := compact.prod compact.cthickening
  obtain ⟨b,hb,close⟩ := Metric.uniformContinuousOn_iff.mp (hcmp.uniformContinuousOn_of_continuous
    ((continuous_normalized h j hj).mono (Set.prod_mono incl small))) ε eps
  refine ⟨min δ b,lt_min hδ hb,?_⟩
  intro t ht u d
  have uv : u∈cthickening δ K := closedBall_subset_cthickening ht δ (le_of_lt (lt_of_lt_of_le d (min_le_left ..)))
  have ds : dist (t,u) (t,t)<b := by simpa [Prod.dist_eq] using (lt_of_lt_of_le d (min_le_right ..))
  simpa [normalized] using close (t,u) ⟨ht,uv⟩ (t,t) ⟨ht,self_subset_cthickening _ ht⟩ ds

theorem uniform_quartic (h : Contact F a T U) {K : Set ℝ} (compact : IsCompact K) (incl : K ⊆ T)
    {ε : ℝ} (eps : 0<ε) : ∃ r>0, ∀ t∈K, ∀ u, u≠t → dist u t<r →
      dist (spatialJet 1 F (t,u)/(u-t)^3) (4*a (t,t))<ε ∧
      dist (spatialJet 2 F (t,u)/(u-t)^2) (12*a (t,t))<ε := by
  obtain ⟨p,hp,pclose⟩ := uniform_normalized h compact incl 1 (by decide) eps
  obtain ⟨q,hq,qclose⟩ := uniform_normalized h compact incl 2 (by decide) eps
  refine ⟨min p q,lt_min hp hq,?_⟩
  intro t ht u ne dist
  have eq₁ : 24*a (t,t)/(4-1 : ℕ).factorial = 4*a (t,t) := by norm_num [Nat.factorial]; ring
  have eq₂ : 24*a (t,t)/(4-2 : ℕ).factorial = 12*a (t,t) := by norm_num [Nat.factorial]; ring
  have P := pclose t ht u (dist.trans_le (min_le_left ..))
  have Q := qclose t ht u (dist.trans_le (min_le_right ..))
  rw [eq₁] at P
  rw [eq₂] at Q
  exact ⟨by simpa [normalized,ne] using P,by simpa [normalized,ne] using Q⟩

theorem first_swapped (h : Contact F a T U) {t : ℝ} (ht : t∈interior T) :
    ContinuousAt (fun p : ℝ×ℝ => normalized 1 F a p.swap) (t,t) ∧
      normalized 1 F a (t,t)=4*a (t,t) := by
  have H := (continuous_normalized h 1 (by decide)).continuousAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) (h.op.mem_nhds (h.sub (interior_subset ht))))
  refine ⟨H.comp_of_eq continuous_swap.continuousAt rfl,?_⟩
  norm_num [normalized,Nat.factorial]
  ring

theorem first_factor (h : Contact F a T U) {t u : ℝ} (ht : t∈T) :
    deriv (fun v => F (t,v)) u = normalized 1 F a (t,u)*(u-t)^3 := by
  by_cases eq : u=t
  · subst u
    have sg : ContDiffOn ℝ ∞ (fun v => F (t,v)) U := by simpa using sliceSmooth h ht 0
    have hz := (CircleGeometry.exact_contact_derivatives h.op h.cv (h.sub ht) (k:=4)
      (sg.of_le (by simp)) (h.coeff t ht) (h.factor t ht)).1 1 (by decide)
    simpa using hz
  · simp [normalized,eq,spatialJet,sub_ne_zero.mpr eq]

end Crossings.CurveQuarticTaylor
