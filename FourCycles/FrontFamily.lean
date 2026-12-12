module

public import FourCycles.Front

@[expose] public section

/-!
# Analytic propagation from a positive terminal energy

Integrate the energy equation backward from the prescribed seam,
using distance and energy as the autonomous state. Positivity
keeps the square root analytic along the full reference interval.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.Shooting.Front
variable {a : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {s l W : ℝ} (v : Front a (g s) l W)

def ODE (a : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (q : ℝ × Plane) : Plane :=
  (-1,-(a q.2.1 * speed q.2.2 + g q.1 q.2.1))

theorem analytic (hs : Smooth a g s l) {p : Plane} (hx : p.1 ∈ Icc 0 l) (hp : 0 < p.2) :
    AnalyticAt ℝ (ODE a g) (s,p) := by
  obtain ⟨ha,hb⟩ := hs _ hx
  have hv : ContDiffAt ℝ ω (fun q : ℝ × Plane => speed q.2.2) (s,p) :=
    (contDiffAt_const.mul contDiffAt_snd.snd).sqrt (mul_pos zero_lt_two hp).ne'
  have h₁ := ha.comp (s,p) (f := fun q : ℝ × Plane => q.2.1) contDiffAt_snd.fst
  have h₂ := hb.comp (s,p) (f := fun q : ℝ × Plane => (q.1,q.2.1)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have h : ContDiffAt ℝ ω (ODE a g) (s,p) := contDiffAt_const.prodMk (((h₁.mul hv).add h₂).neg)
  exact h.analyticAt

private theorem back {x : ℝ} (hx : x ∈ Icc 0 l) : l-x ∈ Icc 0 l :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self l hx.1⟩

theorem path (hl : 0 < l) (hs : Smooth a g s l) :
    ∃ z : ℝ → Plane, (∀ t ∈ Icc 0 l, z t = (l-t,v.u (l-t))) ∧
      ∀ t ∈ Icc 0 l, GermFlow.Solution (ODE a g) s z t := by
  let x := fun t : ℝ => l-t
  let f := fun t => (x t,v.u (x t))
  let b := fun t => ODE a g (s,f t)
  have hx : Continuous x := continuous_const.sub continuous_id
  have hc : ContinuousOn f (Icc 0 l) := hx.continuousOn.prodMk
    (v.c.comp hx.continuousOn (fun _ ht => back ht))
  have hb (t : ℝ) (ht : t ∈ Icc 0 l) : AnalyticAt ℝ (ODE a g) (s,f t) :=
    analytic hs (back ht) (v.pos _ (back ht))
  have hh : ContinuousOn b (Icc 0 l) :=
    fun t ht => (hb t ht).continuousAt.comp_continuousWithinAt (f := fun t => (s,f t)) (continuousWithinAt_const.prodMk (hc _ ht))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 l) : HasDerivAt f (b t) t := by
    have hi : x t ∈ Ioo 0 l := ⟨sub_pos.mpr ht.2,sub_lt_self l ht.1⟩
    have he : HasDerivAt x (-1) t := (hasDerivAt_id' t).const_sub l
    exact he.prodMk (((v.rate _ hi).comp t he).congr_deriv (mul_neg_one _))
  obtain ⟨z,hz,he⟩ := extend_motion hl hc hh hd
  refine ⟨z,fun _ ht => hz ht,fun t ht => ⟨?_,?_⟩⟩
  · rw [hz ht]; exact he _ ht
  rw [hz ht]; exact hb _ ht

structure Trace (v : Front a (g s) l W) where
  k : Force.Phase → ℝ
  last : ∀ᶠ p in 𝓝 (s,W), k (p,l) = p.2
  ref : ∀ x ∈ Icc 0 l, k ((s,W),x) = v.u x
  smooth : ∀ x ∈ Icc 0 l, ContDiffAt ℝ ω k ((s,W),x)
  ode : ∀ x ∈ Icc 0 l, ∀ᶠ q in 𝓝 ((s,W),x),
    HasDerivAt (fun y => k (q.1,y)) (a q.2*speed (k q)+g q.1.1 q.2) q.2

theorem trace (hl : 0 < l) (hs : Smooth a g s l) : Nonempty (Trace v) := by
  obtain ⟨z,hz,hsol⟩ := v.path hl hs
  obtain ⟨f,U,hU,δ,hδ,he,hf⟩ := GermFlow.analytic_along s hl.le hsol
  let p := fun q : Plane => (q.1,(l,q.2))
  let k := fun q : Force.Phase => (f (p q.1,l-q.2)).2
  have hp : p (s,W) = (s,z 0) := by rw [hz _ (left_mem_Icc.mpr hl.le),sub_zero,v.last]
  rw [←hp] at hU he
  have hc : ContinuousAt p (s,W) := by unfold p; fun_prop
  have hi := hc.preimage_mem_nhds hU
  have ht : Icc 0 l ⊆ Ioo (-δ) (l+δ) := fun _ hx =>
    ⟨(neg_neg_of_pos hδ).trans_le hx.1,hx.2.trans_lt (lt_add_of_pos_right l hδ)⟩
  have hfirst (q : Plane) (hq : p q ∈ U) (t : ℝ) (h : t ∈ Ioo (-δ) (l+δ)) : (f (p q,t)).1 = l-t := by
    have hd (u : ℝ) (hu : u ∈ Ioo (-δ) (l+δ)) : HasDerivAt (fun t => (f (p q,t)).1+t) 0 u := by
      have hu' : HasDerivAt (fun t => (f (p q,t)).1) (-1) u := ((hf _ hq).2 _ hu).2.1.fst
      exact (hu'.add (hasDerivAt_id' u)).congr_deriv (neg_add_cancel 1)
    have hh := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) h (ht (left_mem_Icc.mpr hl.le))
    change (f (p q,t)).1+t = (f (p q,0)).1 + 0 at hh
    rw [(hf _ hq).1,add_zero] at hh
    exact eq_sub_of_add_eq hh
  refine ⟨⟨k,?_,?_,?_,?_⟩⟩
  · filter_upwards [hi] with q hq
    change (f (p q,l-l)).2=q.2
    rw [sub_self,(hf _ hq).1]
  · intro x hx
    change (f (p (s,W),l-x)).2 = _
    rw [he _ (back hx),hz _ (back hx),sub_sub_cancel]
  · intro x hx
    have hy : ContDiffAt ℝ ω (fun q : Force.Phase => (p q.1,l-q.2)) ((s,W),x) := by unfold p;fun_prop
    exact ((((hf _ (mem_of_mem_nhds hU)).2 _ (ht (back hx))).1.contDiffAt (n := ω)).comp ((s,W),x) hy).snd
  intro x hx
  have hcl : ContinuousAt (fun q : Force.Phase => l-q.2) ((s,W),x) := by fun_prop
  filter_upwards [continuousAt_fst.eventually hi,hcl.eventually (isOpen_Ioo.mem_nhds (ht (back hx)))]
    with q hq ht
  have hd := ((hf _ hq).2 _ ht).2.1.snd
  change HasDerivAt (fun t => (f (p q.1,t)).2)
    (-(a (f (p q.1,l-q.2)).1 * speed (f (p q.1,l-q.2)).2 + g q.1.1 (f (p q.1,l-q.2)).1)) (l-q.2) at hd
  rw [hfirst _ hq _ ht,sub_sub_cancel] at hd
  exact (hd.comp q.2 ((hasDerivAt_id' q.2).const_sub l)).congr_deriv (by simp [k])

namespace Trace
variable {v} (u : Trace v)

theorem fronts : ∀ᶠ p in 𝓝 (s,W), ∃ w : Front a (g p.1) l p.2, w.u = fun x => u.k (p,x) := by
  have hv : ∀ᶠ p in 𝓝 (s,W), ∀ x ∈ Icc 0 l,
      0 < u.k (p,x) ∧ HasDerivAt (fun y => u.k (p,y)) (a x*speed (u.k (p,x))+g p.1 x) x := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have hpos : 0 < u.k ((s,W),x) := by rw [u.ref _ hx];exact v.pos _ hx
    exact ((u.smooth _ hx).continuousAt.eventually_const_lt hpos).and (u.ode _ hx)
  filter_upwards [hv,u.last] with q hq h
  exact ⟨⟨fun x => u.k (q,x),h,fun _ hx => (hq _ hx).2.continuousAt.continuousWithinAt,
    fun _ hx => (hq _ hx).1,fun _ hx => (hq _ (Ioo_subset_Icc_self hx)).2⟩,rfl⟩

theorem agrees (hl : 0 ≤ l) (hs : Smooth a g s l) :
    (fun q : Plane => Shooting.start a (g q.1) l q.2) =ᶠ[𝓝 (s,W)] fun q => u.k (q,0) := by
  filter_upwards [u.fronts] with q hq
  obtain ⟨z,hz⟩ := hq
  rw [z.start hl (fun _ hx => (hs _ hx).1.continuousAt.continuousWithinAt),hz]

end Trace

include v in
theorem smooth (hl : 0 < l) (hs : Smooth a g s l) :
    ContDiffAt ℝ ω (fun q : Plane => Shooting.start a (g q.1) l q.2) (s,W) ∧
    ∀ᶠ q in 𝓝 (s,W), Nonempty (Front a (g q.1) l q.2) := by
  obtain ⟨u⟩ := v.trace hl hs
  have hi : ContDiffAt ℝ ω (fun q : Plane => (q,(0:ℝ))) (s,W) := by fun_prop
  have h := (u.smooth _ (left_mem_Icc.mpr hl.le)).comp (s,W) hi
  exact ⟨h.congr_of_eventuallyEq (u.agrees hl.le hs),u.fronts.mono fun _ hx => ⟨hx.choose⟩⟩

namespace Trace
variable {v} (u : Trace v) {x : ℝ}
open Response

def energy (q : Plane) := u.k ((s,q.1),q.2)
def vary (q : Plane) := u.k ((q.1,W),q.2)
def J (x : ℝ) := D u.vary (s,x)
def K (x : ℝ) := D u.energy (W,x)

theorem law (hx : x ∈ Icc 0 l) : Law u.energy a (g s) (W,x) := by
  have hi : ContDiffAt ℝ ω (fun q : Plane => ((s,q.1),q.2)) (W,x) := by fun_prop
  have hc : ContDiffAt ℝ ω u.energy (W,x) := (u.smooth _ hx).comp (W,x) hi
  have hp : 0 < u.energy (W,x) := (v.pos _ hx).trans_eq (u.ref _ hx).symm
  refine ⟨hc,hp,?_⟩
  filter_upwards [hc.eventually (by simp),hi.continuousAt.eventually (u.ode _ hx)] with q hc' hq
  exact (derivative_DX hc').unique hq

theorem vary_smooth (hx : x ∈ Icc 0 l) : ContDiffAt ℝ ω u.vary (s,x) := by
  have hi : ContDiffAt ℝ ω (fun q : Plane => ((q.1,W),q.2)) (s,x) := by fun_prop
  exact (u.smooth _ hx).comp (s,x) hi

theorem end_energy : (fun w => u.energy (w,l)) =ᶠ[𝓝 W] id := by
  have hc : ContinuousAt (fun w : ℝ => (s,w)) W := by fun_prop
  exact hc.eventually u.last

theorem K_pos (hs : Smooth a g s l) (hx : x ∈ Icc 0 l) : 0 < u.K x := by
  have hi : uIcc l x ⊆ Icc 0 l := by rw [uIcc_of_ge hx.2]; exact Icc_subset_Icc_left hx.1
  let F := fun t => -a t/Shooting.speed (v.u t)
  have ha : ContinuousOn a (Icc 0 l) := fun _ h => (hs _ h).1.continuousAt.continuousWithinAt
  have hf : ContinuousOn F (Icc 0 l) :=
    ha.neg.div (speed_cont.comp_continuousOn v.c) (fun _ h => (speed_pos (v.pos _ h)).ne')
  have hu : ContinuousOn u.K (Icc 0 l) := fun _ h => (u.law h).label.continuousAt.continuousWithinAt
  have hk : u.K l = 1 := (derivative_D (u.law (right_mem_Icc.mpr (hx.1.trans hx.2))).smooth).unique
    ((hasDerivAt_id W).congr_of_eventuallyEq u.end_energy)
  have he : u.K x = Real.exp (-(∫ t in l..x, F t))*u.K l := by
    refine Flight.linear_damping countable_empty (hf.mono hi) (hu.mono hi) ?_
    rw [min_eq_right hx.2,max_eq_left hx.2]
    intro y hy
    have h : y ∈ Icc 0 l := ⟨hx.1.trans hy.1.1.le,hy.1.2.le⟩
    refine (u.law h).label.congr_deriv ?_
    change a y*(u.K y/Shooting.speed (u.k ((s,W),y))) = _
    rw [u.ref _ h]
    unfold F
    ring
  rw [he,hk,mul_one]
  exact Real.exp_pos _

theorem rate (hs : Smooth a g s l) (hx : x ∈ Icc 0 l) :
    HasDerivAt u.J (a x*(u.J x/Response.speed u.energy (W,x)) - φ g s x) x := by
  have hc := u.vary_smooth hx
  have hp : 0 < u.vary (s,x) := (v.pos _ hx).trans_eq (u.ref _ hx).symm
  have hi : ContinuousAt (fun t : ℝ => ((t,W),x)) s := by fun_prop
  have hi' : ContinuousAt (fun t : ℝ => (t,x)) s := by fun_prop
  have h : (fun t => DX u.vary (t,x)) =ᶠ[𝓝 s] fun t => a x*Response.speed u.vary (t,x) + g t x := by
    filter_upwards [hi.eventually (u.ode _ hx),hi'.eventually (hc.eventually (by simp))] with t ht h'
    exact (derivative_DX h').unique ht
  have hd := ((speed_D hc hp).const_mul (a x)).add (derivative_D (hs _ hx).2)
  have he := (derivative_D (smooth_DX hc)).unique (hd.congr_of_eventuallyEq h)
  refine (derivative_DX (smooth_D hc)).congr_deriv ?_
  rw [commute hc,he,φ_eq (hs _ hx).2,sub_neg_eq_add]
  rfl

theorem qrate (hs : Smooth a g s l) (hx : x ∈ Icc 0 l) :
    HasDerivAt (u.J/u.K) (-(φ g s x/u.K x)) x := by
  have hp := u.K_pos hs hx
  refine ((u.rate hs hx).div (u.law hx).label hp.ne').congr_deriv ?_
  change (((a x*(u.J x/Response.speed u.energy (W,x))-φ g s x)*u.K x-
    u.J x*(a x*(u.K x/Response.speed u.energy (W,x))))/u.K x^2) = _
  field_simp
  ring

theorem integral (hl : 0 ≤ l) (hs : Smooth a g s l) :
    deriv (fun t => Shooting.start a (g t) l W) s = u.K 0 * ∫ x in 0..l, φ g s x / u.K x := by
  have h₀ := left_mem_Icc.mpr hl
  have h₁ := right_mem_Icc.mpr hl
  have hi : ContinuousAt (fun t : ℝ => (t,W)) s := by fun_prop
  have hz : u.J l = 0 := (derivative_D (u.vary_smooth h₁)).unique
    ((hasDerivAt_const s W).congr_of_eventuallyEq (hi.eventually u.last))
  have hj : deriv (fun t => Shooting.start a (g t) l W) s = u.J 0 :=
    ((derivative_D (u.vary_smooth h₀)).congr_of_eventuallyEq (hi.eventually (u.agrees hl hs))).deriv
  have hφ : ContinuousOn (fun x => -(φ g s x/u.K x)) (Icc 0 l) := fun _ hx =>
    ((φ_smooth (hs _ hx).2).continuousAt.div (u.law hx).label.continuousAt (u.K_pos hs hx).ne').neg.continuousWithinAt
  have hc : ContinuousOn (u.J/u.K) (Icc 0 l) := fun _ hx => (u.qrate hs hx).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl hc
    (fun _ hx => u.qrate hs (Ioo_subset_Icc_self hx)) (hφ.intervalIntegrable_of_Icc hl)
  rw [intervalIntegral.integral_neg,Pi.div_apply,Pi.div_apply,hz,zero_div,zero_sub,neg_inj] at he
  rw [hj,he,mul_div_cancel₀ _ (u.K_pos hs h₀).ne']

end Trace

theorem data (hl : 0 < l) (hs : Smooth a g s l) : Nonempty (Data v) := by
  obtain ⟨u⟩ := v.trace hl hs
  have hc : ContinuousAt (fun w : ℝ => (s,w)) W := by fun_prop
  exact ⟨⟨u.energy,u.ref,fun _ hx => u.law hx,hc.eventually (u.agrees hl.le hs).symm,
    u.end_energy,fun _ hx => u.K_pos hs hx,u.integral hl.le hs⟩⟩

end FourCycles.Shooting.Front
end
