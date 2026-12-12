module

public import FourCycles.JacobiSecond

@[expose] public section

/-!
# Boundary variations at a simple damping zero

The logarithmic column is differentiable on the physical section,
where the normalized time parameter has zero spatial derivative.
Moving that section in the launch label gives regular endpoint
identities for the derivatives in the two kinetic families.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter Response FourCycles.Flight
open scoped Topology ContDiff

namespace Motion

namespace Jet

variable {Y V : Family} {a b : ℝ → ℝ} {q : Plane} (p : Jet Y V a b q)

include p in
/-- This formula still holds at a damping zero. -/
theorem boundary_first :
    DX (fixed Y V a b) q = D V q * DX (elapsed Y V a b) q - DX V q * D (elapsed Y V a b) q := by
  have hy := p.evo.position
  have hv := p.evo.velocity
  have he := p.clock
  have hg := (p.coeff.differentiableAt (by simp)).hasDerivAt
  have hw : (fun u => V (u,q.2)*DX (elapsed Y V a b) (u,q.2)) =ᶠ[𝓝 q.1]
      (fun u => a (Y (u,q.2))*DX Y (u,q.2)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (p.near.mono fun _ h => h.height)
  have hm := ((derivative_D hv).mul (derivative_D (smooth_DX he))).unique
    (((hg.comp q.1 (derivative_D hy)).mul (derivative_D (smooth_DX hy))).congr_of_eventuallyEq hw)
  rw [(derivative_DX p.fixed_smooth).unique
    (((hg.comp q.2 (derivative_DX hy)).mul (derivative_DX (smooth_D hy))).sub
      ((derivative_DX hv).mul (derivative_DX (smooth_D he)))), commute hy, commute he]
  simp only [Function.comp_apply] at hm ⊢
  linear_combination -hm

theorem event {E : ℝ} {t θ : ℝ → ℝ} (p : Jet Y V a b (E,t E)) (ha : a 0 = 0) (hv : V (E,t E) ≠ 0)
    (ht : ContDiffAt ℝ ω t E) (hθ : ContDiffAt ℝ 2 θ E)
    (hy : ∀ᶠ u in 𝓝 E, Y (u,t u) = 0) (he : (fun u => elapsed Y V a b (u,t u)) =ᶠ[𝓝 E] θ) :
    D (elapsed Y V a b) (E,t E) = deriv θ E ∧
    D (fixed Y V a b) (E,t E) + deriv θ E*D V (E,t E) + iteratedDeriv 2 θ E*V (E,t E) = 0 := by
  have hc : ContinuousAt (fun u => (u,t u)) E := continuousAt_id.prodMk ht.continuousAt
  have hne := hc.eventually (p.evo.velocity.continuousAt.eventually_ne hv)
  have hm : ∀ᶠ u in 𝓝 E, DX (elapsed Y V a b) (u,t u) = 0 ∧
      D (elapsed Y V a b) (u,t u) = deriv θ u ∧
      fixed Y V a b (u,t u) + deriv θ u*V (u,t u) = 0 := by
    filter_upwards [hc.eventually p.near,hy,hne,ht.eventually (by simp),he.eventually_nhds] with u hp h₀ hn hd hw
    have h := hp.height
    rw [h₀,ha,zero_mul] at h
    have hx := (mul_eq_zero.mp h).resolve_left hn
    have hr := event_deriv (τ := t) (hp.clock.differentiableAt (by simp)) (hd.differentiableAt (by simp))
    change (fun e => elapsed Y V a b (e,t e)) =ᶠ[𝓝 u] θ at hw
    have heq := (hr.congr_of_eventuallyEq hw.symm).deriv
    change deriv θ u = D (elapsed Y V a b) (u,t u)+deriv t u*DX (elapsed Y V a b) (u,t u) at heq
    rw [hx,mul_zero,add_zero] at heq
    refine ⟨hx,heq.symm,?_⟩
    rw [fixed,h₀,ha,heq]
    ring
  obtain ⟨hr,hv',_⟩ := hm.self_of_nhds
  refine ⟨hv',?_⟩
  have he' : (fun u => fixed Y V a b (u,t u) + deriv θ u*V (u,t u)) =ᶠ[𝓝 E] fun _ => 0 :=
    hm.mono (fun _ h => h.2.2)
  have hd := ht.differentiableAt (by simp)
  have hθ' : HasDerivAt (deriv θ) (iteratedDeriv 2 θ E) E := by
    rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
    exact ((hθ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have h₁ := event_deriv (τ := t) (p.fixed_smooth.differentiableAt (by simp)) hd
  have h₂ := event_deriv (τ := t) (p.evo.velocity.differentiableAt (by simp)) hd
  have heq := (h₁.add (hθ'.mul h₂)).unique ((hasDerivAt_const E (0:ℝ)).congr_of_eventuallyEq he')
  change (D (fixed Y V a b) (E,t E) + deriv t E*DX (fixed Y V a b) (E,t E)) +
    (iteratedDeriv 2 θ E*V (E,t E) + deriv θ E*(D V (E,t E) + deriv t E*DX V (E,t E))) = 0 at heq
  rw [p.boundary_first,hr,hv'] at heq
  linear_combination heq

theorem row_event {E ε : ℝ} {t θ H : ℝ → ℝ} (p : Jet Y V a b (E,t 0))
    (ha : a 0 = 0) (hunit : ε^2 = 1) (hv : 0 < ε*V (E,t 0))
    (hy : Y (E,t 0) = 0) (hd : DX Y (E,t 0) ≠ 0) (ht : ContinuousAt t 0)
    (hθ : ContDiffAt ℝ 2 θ E) (hg : (fun u => atRow Y V t (u,0)) =ᶠ[𝓝 E] H)
    (hH : deriv H =ᶠ[𝓝 E] fun u => Real.exp (-θ u)) :
    D (elapsed Y V a b) (E,t 0) = deriv θ E ∧
    D (fixed Y V a b) (E,t 0) + deriv θ E*D V (E,t 0) + iteratedDeriv 2 θ E*V (E,t 0) = 0 := by
  let w := fun u => crossing Y t (u,0)
  have h₀ : w E = t 0 := crossing_eq hy
  obtain ⟨hw,he,_⟩ := crossing_smooth p.evo.position hy hd ht
  have hs : ContDiffAt ℝ ω (fun u : ℝ => (u,(0:ℝ))) E := contDiffAt_id.prodMk contDiffAt_const
  have hm : ContDiffAt ℝ ω w E := hw.comp (f := fun u => (u,(0:ℝ))) E hs
  have hpos : ∀ᶠ u in 𝓝 E, Y (u,w u) = 0 := hs.continuousAt.eventually he
  obtain ⟨hf,hc⟩ := p.evo.germ hy hd ht hunit hv
  have hh : (fun u => elapsed Y V a b (u,w u)) =ᶠ[𝓝 E] θ := by
    filter_upwards [hs.continuousAt.eventually hc,hs.continuousAt.eventually hf.near,
      hg.eventually_nhds,hH] with u hcol hu hrow hmul
    have heq := (jets hu.smooth hrow).1
    unfold elapsed w
    rw [← hcol,heq,hmul,Real.log_exp,neg_neg]
  rw [← h₀] at p hv ⊢
  exact p.event ha (right_ne_zero_of_mul hv.ne') hm hθ hpos hh

end Jet

end Motion


namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E) (ha : v.a 0 = 0)
include ha

theorem initial_variation :
    D (elapsed v.Y v.V v.a v.b) (label v 0) = 0 ∧ D (fixed v.Y v.V v.a v.b) (label v 0) = 0 := by
  have hx := left_mem_Icc.mpr v.pos.le
  have h := left_mem_Ico.mpr v.pos
  have hp := jet v (left_mem_Icc.mpr v.duration_pos.le)
  have he := label_out v hx
  rw [first_zero] at he
  rw [he] at hp ⊢
  have hi : deriv (id : ℝ → ℝ) =ᶠ[𝓝 E] (fun u => Real.exp (-(0:ℝ))) :=
    Eventually.of_forall fun u => by simp
  have h' := hp.row_event (ε := 1) (θ := fun _ => 0) ha (by norm_num)
    (by simpa using (v.vo _ h).1) (v.yo _ hx) (v.vo _ h).2 (v.co _ hx) contDiffAt_const v.initial hi
  simpa [iteratedDeriv_const] using h'

theorem final_variation :
    D (elapsed v.Y v.V v.a v.b) (label v (τ E)) = deriv τ E ∧
    D (fixed v.Y v.V v.a v.b) (label v (τ E)) + deriv τ E*D v.V (label v (τ E)) +
      iteratedDeriv 2 τ E*v.V (label v (τ E)) = 0 := by
  have hx := left_mem_Icc.mpr v.pos.le
  have h := left_mem_Ico.mpr v.pos
  have hp := jet v (right_mem_Icc.mpr v.duration_pos.le)
  have he := label_ret v hx
  rw [last_zero] at he
  rw [he] at hp ⊢
  exact hp.row_event (ε := -1) ha (by norm_num) (by simpa using (v.vr _ h).1)
    (v.yr _ hx) (v.vr _ h).2 (v.cr _ hx) v.duration v.final v.multiplier

end Motion


namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

/-- The numerator of the unit-height force slope in the physical coordinate. -/
def top (x : ℝ) := v.b x*deriv v.a x - v.a x*deriv v.b x

theorem smooth_top {x : ℝ} (hx : x ∈ Icc 0 v.h) : ContDiffAt ℝ ω (top v) x := by
  have ha := v.ca _ hx
  have hb := v.cb _ hx
  exact (hb.mul (ha.derivWithin le_top)).sub (ha.mul (hb.derivWithin le_top))

theorem slope_formula {x : ℝ} (hx : x ∈ Ioc 0 v.h) : v.slope x = top v x / (v.a x)^3 := by
  have ha := (v.ca _ (Ioc_subset_Icc_self hx)).differentiableAt (by simp)
  have hb := (v.cb _ (Ioc_subset_Icc_self hx)).differentiableAt (by simp)
  have hn := (v.damping x hx).ne'
  have he := (hb.hasDerivAt.neg.fun_div ha.hasDerivAt hn).deriv
  change deriv v.force x = _ at he
  rw [Traversal.slope,he,Pi.neg_apply,top]
  field_simp
  ring

theorem curvature_formula {x : ℝ} (hx : x ∈ Ioo 0 v.h) :
    deriv v.slope x/v.a x =
      (deriv (top v) x*v.a x - 3*top v x*deriv v.a x)/(v.a x)^5 := by
  have ha := (v.ca _ (Ioo_subset_Icc_self hx)).differentiableAt (by simp)
  have hb := (smooth_top v (Ioo_subset_Icc_self hx)).differentiableAt (by simp)
  have hn := (v.damping x (Ioo_subset_Ioc_self hx)).ne'
  have he : v.slope =ᶠ[𝓝 x] top v / (v.a^3) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact slope_formula v (Ioo_subset_Ioc_self hy)
  rw [((hb.hasDerivAt.div (ha.hasDerivAt.pow 3) (pow_ne_zero 3 hn)).congr_of_eventuallyEq he).deriv]
  simp only [Pi.pow_apply]
  field_simp
  ring

def FiniteLimit (f : ℝ → ℝ) (l : Filter ℝ) := ∃ z : ℝ, Tendsto f l (𝓝 z)

variable (ha : v.a 0 = 0) (hd : deriv v.a 0 ≠ 0)
include ha hd

theorem growth :
    FiniteLimit (fun x => x*load v.a v.b x) (𝓝[>] 0) ∧
    FiniteLimit (fun x => x^3*v.slope x) (𝓝[>] 0) ∧
    FiniteLimit (fun x => x^5*(deriv v.slope x/v.a x)) (𝓝[>] 0) := by
  have hx := left_mem_Icc.mpr v.pos.le
  have h₁ := v.ca _ hx
  have h₂ := v.cb _ hx
  have ht := smooth_top v hx
  have h₃ : ContDiffAt ℝ ω (deriv v.a) 0 := h₁.derivWithin le_top
  have h₄ : ContDiffAt ℝ ω (deriv (top v)) 0 := ht.derivWithin le_top
  have hr : Tendsto (fun x => x/v.a x) (𝓝[>] 0) (𝓝 (deriv v.a 0)⁻¹) := by
    have hh := (h₁.differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero_right
    simpa only [zero_add,ha,sub_zero,smul_eq_mul,inv_mul_eq_div,inv_div] using hh.inv₀ hd
  have he : ContinuousAt (fun x => deriv (top v) x*v.a x-3*top v x*deriv v.a x) 0 :=
    (h₄.continuousAt.mul h₁.continuousAt).sub ((continuousAt_const.mul ht.continuousAt).mul h₃.continuousAt)
  refine ⟨⟨_,(hr.mul (h₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_⟩,
    ⟨_,((hr.pow 3).mul (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_⟩,
    ⟨_,((hr.pow 5).mul (he.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_⟩⟩
  · exact .of_forall fun x => by unfold load; simp only [Pi.div_apply]; ring
  · filter_upwards [Ioo_mem_nhdsGT v.pos] with x hx
    rw [slope_formula v (Ioo_subset_Ioc_self hx)]
    ring
  · filter_upwards [Ioo_mem_nhdsGT v.pos] with x hx
    rw [curvature_formula v hx]
    ring

end Motion

namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

theorem position_start : eval v v.Y 0 = 0 := by
  have h := label_out v (left_mem_Icc.mpr v.pos.le)
  rw [first_zero] at h
  rw [eval,Function.comp_apply,h,v.yo _ (left_mem_Icc.mpr v.pos.le)]

theorem position_end : eval v v.Y (τ E) = 0 := by
  have h := label_ret v (left_mem_Icc.mpr v.pos.le)
  rw [last_zero] at h
  rw [eval,Function.comp_apply,h,v.yr _ (left_mem_Icc.mpr v.pos.le)]

include v in
theorem initial_limit {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 (τ E))) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  Visits.turn_limit v.duration_pos h

include v in
theorem final_limit {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 (τ E))) :
    Tendsto f (𝓝[<] (τ E)) (𝓝 (f (τ E))) := by
  refine (h _ (right_mem_Icc.mpr v.duration_pos.le)).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
  exact Eventually.mono (Ioo_mem_nhdsLT v.duration_pos) fun _ hs => Ioo_subset_Icc_self hs

theorem pos_left : Tendsto (eval v v.Y) (𝓝[>] 0) (𝓝[>] 0) := by
  have hl := initial_limit v (eval_cont v fun _ hx => (jet v hx).evo.position.continuousAt)
  rw [position_start] at hl
  refine tendsto_nhdsWithin_iff.mpr ⟨hl,?_⟩
  exact Eventually.mono (Ioo_mem_nhdsGT v.duration_pos) fun _ hs => (position v hs).1

theorem pos_right : Tendsto (eval v v.Y) (𝓝[<] (τ E)) (𝓝[>] 0) := by
  have hl := final_limit v (eval_cont v fun _ hx => (jet v hx).evo.position.continuousAt)
  rw [position_end] at hl
  refine tendsto_nhdsWithin_iff.mpr ⟨hl,?_⟩
  exact Eventually.mono (Ioo_mem_nhdsLT v.duration_pos) fun _ hs => (position v hs).1

private theorem square_limit {f : ℝ → ℝ} {h : ℝ} (ht : 0 < h)
    (hd : ∀ x ∈ Ioo 0 h, DifferentiableAt ℝ f x)
    (hf : ContDiffAt ℝ ω f 0) (he : deriv f 0 = 0) :
    FiniteLimit (fun t => (f t-f 0)/t^2) (𝓝[>] 0) := by
  have hc : ContDiffAt ℝ ω (deriv f) 0 := hf.derivWithin le_top
  have hx := (hc.differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add,he,sub_zero,smul_eq_mul,inv_mul_eq_div] at hx
  refine ⟨deriv (deriv f) 0 / 2, Visits.power_limit (g := deriv f) ht (by norm_num) ?_ ?_ ?_⟩
  · exact fun x h => (hd x h).hasDerivAt.sub_const _
  · simpa only [sub_self] using (hf.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).sub_const (f 0)
  · simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,div_div,mul_comm] using hx.div_const 2

theorem quadratic_row {a b : ℝ → ℝ} {f : Family} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ Ico 0 r, Law f a b (E,x) ∧ D f (E,x) ≠ 0) (ha : a 0 = 0) :
    FiniteLimit (fun x => (Response.A f (E,x)-Response.A f (E,0))/x^2) (𝓝[>] 0) := by
  obtain ⟨h,hp⟩ := hf _ (left_mem_Ico.mpr hr)
  have hd := (h.logarithmic hp).deriv
  simp only [ha,neg_zero,zero_mul,zero_div] at hd
  have hv : ContDiffAt ℝ ω (Response.A f) (E,0) :=
    (smooth_D (smooth_D h.smooth)).div (smooth_D h.smooth) hp
  refine square_limit (f := fun x => Response.A f (E,x)) hr ?_
    (hv.comp (f := fun x => (E,x)) 0 (contDiffAt_const.prodMk contDiffAt_id)) hd
  intro x hx
  obtain ⟨h,hp⟩ := hf _ (Ioo_subset_Ico_self hx)
  exact (h.logarithmic hp).differentiableAt

theorem small_first (ha : v.a 0 = 0) :
    FiniteLimit (fun s => column₂ v s/(eval v v.Y s)^2) (𝓝[>] 0) := by
  obtain ⟨k,hk⟩ := quadratic_row (E := E) (f := v.f) (a := -v.a) (b := v.b) v.pos
    (fun _ hx => ⟨(v.left hx).1,(v.variations hx).1.ne'⟩) (by simp [ha])
  have ht := ((initial_limit v (speed_cont v)).mul (hk.comp (pos_left v))).div_const (deriv τ E)
  refine ⟨_,ht.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (turn v).1] with s hs
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc v.pos.le (first_cont v)
    (show s ∈ Icc (firstTime v 0) (firstTime v v.h) from (first_zero v).symm ▸ Ioo_subset_Icc_self hs)
  have h : x ∈ Ico 0 v.h := ⟨hx.1,hx.2.lt_of_ne (by intro he;exact hs.2.ne (congrArg _ he))⟩
  simp only [column₂,eval,Function.comp_apply,label_out v hx,v.yo _ hx,first_fixed v h,(launch_A v).1]
  ring

theorem small_last (ha : v.a 0 = 0) (hd : deriv τ E ≠ 0) :
    FiniteLimit (fun s => column₁ v s/(eval v v.Y s)^2) (𝓝[<] (τ E)) := by
  obtain ⟨k,hk⟩ := quadratic_row (E := E) (f := v.g) (a := v.a) (b := v.b) v.pos
    (fun _ hx => ⟨(v.right hx).1,(v.variations hx).2.ne'⟩) ha
  have ht := ((final_limit v (speed_cont v)).mul (hk.comp (pos_right v))).div_const (deriv τ E)
  refine ⟨_,ht.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (turn v).2] with s hs
  have hh : s ∈ Icc (lastTime v v.h) (lastTime v 0) := by
    rw [last_turn,last_zero]
    exact Ioo_subset_Icc_self hs
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc' v.pos.le (last_cont v) hh
  have h : x ∈ Ico 0 v.h := ⟨hx.1,hx.2.lt_of_ne (by intro he; rw [he,last_turn] at hs; exact lt_irrefl _ hs.1)⟩
  simp only [column₁,column₂,eval,Function.comp_apply,Pi.add_apply,label_ret v hx,v.yr _ hx,
    last_fixed v h,(launch_A v).2]
  have hy : x ≠ 0 := by intro he;rw [he,last_zero] at hs; exact lt_irrefl _ hs.2
  field_simp
  ring

end Motion


namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E) (ha : v.a 0 = 0) (hp : deriv v.a 0 ≠ 0)

include ha hp in
/-- The small column cancels the first two singularities in
the determinant calculation. -/
theorem small_terms {l : Filter ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hy : Tendsto (eval v v.Y) l (𝓝[>] 0)) (hv : Tendsto (eval v v.V) l (𝓝 x))
    (hs : FiniteLimit (fun s => f s/(eval v v.Y s)^2) l) :
    Tendsto (fun s => eval v (accel v.Y v.V v.a v.b) s*f s) l (𝓝 0) ∧
    Tendsto (fun s => slopeAlong v s*f s^2) l (𝓝 0) := by
  obtain ⟨⟨k,hk⟩,⟨d,hd⟩,_⟩ := growth v ha hp
  obtain ⟨z,hz⟩ := hs
  have hy₀ := hy.mono_right nhdsWithin_le_nhds
  have h₁ := (((hk.comp hy).sub (hy₀.mul hv)).mul hz).mul hy₀
  have h₂ := ((hd.comp hy).mul (hz.pow 2)).mul hy₀
  simp only [mul_zero] at h₁ h₂
  have hn : ∀ᶠ s in l, eval v v.Y s ≠ 0 := (hy.eventually self_mem_nhdsWithin).mono (fun _ h => ne_of_gt h)
  constructor
  · refine h₁.congr' ?_
    filter_upwards [hn] with s hs
    change (_ - _)*_ * _ = (load v.a v.b (eval v v.Y s) - eval v v.V s)*f s
    simp only [Function.comp_apply]
    field_simp
  · refine h₂.congr' ?_
    filter_upwards [hn] with s hs
    simp only [slopeAlong,profile,Function.comp_apply]
    field_simp

variable (hv : DX v.V (E,v.out v.h) ≠ 0) (hd : 0 < deriv τ E)

include hv hd in
theorem slope_speed {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    (eval v v.V s*dc₂ v s = Real.exp (-s)/deriv τ E+eval v (accel v.Y v.V v.a v.b) s*column₂ v s) ∧
    (eval v v.V s*dc₁ v s = Real.exp (-s)/deriv τ E+eval v (accel v.Y v.V v.a v.b) s*column₁ v s) := by
  have h := wr_eq v hv hs
  rw [wr,(c₁_deriv v hv hs).deriv,(c₂_deriv v hv hs).deriv] at h
  rw [Real.exp_neg]
  simp only [column₁,dc₁,Pi.add_apply] at h ⊢
  field_simp at h ⊢
  constructor <;> linear_combination h

def edgeSpeed (v : Traversal M τ E) (t : ℝ) := Real.exp (-t) / deriv τ E / eval v v.V t

private theorem edge {t : ℝ} {l : Filter ℝ} {f g : ℝ → ℝ} (hl : l ≤ 𝓝 t)
    (hm : Tendsto (eval v v.V) l (𝓝 (eval v v.V t))) (hn : eval v v.V t ≠ 0)
    (he : ∀ᶠ s in l, eval v v.V s*g s = Real.exp (-s)/deriv τ E+f s)
    (hf : Tendsto f l (𝓝 0)) : Tendsto g l (𝓝 (edgeSpeed v t)) := by
  have h₀ : Tendsto (fun s : ℝ => Real.exp (-s)/deriv τ E) l (𝓝 (Real.exp (-t)/deriv τ E)) :=
    ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-s)/deriv τ E)).tendsto t).mono_left hl
  have h := (h₀.add hf).div hm hn
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [he,hm.eventually_ne hn] with s hs hk
  exact (div_eq_iff hk).mpr (hs.symm.trans (mul_comm _ _))

include ha hp hv hd

theorem left_edge :
    Tendsto (dc₂ v) (𝓝[>] 0) (𝓝 (edgeSpeed v 0)) ∧
    Tendsto (fun s => slopeAlong v s*column₂ v s^2) (𝓝[>] 0) (𝓝 0) := by
  have h := initial_limit v (speed_cont v)
  obtain ⟨h₁,h₂⟩ := small_terms v ha hp (pos_left v) h (small_first v ha)
  refine ⟨edge v nhdsWithin_le_nhds h (speed_out v (left_mem_Ico.mpr (turn v).1)).ne' ?_ h₁,h₂⟩
  exact Eventually.mono (Ioo_mem_nhdsGT v.duration_pos) fun _ hs => (slope_speed v hv hd hs).1

theorem right_edge :
    Tendsto (dc₁ v) (𝓝[<] (τ E)) (𝓝 (edgeSpeed v (τ E))) ∧
    Tendsto (fun s => slopeAlong v s*column₁ v s^2) (𝓝[<] (τ E)) (𝓝 0) := by
  have h := final_limit v (speed_cont v)
  obtain ⟨h₁,h₂⟩ := small_terms v ha hp (pos_right v) h (small_last v ha hd.ne')
  refine ⟨edge v nhdsWithin_le_nhds h (speed_ret v (right_mem_Ioc.mpr (turn v).2)).ne ?_ h₁,h₂⟩
  exact Eventually.mono (Ioo_mem_nhdsLT v.duration_pos) fun _ hs => (slope_speed v hv hd hs).2

end Motion

namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)
  (ha : v.a 0 = 0) (hp : deriv v.a 0 ≠ 0)
  (hv : DX v.V (E,v.out v.h) ≠ 0) (hd : 0 < deriv τ E)

def dClock (s : ℝ) := eval v (D (elapsed v.Y v.V v.a v.b)) s / deriv τ E
def dFixed (s : ℝ) := eval v (D (fixed v.Y v.V v.a v.b)) s / (deriv τ E)^2
def dSpeed (s : ℝ) := eval v (D v.V) s / deriv τ E

theorem dClock_cont : ContinuousOn (dClock v) (Icc 0 (τ E)) :=
  (eval_cont v (fun _ hs => (smooth_D (jet v hs).clock).continuousAt)).div_const _
theorem dFixed_cont : ContinuousOn (dFixed v) (Icc 0 (τ E)) :=
  (eval_cont v (fun _ hs => (smooth_D (jet v hs).fixed_smooth).continuousAt)).div_const _
theorem dSpeed_cont : ContinuousOn (dSpeed v) (Icc 0 (τ E)) :=
  (eval_cont v (fun _ hs => (smooth_D (jet v hs).evo.velocity).continuousAt)).div_const _

theorem X_eq (s : ℝ) : X v s = dFixed v s-dc₂ v s*dClock v s-K τ E*column₂ v s := by
  simp only [X,dc₂,dClock,dFixed,eval,Function.comp_apply,fx,shift]
  ring

theorem B_eq {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    (hessian v hv hd).B s =
      dFixed v s+dSpeed v s-dc₁ v s*(dClock v s-1)-K τ E*column₂ v s := by
  change X v s + deriv (column₁ v) s + deriv (column₂ v) s = _
  rw [X_eq,(c₁_deriv v hv hs).deriv,(c₂_deriv v hv hs).deriv]
  simp only [dc₁,dc₂,dClock,dSpeed,eval,Function.comp_apply,Pi.add_apply,speedFixed]
  ring

include ha hp hv hd

theorem X_limit : Tendsto (X v) (𝓝[>] 0) (𝓝 0) := by
  have ht := initial_variation v ha
  have hD := initial_limit v (dFixed_cont v)
  have hc := initial_limit v (dClock_cont v)
  have hV := initial_limit v (c₂_cont v)
  have h₀ : dFixed v 0 = 0 := by rw [dFixed,eval,Function.comp_apply,ht.2,zero_div]
  have h₁ : dClock v 0 = 0 := by rw [dClock,eval,Function.comp_apply,ht.1,zero_div]
  have h := (hD.sub ((left_edge v ha hp hv hd).1.mul hc)).sub (hV.const_mul (K τ E))
  rw [h₀,h₁,c₂_zero,mul_zero,mul_zero,sub_zero,sub_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => (X_eq v _).symm)

theorem B_limit : Tendsto (hessian v hv hd).B (𝓝[<] (τ E)) (𝓝 0) := by
  have ht := final_variation v ha
  have hD := final_limit v (dFixed_cont v)
  have hS := final_limit v (dSpeed_cont v)
  have hc := final_limit v (dClock_cont v)
  have hV := final_limit v (c₂_cont v)
  have h₀ : dFixed v (τ E)+dSpeed v (τ E)-K τ E*column₂ v (τ E) = 0 := by
    have hi := difference v (τ E)
    rw [c₁_zero v hd.ne',zero_sub] at hi
    have he : column₂ v (τ E) = -eval v v.V (τ E) := by linarith only [hi]
    rw [he]
    simp only [dFixed,dSpeed,K,eval,Function.comp_apply]
    field_simp
    linear_combination ht.2
  have h₁ : dClock v (τ E) = 1 := by rw [dClock,eval,Function.comp_apply,ht.1,div_self hd.ne']
  have h := ((hD.add hS).sub ((right_edge v ha hp hv hd).1.mul (hc.sub_const 1))).sub (hV.const_mul (K τ E))
  rw [h₁,sub_self,mul_zero,sub_zero,h₀] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT v.duration_pos] with s hs
  exact (B_eq v hv hd hs).symm

end Motion

namespace Columns.Hessian

variable {C : Columns} {b : ℝ → ℝ} {K : ℝ} (p : C.Hessian b K)

def cost (a f g : ℝ → ℝ) (s : ℝ) := g s^2 + f s*g s + a s*f s^2

theorem left_value {s : ℝ} (hs : s ∈ Ioo 0 C.τ) :
    p.left s =
      (C.U s*(-K-Real.exp s/C.ρ * cost C.a C.V (deriv C.V) s)-p.X s)/(C.U s-C.V s) := by
  have he : C.ρ ≠ 0 := C.positive.ne'
  have hi : s ∈ Ioo 0 C.t := ⟨hs.1,hs.2.trans C.turn.2⟩
  have hn := (sub_pos.mpr (C.outgoing _ (Ioo_subset_Ico_self hs))).ne'
  have hh := p.determinant s hi
  have hw := C.wronskian hi
  rw [Real.exp_neg] at hh
  unfold wr at hw
  unfold left cost
  field_simp at hh ⊢
  linear_combination C.U s*hh - p.X s*hw

theorem right_value {s : ℝ} (hs : s ∈ Ioo C.τ C.t) :
    p.right s =
      (C.V s*(-(1+K)-Real.exp s/C.ρ * cost C.a C.U (deriv C.U) s)-p.B s)/(C.U s-C.V s) := by
  have he : C.ρ ≠ 0 := C.positive.ne'
  have hi : s ∈ Ioo 0 C.t := ⟨C.turn.1.trans hs.1,hs.2⟩
  have hn := (sub_neg.mpr (C.returning _ (Ioo_subset_Ioc_self hs))).ne
  have hh := p.backwards_determinant hi
  have hw := C.wronskian hi
  rw [Real.exp_neg] at hh
  unfold wr at hw
  unfold right cost
  field_simp at hh ⊢
  linear_combination C.V s*hh - p.B s*hw

end Columns.Hessian

namespace Motion

open Columns.Hessian

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)
  (ha : v.a 0 = 0) (hp : deriv v.a 0 ≠ 0)
  (hv : DX v.V (E,v.out v.h) ≠ 0) (hd : 0 < deriv τ E)

theorem initial_edge : Real.exp 0/(columns v hv hd).ρ * edgeSpeed v 0^2 = (columns v hv hd).J 0 := by
  rw [(rate v hv hd).rate_start,normalization,edgeSpeed,←difference,c₂_zero,sub_zero]
  have hy : column₁ v 0 ≠ 0 := (columns v hv hd).launch_pos.ne'
  change Real.exp 0/(1/deriv τ E)*(Real.exp (-0)/deriv τ E/column₁ v 0)^2 = 1/deriv τ E/column₁ v 0^2
  rw [neg_zero,Real.exp_zero]
  field_simp

theorem final_edge : Real.exp (τ E)/(columns v hv hd).ρ * edgeSpeed v (τ E)^2 = (columns v hv hd).J 1 := by
  rw [(rate v hv hd).rate_end,normalization,edgeSpeed,←difference,c₁_zero v hd.ne',zero_sub]
  have hy : column₂ v (τ E) ≠ 0 := (columns v hv hd).finish_pos.ne'
  change Real.exp (τ E)/(1/deriv τ E)*(Real.exp (-τ E)/deriv τ E/(-column₂ v (τ E)))^2 =
    1/deriv τ E*Real.exp (-τ E)/column₂ v (τ E)^2
  rw [Real.exp_neg]
  field_simp

include ha hp

theorem left_green :
    Tendsto (hessian v hv hd).left (𝓝[>] 0) (𝓝 (-K τ E-(columns v hv hd).J 0)) := by
  let C := columns v hv hd
  have hU := initial_limit v (c₁_cont v)
  have hV := initial_limit v (c₂_cont v)
  rw [c₂_zero] at hV
  obtain ⟨h₁,h₂⟩ := left_edge v ha hp hv hd
  have hi := ((h₁.pow 2).add (hV.mul h₁)).add h₂
  rw [zero_mul,add_zero,add_zero] at hi
  have he := ((Real.continuous_exp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).div_const C.ρ
  have hn : column₁ v 0 - 0 ≠ 0 := by rw [sub_zero]; exact C.launch_pos.ne'
  have hx := ((hU.mul ((he.mul hi).const_sub (-K τ E))).sub (X_limit v ha hp hv hd)).div (hU.sub hV) hn
  have hstart : column₁ v 0 ≠ 0 := C.launch_pos.ne'
  rw [initial_edge v hv hd,sub_zero,sub_zero,mul_div_cancel_left₀ _ hstart] at hx
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (turn v).1] with s hs
  have hh := (hessian v hv hd).left_value hs
  have hd' : deriv C.V s = dc₂ v s := (c₂_deriv v hv ⟨hs.1,hs.2.trans (turn v).2⟩).deriv
  rw [cost,hd'] at hh
  exact hh.symm

theorem right_green :
    Tendsto (hessian v hv hd).right (𝓝[<] (τ E)) (𝓝 (1+K τ E+(columns v hv hd).J 1)) := by
  let C := columns v hv hd
  have hU := final_limit v (c₁_cont v)
  have hV := final_limit v (c₂_cont v)
  rw [c₁_zero v hd.ne'] at hU
  obtain ⟨h₁,h₂⟩ := right_edge v ha hp hv hd
  have hi := ((h₁.pow 2).add (hU.mul h₁)).add h₂
  rw [zero_mul,add_zero,add_zero] at hi
  have he := ((Real.continuous_exp.tendsto (τ E)).mono_left (nhdsWithin_le_nhds (s := Iio (τ E)))).div_const C.ρ
  have hfinish : column₂ v (τ E) ≠ 0 := C.finish_pos.ne'
  have hn : 0-column₂ v (τ E) ≠ 0 := by rw [zero_sub]; exact neg_ne_zero.mpr hfinish
  have hx := ((hV.mul ((he.mul hi).const_sub (-(1+K τ E)))).sub (B_limit v ha hp hv hd)).div (hU.sub hV) hn
  have hv' : (column₂ v (τ E)*(-(1+K τ E)-C.J 1)-0)/(0-column₂ v (τ E)) = 1+K τ E+C.J 1 := by
    field_simp
    ring
  rw [final_edge v hv hd,hv'] at hx
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (turn v).2] with s hs
  have hh := (hessian v hv hd).right_value hs
  have hd' : deriv C.U s = dc₁ v s := (c₁_deriv v hv ⟨(turn v).1.trans hs.1,hs.2⟩).deriv
  rw [cost,hd'] at hh
  exact hh.symm

def split : SplitGreen (columns v hv hd).J ((columns v hv hd).Z (curvature v)) (K τ E) :=
  (hessian v hv hd).split (rate v hv hd).chain (left_green v ha hp hv hd) (right_green v ha hp hv hd)

end Motion

end FourCycles.Jacobi
