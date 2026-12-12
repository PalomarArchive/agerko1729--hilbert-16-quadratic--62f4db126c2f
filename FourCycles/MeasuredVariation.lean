module

public import FourCycles.MeasuredCurve
public import FourCycles.ResponseVarying

@[expose] public section

/-!
# First response at an analytic turn

After division by the square of the signed-root parameter the
response extends analytically. The two legs are interchanged at
the reflected parameter, so the first derivative of the quotient
vanishes. The kinetic identity gives the coefficient 2/3 in time.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response.Traversal
noncomputable section

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

structure Continuation where
  q : v.Profile
  s : ℝ → ℝ
  start : s 0 = v.out v.h
  smooth : ContDiffAt ℝ ω s 0
  initial : q.u 0 = v.U v.h
  times : ∀ᶠ w in 𝓝[>] 0, v.out (v.offset w) = s w ∧ v.ret (v.offset w) = s (-w)

theorem continuation (hy : DX v.Y (E,v.out v.h) = 0)
    (hyy : iteratedDeriv 2 (fun t => v.Y (E,t)) (v.out v.h) < 0)
    (hv : DX v.V (E,v.out v.h) ≠ 0) : Nonempty v.Continuation := by
  obtain ⟨q,s,h₀,h₁,h₂,h₃⟩ := v.full_profile hy hyy hv
  exact ⟨⟨q,s,h₀,h₁,h₂,h₃⟩⟩

namespace Continuation
variable {v : Traversal M τ E} (c : v.Continuation)

private def H (w : ℝ) := D (column v.Y v.V v.a v.b) (E,c.s w) / c.q.u w
private def K (w : ℝ) := D v.Y (E,c.s w) / c.q.p w
private def U (w : ℝ) := w * (c.H w - c.H (-w)) + v.a (v.offset w) * (c.K w + c.K (-w))
private def R (w : ℝ) := (c.q.p w + c.q.p (-w))^2 / Real.sqrt (c.q.u w * c.q.u (-w))

private theorem smooth_U : ContDiffAt ℝ ω c.U 0 := by
  have hh := right_mem_Icc.mpr v.pos.le
  have hs : ContDiffAt ℝ ω (fun w => (E,c.s w)) 0 := contDiffAt_const.prodMk c.smooth
  have hm : ContDiffAt ℝ ω (column v.Y v.V v.a v.b) (E,c.s 0) := by rw [c.start]; exact v.smooth_out hh
  have hy : ContDiffAt ℝ ω v.Y (E,c.s 0) := by rw [c.start]; exact (v.ko _ hh).position
  have ha : ContDiffAt ℝ ω v.a (v.offset 0) := by rw [v.offset_zero]; exact v.ca _ hh
  have ho : ContDiffAt ℝ ω v.offset 0 := by unfold offset; fun_prop
  have hH : ContDiffAt ℝ ω c.H 0 := ((smooth_D hm).comp (f := fun w => (E,c.s w)) 0 hs).div c.q.label c.q.u_pos.ne'
  have hK : ContDiffAt ℝ ω c.K 0 := ((smooth_D hy).comp (f := fun w => (E,c.s w)) 0 hs).div c.q.speed c.q.p_pos.ne'
  exact (contDiffAt_id.mul (hH.sub (Profile.reflected hH))).add
    ((ha.comp 0 ho).mul (hK.add (Profile.reflected hK)))

private theorem smooth_R : ContDiffAt ℝ ω c.R 0 := by
  have hp : 0 < c.q.u 0 * c.q.u (-0) := by rw [neg_zero]; exact mul_pos c.q.u_pos c.q.u_pos
  exact ((c.q.speed.add (Profile.reflected c.q.speed)).pow 2).div
    ((c.q.label.mul (Profile.reflected c.q.label)).sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'

private theorem U_deriv : HasDerivAt c.U 0 0 := by
  apply Profile.even_deriv c.smooth_U
  exact Eventually.of_forall fun w => by
    rw [U,U,neg_neg,show v.offset (-w) = v.offset w by unfold offset;ring]
    ring

private theorem R_deriv : HasDerivAt c.R 0 0 := by
  apply Profile.even_deriv c.smooth_R
  exact Eventually.of_forall fun w => by
    rw [R,R,neg_neg,add_comm (c.q.p (-w)),mul_comm (c.q.u (-w))]

private theorem initial_column : c.q.u 0 = -v.b v.h * D v.Y (E,c.s 0) := by
  have hh := right_mem_Icc.mpr v.pos.le
  have h := (v.ko _ hh).velocity
  have he : D (energy v.V) (E,v.out v.h) = 0 := by
    have he' := (derivative_D ((h.pow 2).div_const 2)).unique (((derivative_D h).pow 2).div_const 2)
    change D (energy v.V) (E,v.out v.h) = _ at he'
    simpa [v.rest] using he'
  rw [c.initial,c.start,Traversal.U,column,he,v.yo _ hh,v.rest]
  ring

private theorem initial_response :
    c.U 0 * c.R 0 * deriv c.q.r 0 = 2/3*(deriv c.q.d 0)^2 := by
  have hp := c.q.p_pos.ne'
  have hu := c.q.u_pos.ne'
  have hh : c.q.p 0 ^ 2 * D v.Y (E,c.s 0) = 2*c.q.u 0 := by
    rw [c.q.square_turn,c.initial_column]
    ring
  rw [U,R,v.offset_zero,neg_zero,zero_mul,zero_add,K,← pow_two,Real.sqrt_sq c.q.u_pos.le,
    c.q.r_deriv,c.q.d_deriv]
  field_simp
  linear_combination 24 * v.a v.h ^ 2 * hh

private theorem exp_pair {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (he : Real.exp d = a / b) :
    Real.exp (d/2) / a = 1 / Real.sqrt (a*b) := by
  have h₁ := Real.exp_pos (d/2)
  have h₂ := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hh : (Real.exp (d/2)*Real.sqrt (a*b))^2 = a^2 := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,add_halves,he,Real.sq_sqrt (mul_pos ha hb).le]
    field_simp
  rw [div_eq_div_iff ha.ne' h₂.ne',one_mul]
  nlinarith only [hh,mul_pos h₁ h₂,ha]

private theorem actual_variation : ∀ᶠ t in 𝓝[>] 0,
    v.root t * v.variation (v.X t) = c.U (v.root t) := by
  filter_upwards [Ioo_mem_nhdsGT v.duration_pos,c.q.actual,v.root_lim.eventually c.times] with t ht ha hs
  let x := v.X t
  let w := v.root t
  have hw := v.root_eq (Ioo_subset_Ioc_self ht)
  have hx : x ∈ Ico 0 v.h := v.X_regular (Ioo_subset_Ioc_self ht)
  have hh := Ico_subset_Icc_self hx
  have ho := (v.ko _ hh).logarithmic (v.yo _ hh) (v.vo _ hx).2 (v.co _ hh) (v.ca _ hh) (v.cb _ hh)
    (ε := 1) (by norm_num) (by simpa using (v.vo _ hx).1) (v.variations hx).1.ne'
  have hr := (v.kr _ hh).logarithmic (v.yr _ hh) (v.vr _ hx).2 (v.cr _ hh) (v.ca _ hh) (v.cb _ hh)
    (ε := -1) (by norm_num) (by simpa using (v.vr _ hx).1) (v.variations hx).2.ne'
  change v.out (v.offset w) = c.s w ∧ v.ret (v.offset w) = c.s (-w) at hs
  have hwx : v.offset w = x := hw.2
  rw [hwx] at hs
  have hv₁ : v.V (E,v.out x) = w * c.q.p w := by
    have h : v.p t = 1 * v.V (E,v.out x) := v.posLeg.speed_eq hx
    rw [one_mul] at h
    exact h.symm.trans ha.2.2.1
  have hv₂ : v.V (E,v.ret x) = -(w * c.q.p (-w)) := by
    have h : v.n t = (-1) * v.V (E,v.ret x) := v.negLeg.speed_eq hx
    rw [neg_one_mul,ha.2.2.2.1] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hu₁ : D (atRow v.Y v.V v.out) (E,x) = c.q.u w := (v.left hx).2.trans ha.2.2.2.2.1
  have hu₂ : D (atRow v.Y v.V v.ret) (E,x) = c.q.u (-w) := (v.right hx).2.trans ha.2.2.2.2.2
  rw [hu₁,hv₁,hs.1] at ho
  rw [hu₂,hv₂,hs.2] at hr
  change w * (A (atRow v.Y v.V v.out) (E,x) - A (atRow v.Y v.V v.ret) (E,x)) = c.U w
  rw [ho,hr,U,H,H,K,K,hwx]
  have hn : w ≠ 0 := hw.1.ne'
  field_simp
  ring

private theorem actual_response : ∀ᶠ t in 𝓝[>] 0, let w := v.root t
    v.T t = w * c.U w * c.R w * c.q.r w := by
  filter_upwards [Ioo_mem_nhdsGT v.duration_pos,c.q.actual,c.actual_variation] with t ht ha he
  let x := v.X t
  let w := v.root t
  have hx := v.X_regular (Ioo_subset_Ioc_self ht)
  have hs := v.branches hx
  have h₁ := (v.left hx).2.trans ha.2.2.2.2.1
  have h₂ := (v.right hx).2.trans ha.2.2.2.2.2
  have hdelta : 2 * (v.f (E,x)-v.g (E,x)) = w^2 * (c.q.p w+c.q.p (-w))^2 * c.q.r w := by
    have hz : (v.p t+v.n t)^2 * v.z t = v.p t^2-v.n t^2 := by
      have hn := (add_pos (hs.speeds.1.trans hs.speeds.2) hs.speeds.1).ne'
      change v.p t+v.n t ≠ 0 at hn
      rw [v.z_eq]
      field_simp
      ring
    have hd : 2 * (v.f (E,x)-v.g (E,x)) = v.p t^2-v.n t^2 := hs.delta
    rw [hd,← hz,ha.1,ha.2.2.1,ha.2.2.2.1]
    ring
  have hh := exp_pair hs.df hs.dg hs.exponential
  have hscale : scale v.f v.g (E,x) = w^2 * c.R w * c.q.r w := by
    change Real.exp (remaining v.f v.g (E,x)/2) / D v.f (E,x) = _ at hh
    rw [scale, mul_div_right_comm,hh,hdelta,R,h₁,h₂]
    ring
  change v.variation x * scale v.f v.g (E,x) = w * c.U w * c.R w * c.q.r w
  change w * v.variation x = c.U w at he
  rw [hscale,← he]
  ring

include c in
theorem T_lim : Tendsto (fun t => (v.T t-2/3*t^2)/t^3) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,hr,hr',hr₀,her⟩ := Profile.split_odd c.q.smooth_r c.q.odd_r
  obtain ⟨d,hd,hd',hd₀,hed⟩ := Profile.split_odd c.q.smooth_d c.q.odd_d
  have hn : d 0 ≠ 0 := hd₀.symm ▸ c.q.d_pos.ne'
  let f := fun w => c.U w*c.R w*r w-2/3*d w^2
  have hf : ContDiffAt ℝ ω f 0 := ((c.smooth_U.mul c.smooth_R).mul hr).sub
    (contDiffAt_const.mul (hd.pow 2))
  have he : f 0 = 0 := by unfold f; rw [hr₀,hd₀,c.initial_response,sub_self]
  have hg := (((c.U_deriv.mul c.R_deriv).mul hr').sub ((hd'.pow 2).const_mul (2/3))).deriv
  change deriv f 0 = _ at hg
  simp only [mul_zero,zero_mul,add_zero,sub_zero] at hg
  obtain ⟨F,hF,hF₀,hF'⟩ := Turn.first_factor hf he
  have hu := v.root_lim.mono_right nhdsWithin_le_nhds
  have ht := (hF.continuousAt.div (hd.continuousAt.pow 3) (pow_ne_zero _ hn)).tendsto.comp hu
  simp only [Pi.div_apply,hF₀,hg,zero_div] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT v.duration_pos,c.q.actual,c.actual_response,
    hu.eventually hF',hu.eventually her,hu.eventually hed,hu.eventually (hd.continuousAt.eventually_ne hn)]
    with t ht hq hV hf' hr hd hn
  let w := v.root t
  have ht' : t = w*d w := hq.2.1.trans hd
  have hw : w ≠ 0 := (v.root_eq (Ioo_subset_Ioc_self ht)).1.ne'
  change d w ≠ 0 at hn
  change F w / d w^3 = (v.T t - 2/3*t^2) / t^3
  have hT : v.T t = w*c.U w*c.R w*(w*r w) := by
    change v.T t = w*c.U w*c.R w*c.q.r w at hV
    rw [hV,hr]
  rw [hT,ht']
  change c.U w*c.R w*r w - 2/3*d w^2 = w*F w at hf'
  field_simp
  linear_combination -3*hf'

/-- The actual force-input curves, with the ordinary turn limits. -/
def varying : Order.Varying (τ E) where
  toCurve := c.q.curve
  T := v.T
  Tcont := v.T_cont
  Td := fun _ ht => (v.response ht).1
  Tlim := c.T_lim
  zexp := v.expansion c.q

end Continuation

/-- The nondegenerate turning conditions are the same as for
`Traversal.arc`, and the z and T functions are identical. -/
def varying (hy : DX v.Y (E,v.out v.h) = 0)
    (hyy : iteratedDeriv 2 (fun t => v.Y (E,t)) (v.out v.h) < 0)
    (hv : DX v.V (E,v.out v.h) ≠ 0) : Order.Varying (τ E) :=
  (v.continuation hy hyy hv).some.varying

end
end FourCycles.Response.Traversal
