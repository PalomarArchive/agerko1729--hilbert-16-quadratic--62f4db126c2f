module

public import FourCycles.TurnRoot

@[expose] public section

/-!
# Cubic estimate for the velocity ratio at the turn

The analytic signed root interchanges the two legs. Both the velocity
ratio and remaining duration are odd in this variable. The kinetic
equation determines their linear terms, so subtracting one sixth of
the duration leaves a cubic remainder.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response

noncomputable section

variable {M τ : ℝ → ℝ} {E : ℝ}

namespace Traversal

variable (v : Traversal M τ E)

def offset (w : ℝ) := v.h - w^2

theorem offset_deriv (w : ℝ) : HasDerivAt v.offset (-2*w) w := by
  apply (((hasDerivAt_id' w).pow 2).const_sub v.h).congr_deriv
  norm_num

theorem offset_zero : v.offset 0 = v.h := by simp [offset]

theorem offset_near : ∀ᶠ w in 𝓝[>] 0, v.offset w ∈ Ioo 0 v.h := by
  have h : ∀ᶠ w in 𝓝 0, 0 < v.offset w :=
    (v.offset_deriv 0).continuousAt.eventually_const_lt (by rw [v.offset_zero]; exact v.pos)
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with w hw hi
  exact ⟨hi, sub_lt_self _ (sq_pos_of_pos hw)⟩

/-- Divided speed and launch variation in the signed-root coordinate. -/
structure Profile where
  p : ℝ → ℝ
  u : ℝ → ℝ
  speed : ContDiffAt ℝ ω p 0
  label : ContDiffAt ℝ ω u 0
  p_pos : 0 < p 0
  u_pos : 0 < u 0
  eqs : ∀ᶠ w in 𝓝[>] 0, Response.speed v.f (E,v.offset w) = w * p w ∧
    Response.speed v.g (E,v.offset w) = w * p (-w) ∧
    v.U (v.offset w) = u w ∧ v.R (v.offset w) = u (-w)

theorem full_profile (hy : DX v.Y (E,v.out v.h) = 0)
    (hyy : iteratedDeriv 2 (fun t => v.Y (E,t)) (v.out v.h) < 0)
    (hv : DX v.V (E,v.out v.h) ≠ 0) :
    ∃ (q : v.Profile) (s : ℝ → ℝ), s 0 = v.out v.h ∧ ContDiffAt ℝ ω s 0 ∧
      q.u 0 = v.U v.h ∧ ∀ᶠ w in 𝓝[>] 0, v.out (v.offset w) = s w ∧ v.ret (v.offset w) = s (-w) := by
  have hh := right_mem_Icc.mpr v.pos.le
  have hc : ContDiffAt ℝ ω (fun s : ℝ => (E,s)) (v.out v.h) := contDiffAt_const.prodMk contDiffAt_id
  have hk := v.ko _ hh
  obtain ⟨z⟩ := Turn.root_exists (Y := fun s => v.Y (E,s)) (V := fun s => v.V (E,s))
    (hk.position.comp _ hc) (hk.velocity.comp _ hc)
    ((derivative_DX hk.position).deriv.trans hy) hyy v.rest (by rwa [(derivative_DX hk.velocity).deriv])
  let u := fun w => column v.Y v.V v.a v.b (E,z.t w)
  have hu : ContDiffAt ℝ ω u 0 := by
    have h := v.smooth_out hh
    rw [← z.t₀] at h
    exact h.comp 0 (contDiffAt_const.prodMk z.time)
  have hu₀ : 0 < u 0 := by unfold u; rw [z.t₀]; exact (v.labels hh).1
  have ho := z.branch (ε := 1) (by norm_num) v.pos (v.co _ hh) rfl v.yo
    (fun x hx => by simpa using (v.vo x hx).1)
  have hr := z.branch (ε := -1) (by norm_num) v.pos (v.cr _ hh) v.turn.symm v.yr
    (fun x hx => by simpa using (v.vr x hx).1)
  simp only [one_mul, neg_one_mul] at ho hr
  have ht : ∀ᶠ w in 𝓝[>] 0, v.out (v.offset w) = z.t w ∧ v.ret (v.offset w) = z.t (-w) := by
    filter_upwards [ho,hr] with w hw hr
    exact ⟨hw.1,hr.1⟩
  refine ⟨⟨z.P, u, z.speed, hu, z.pos, hu₀, ?_⟩, z.t, z.t₀, z.time, ?_, ht⟩
  swap
  · change u 0 = v.U v.h
    unfold u U
    rw [z.t₀]
  filter_upwards [ho,hr,v.offset_near] with w hw hr hx
  change v.out (v.offset w) = z.t w ∧ v.V (E,v.out (v.offset w)) = w*z.P w at hw
  change v.ret (v.offset w) = z.t (-w) ∧ v.V (E,v.ret (v.offset w)) = -w*z.P (-w) at hr
  have hi := Ioo_subset_Ico_self hx
  have hc := Ioo_subset_Icc_self hx
  have hsq (r : ℝ) : 2*(r^2/2) = r^2 := by ring
  refine ⟨?_, ?_, by unfold U u; rw [hw.1], by unfold R u; rw [hr.1]⟩
  · rw [Response.speed, v.energy_f hc, energy, hsq, Real.sqrt_sq (v.vo _ hi).1.le, hw.2]
  · rw [Response.speed, v.energy_g hc, energy, hsq, Real.sqrt_sq_eq_abs,
      abs_of_neg (v.vr _ hi).1, hr.2, neg_mul, neg_neg]

theorem profile_exists (hy : DX v.Y (E,v.out v.h) = 0)
    (hyy : iteratedDeriv 2 (fun t => v.Y (E,t)) (v.out v.h) < 0)
    (hv : DX v.V (E,v.out v.h) ≠ 0) : Nonempty v.Profile :=
  ⟨(v.full_profile hy hyy hv).choose⟩

namespace Profile

variable {v : Traversal M τ E} (q : v.Profile)

def r (w : ℝ) := Response.z (q.p w) (q.p (-w))
def d (w : ℝ) := Real.log (q.u w / q.u (-w))

private theorem reflect {f : ℝ → ℝ} (hf : ContDiffAt ℝ ω f 0) :
    ContDiffAt ℝ ω (fun w => f (-w)) 0 :=
  (by simpa using hf : ContDiffAt ℝ ω f (-0)).comp 0 contDiffAt_id.neg

theorem smooth_r : ContDiffAt ℝ ω q.r 0 := by
  exact (q.speed.sub (reflect q.speed)).div (q.speed.add (reflect q.speed))
    (by simpa using (add_pos q.p_pos q.p_pos).ne')

theorem smooth_d : ContDiffAt ℝ ω q.d 0 := by
  exact (q.label.div (reflect q.label) (by simpa using q.u_pos.ne')).log (by simp [q.u_pos.ne'])

theorem odd_r (w : ℝ) : q.r (-w) = -q.r w := by
  unfold r Response.z
  rw [neg_neg, add_comm (q.p (-w)), ← neg_sub (q.p w), neg_div]

theorem odd_d (w : ℝ) : q.d (-w) = -q.d w := by
  unfold d
  rw [neg_neg, ← inv_div, Real.log_inv]

theorem values : ∀ᶠ w in 𝓝[>] 0, ratio v.f v.g (E,v.offset w) = q.r w ∧
    v.t (v.offset w) = q.d w := by
  filter_upwards [q.eqs, self_mem_nhdsWithin] with w he hw
  have hn : w ≠ 0 := ne_of_gt hw
  constructor
  · rw [ratio, he.1, he.2.1, r, Response.z, Response.z, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hn]
  · rw [t, d, he.2.2.1, he.2.2.2]

private theorem near {P : ℝ → Prop} (h : ∀ᶠ w in 𝓝[>] 0, P w) :
    ∀ᶠ x in 𝓝[>] 0, ∀ᶠ w in 𝓝 x, P w := by
  filter_upwards [((eventually_nhdsWithin_iff.mp h).eventually_nhds).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hx'
  filter_upwards [hx, isOpen_Ioi.mem_nhds hx'] with w hw hw'
  exact hw hw'

private def k (w : ℝ) := v.a (v.offset w)
private def l (w : ℝ) := v.b (v.offset w)

private theorem smooth_k : ContDiffAt ℝ ω (k (v := v)) 0 := by
  have hc : ContDiffAt ℝ ω v.offset 0 := by unfold offset; fun_prop
  have ha : ContDiffAt ℝ ω v.a (v.offset 0) := by rw [v.offset_zero]; exact v.ca _ ⟨v.pos.le,le_rfl⟩
  exact ha.comp 0 hc

private theorem smooth_l : ContDiffAt ℝ ω (l (v := v)) 0 := by
  have hc : ContDiffAt ℝ ω v.offset 0 := by unfold offset; fun_prop
  have ha : ContDiffAt ℝ ω v.b (v.offset 0) := by rw [v.offset_zero]; exact v.cb _ ⟨v.pos.le,le_rfl⟩
  exact ha.comp 0 hc

private theorem kinetic :
    (fun w => q.p w * (q.p w + w * deriv q.p w)) =ᶠ[𝓝 0]
    fun w => 2 * (k (v := v) w * w * q.p w - l (v := v) w) := by
  have hdp : ContDiffAt ℝ ω (deriv q.p) 0 := q.speed.derivWithin le_top
  apply Turn.extend (q.speed.mul (q.speed.add (contDiffAt_id.mul hdp)))
    (contDiffAt_const.mul (((smooth_k.mul contDiffAt_id).mul q.speed).sub smooth_l))
  have hev : ∀ᶠ w in 𝓝[>] 0, v.f (E,v.offset w) = (w*q.p w)^2 / 2 := by
    filter_upwards [q.eqs, v.offset_near] with w he hx
    rw [← he.1, (v.left (Ioo_subset_Ico_self hx)).1.square]
    ring
  filter_upwards [q.eqs, v.offset_near, near hev, self_mem_nhdsWithin,
    (q.speed.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with w he hx he' hw hc
  have hi := ((v.left (Ioo_subset_Ico_self hx)).1.kinetic.comp w (v.offset_deriv w))
  have hd := (((hasDerivAt_id' w).mul (hc.differentiableAt (by simp)).hasDerivAt).pow 2).div_const 2
  have hh := hi.unique (hd.congr_of_eventuallyEq he')
  simp only [Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul,
    he.1] at hh
  apply mul_left_cancel₀ (ne_of_gt hw)
  unfold k l
  simp only [id_eq]
  linear_combination -hh

theorem square_turn : q.p 0 ^ 2 = -2 * v.b v.h := by
  have he := q.kinetic.eq_of_nhds
  simpa only [zero_mul, mul_zero, add_zero, zero_sub, mul_neg, k, l, v.offset_zero, pow_two, neg_mul] using he

theorem p_deriv : deriv q.p 0 = 2 * v.a v.h / 3 := by
  have hdp : ContDiffAt ℝ ω (deriv q.p) 0 := q.speed.derivWithin le_top
  have h₀ := hasDerivAt_id' (0 : ℝ)
  have hp := (q.speed.differentiableAt (by simp)).hasDerivAt
  have hd := (hdp.differentiableAt (by simp)).hasDerivAt
  have hk := ((smooth_k (v := v)).differentiableAt (by simp)).hasDerivAt
  have hb : DifferentiableAt ℝ v.b (v.offset 0) := by
    rw [v.offset_zero]
    exact (v.cb _ ⟨v.pos.le, le_rfl⟩).differentiableAt (by simp)
  have hl : HasDerivAt (l (v := v)) 0 0 := by
    simpa only [mul_zero] using! hb.hasDerivAt.comp 0 (v.offset_deriv 0)
  have hL := hp.mul (hp.add (h₀.mul hd))
  have hR := (((hk.mul h₀).mul hp).sub hl).const_mul 2
  have he := hL.unique (hR.congr_of_eventuallyEq q.kinetic)
  simp only [Pi.add_apply, Pi.mul_apply, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one,
    sub_zero, k, v.offset_zero] at he
  apply mul_left_cancel₀ q.p_pos.ne'
  linear_combination he / 3

theorem d_deriv : deriv q.d 0 = 4 * v.a v.h / q.p 0 := by
  have h₁ : ContDiffAt ℝ ω (deriv q.d) 0 := q.smooth_d.derivWithin le_top
  have he : deriv q.d =ᶠ[𝓝 0] fun w => 2 * k (v := v) w * (1 / q.p w + 1 / q.p (-w)) := by
    apply Turn.extend h₁ ((contDiffAt_const.mul smooth_k).mul
      ((contDiffAt_const.div q.speed q.p_pos.ne').add
        (contDiffAt_const.div (reflect q.speed) (by simpa using q.p_pos.ne'))))
    filter_upwards [q.eqs, v.offset_near, near q.values, self_mem_nhdsWithin] with w hq hx ht hw
    have hi := (v.clock hx).comp w (v.offset_deriv w)
    have heq : q.d =ᶠ[𝓝 w] v.t ∘ v.offset := ht.mono fun _ hx => hx.2.symm
    rw [(hi.congr_of_eventuallyEq heq).deriv, rate, hq.1, hq.2.1]
    have h₀ : w ≠ 0 := ne_of_gt hw
    unfold k
    field_simp
    rfl
  rw [he.eq_of_nhds, k, v.offset_zero, neg_zero]
  ring

theorem r_deriv : deriv q.r 0 = deriv q.d 0 / 6 := by
  have hp := (q.speed.differentiableAt (by simp)).hasDerivAt
  have hm := (show HasDerivAt q.p (deriv q.p 0) (-0) by rwa [neg_zero]).comp 0 (hasDerivAt_neg (0:ℝ))
  have hn : q.p 0 + q.p (-0) ≠ 0 := by simpa using (add_pos q.p_pos q.p_pos).ne'
  have hd := ((hp.sub hm).fun_div (hp.add hm) hn).deriv
  change deriv q.r 0 = _ at hd
  rw [hd, q.d_deriv, q.p_deriv]
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, neg_zero]
  have h₀ := q.p_pos.ne'
  field_simp
  ring

/-- In the signed-root variable the error is an analytic multiple of
the cube of the remaining duration. -/
theorem cubic : ∃ F : ℝ → ℝ, ContinuousAt F 0 ∧
    ∀ᶠ w in 𝓝 0, q.r w = q.d w / 6 + q.d w ^ 3 * F w := by
  have hd : 0 < deriv q.d 0 := by
    rw [q.d_deriv]
    exact div_pos (mul_pos (by norm_num) (v.damping _ ⟨v.pos,le_rfl⟩)) q.p_pos
  obtain ⟨P,hP,he⟩ := Turn.odd_factor q.smooth_r (Eventually.of_forall q.odd_r)
  obtain ⟨U,hU,hu⟩ := Turn.odd_factor q.smooth_d (Eventually.of_forall q.odd_d)
  let L := fun w => deriv q.d 0 + w^2 * U w
  have hL : ContinuousAt L 0 := continuousAt_const.add ((continuousAt_id.pow 2).mul hU.continuousAt)
  have hn : L 0 ≠ 0 := by simpa [L] using hd.ne'
  refine ⟨fun w => (P w - U w/6) / L w^3,
    (hP.continuousAt.sub (hU.continuousAt.div_const 6)).div (hL.pow 3) (pow_ne_zero _ hn), ?_⟩
  filter_upwards [he, hu, hL.eventually_ne hn] with w hw hw' hLw
  have he' : q.d w = w * L w := by rw [hw']; unfold L; ring
  rw [hw, q.r_deriv, he', mul_pow]
  field_simp
  unfold L
  ring

end Profile

theorem ratio_cont {x : ℝ} (hx : x ∈ Ioc 0 (τ E)) :
    ContinuousWithinAt v.z (Icc 0 (τ E)) x := by
  have h := v.branches (v.X_regular hx)
  have h₁ : ContinuousAt (fun y => speed v.f (E,y)) (v.X x) :=
    (continuousAt_const.mul h.left.kinetic.continuousAt).sqrt
  have h₂ : ContinuousAt (fun y => speed v.g (E,y)) (v.X x) :=
    (continuousAt_const.mul h.right.kinetic.continuousAt).sqrt
  exact ((h₁.sub h₂).div (h₁.add h₂) (add_pos h.left.positive h.right.positive).ne').comp_continuousWithinAt
    (v.X_cont x (Ioc_subset_Icc_self hx))

/-- Cubic remainder continuous up to both the launch and the turn. -/
theorem expansion (q : v.Profile) :
    ∃ W : ℝ → ℝ, ContinuousOn W (Icc 0 (τ E)) ∧
      ∀ x ∈ Ioc 0 (τ E), v.z x = x/6 + x^3 * W x := by
  obtain ⟨F,hc,he⟩ := q.cubic
  let w := fun x => Real.sqrt (v.h - v.X x)
  have cw : ContinuousOn w (Icc 0 (τ E)) := (continuousOn_const.sub v.X_cont).sqrt
  have h₀ : w 0 = 0 := by
    have hh := v.XT (right_mem_Icc.mpr v.pos.le)
    rw [v.stop] at hh
    simp [w, hh]
  have hw {x : ℝ} (hx : x ∈ Ioc 0 (τ E)) : 0 < w x ∧ v.offset (w x) = v.X x := by
    have hpos := sub_pos.mpr (v.X_regular hx).2
    refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
    unfold offset w
    rw [Real.sq_sqrt hpos.le, sub_sub_cancel]
  let W := fun x => if x = 0 then F 0 else (v.z x - x/6) / x^3
  have hident (x : ℝ) (hx : x ∈ Ioc 0 (τ E)) : v.z x = x/6 + x^3 * W x := by
    unfold W
    rw [ite_eq_right hx.1.ne', mul_div_cancel₀ _ (pow_ne_zero 3 hx.1.ne')]
    ring
  refine ⟨W, ?_, hident⟩
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hpos
  · have hm : Tendsto w (𝓝[Icc 0 (τ E)] 0) (𝓝 0) := by
      simpa only [h₀] using (cw 0 hx).tendsto
    have hc' : ContinuousWithinAt (fun t => F (w t)) (Icc 0 (τ E)) 0 := by
      rw [← h₀] at hc
      exact hc.comp_continuousWithinAt (cw 0 hx)
    apply hc'.congr_of_eventuallyEq _ (by simp [W, h₀])
    filter_upwards [self_mem_nhdsWithin, hm.eventually he,
      hm.eventually (eventually_nhdsWithin_iff.mp q.values)] with y hy he' hv
    rcases hy.1.eq_or_lt with rfl | hp
    · simp [W, h₀]
    have hi : y ∈ Ioc 0 (τ E) := ⟨hp,hy.2⟩
    obtain ⟨hz,ht⟩ := hv (hw hi).1
    rw [(hw hi).2] at hz ht
    rw [← hz, ← ht, v.TX hy] at he'
    change v.z y = y/6 + y^3 * F (w y) at he'
    exact mul_left_cancel₀ (pow_ne_zero 3 hp.ne') (add_left_cancel ((hident y hi).symm.trans he'))
  · have h := ((v.ratio_cont ⟨hpos,hx.2⟩).sub (continuousWithinAt_id.div_const 6)).div
      (continuousWithinAt_id.pow 3) (pow_ne_zero 3 hpos.ne')
    apply h.congr_of_eventuallyEq _ (by simp [W,hpos.ne'])
    filter_upwards [(eventually_gt_nhds hpos).filter_mono nhdsWithin_le_nhds] with y hy
    simp [W,hy.ne']

/-- An ordinary physical excursion gives the full arc for a direct
cubic comparison, including the two response laws and turn expansion. -/
def arc (hy : DX v.Y (E,v.out v.h) = 0)
    (hyy : iteratedDeriv 2 (fun t => v.Y (E,t)) (v.out v.h) < 0)
    (hv : DX v.V (E,v.out v.h) ≠ 0) : Cubic.Arc M E :=
  v.arcOfExpansion (v.expansion (v.profile_exists hy hyy hv).some)

end Traversal
end
end FourCycles.Response
