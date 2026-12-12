module

public import FourCycles.CubicPrimitive
public import FourCycles.CubicModelLeg
public import FourCycles.MeasuredCurve

@[expose] public section

/-!
# An analytic kinetic family for a comparison model

Use the auxiliary height r and the untransformed signed velocity as
the parameter along a trajectory. In these coordinates the kinetic
equation is regular through the turn and at a positive section pole.
-/

noncomputable section

namespace FourCycles.Cubic.ModelFlight

open Set Filter
open scoped Topology ContDiff

def safe (f : ℝ → ℝ) (y : ℝ) := ∀ x ∈ uIcc 0 y, 0 < f x

theorem safe_near {f : ℝ → ℝ} {y : ℝ} (hf : Continuous f) (h : safe f y) :
    ∀ᶠ u in 𝓝 y, safe f u := by
  obtain ⟨l, r, ⟨hl, hr⟩, hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hf.continuousAt.eventually_const_lt (h _ right_mem_uIcc))
  filter_upwards [Ioo_mem_nhds hl hr] with u hu
  intro x hx
  rcases mem_uIcc.mp hx with hx | hx
  · rcases le_total x y with hxy | hxy
    · exact h _ (mem_uIcc.mpr (Or.inl ⟨hx.1, hxy⟩))
    · exact hw ⟨hl.trans_le hxy, hx.2.trans_lt hu.2⟩
  · rcases le_total y x with hxy | hxy
    · exact h _ (mem_uIcc.mpr (Or.inr ⟨hxy, hx.2⟩))
    · exact hw ⟨hu.1.trans_le hx.1, hxy.trans_lt hr⟩

namespace Polynomial

variable {q : Polynomial} {u r : ℝ}

theorem ready.safeA (hr : q.ready r) : safe q.a r := by
  rw [safe, uIcc_of_le hr.1]
  exact hr.2

theorem phase_deriv (h : safe q.a r) : HasDerivAt q.phase (1 / q.a r) r := by
  refine intervalIntegral.integral_hasDerivAt_right
    ((continuousOn_const.div q.a_cont.continuousOn (fun x hx => (h x hx).ne')).intervalIntegrable) ?_ ?_
  · exact (measurable_const.div q.a_cont.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact continuousAt_const.div q.a_cont.continuousAt (h _ right_mem_uIcc).ne'

theorem phase_inj (q : Polynomial) : InjOn q.phase {x | safe q.a x} := by
  apply StrictMonoOn.injOn
  intro x hx y hy hxy
  have hv (u : ℝ) (hu : u ∈ Icc x y) : safe q.a u := by
    intro z hz
    rcases mem_uIcc.mp hz with hz | hz
    · exact hy z (mem_uIcc.mpr (Or.inl ⟨hz.1, hz.2.trans hu.2⟩))
    · exact hx z (mem_uIcc.mpr (Or.inr ⟨hu.1.trans hz.1, hz.2⟩))
  apply Excursion.rises hxy (fun u hu => (phase_deriv (hv u hu)).continuousAt.continuousWithinAt)
  intro u hu
  have he := hv u (Ioo_subset_Icc_self hu)
  rw [(phase_deriv he).deriv]
  exact one_div_pos.mpr (he _ right_mem_uIcc)

def inv (q : Polynomial) := Function.invFunOn q.phase {x | safe q.a x}

theorem inv_eq (hr : safe q.a r) : q.inv (q.phase r) = r := q.phase_inj.leftInvOn_invFunOn hr

theorem inv_local (hr : safe q.a r) :
    ContDiffAt ℝ ω q.inv (q.phase r) ∧ ∀ᶠ u in 𝓝 (q.phase r), safe q.a (q.inv u) ∧ q.phase (q.inv u) = u := by
  let x := (q.phase r, r)
  let F := fun p : ℝ × ℝ => q.phase p.2 - p.1
  have hf : ContDiffAt ℝ ω F x := ((phase_analytic hr).comp x contDiffAt_snd).sub contDiffAt_fst
  have hd : deriv (fun y => F (q.phase r, y)) r ≠ 0 := by
    change deriv (fun y => q.phase y - q.phase r) r ≠ 0
    rw [deriv_sub_const, (phase_deriv hr).deriv]
    exact one_div_ne_zero (hr _ right_mem_uIcc).ne'
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hi := Closure.Root.second_inv (hf.differentiableAt hn) hd
  let g := hf.implicitFunction hn hi
  have h₀ : g (q.phase r) = r := hf.implicitFunction_apply_self hn hi
  have hg : ContDiffAt ℝ ω g (q.phase r) := hf.contDiffAt_implicitFunction hn hi
  have he : ∀ᶠ u in 𝓝 (q.phase r), q.inv u = g u ∧ safe q.a (g u) ∧ q.phase (g u) = u := by
    have hl := hg.continuousAt.tendsto
    rw [h₀] at hl
    filter_upwards [hl.eventually (safe_near q.a_cont hr), hf.eventually_apply_implicitFunction hn hi]
      with u hu he
    have hv : q.phase (g u) = u := sub_eq_zero.mp (he.trans (sub_self _))
    exact ⟨(congrArg q.inv hv.symm).trans (inv_eq hu), hu, hv⟩
  refine ⟨hg.congr_of_eventuallyEq (he.mono (fun _ h => h.1)), ?_⟩
  filter_upwards [he] with u hu
  rw [hu.1]
  exact hu.2

theorem inv_deriv (hr : safe q.a r) : HasDerivAt q.inv (q.a r) (q.phase r) := by
  obtain ⟨hi, he⟩ := inv_local hr
  have hd : HasDerivAt q.phase (1 / q.a r) (q.inv (q.phase r)) := by rw [inv_eq hr]; exact phase_deriv hr
  simpa only [one_div, inv_inv] using
    HasDerivAt.of_local_left_inverse hi.continuousAt hd (one_div_ne_zero (hr _ right_mem_uIcc).ne')
      (he.mono (fun _ h => h.2))

def start (e : ℝ) := Real.sqrt (2 * e)
def level (q : Polynomial) (z : ℝ × ℝ) := q.ρ (start z.1) - q.ρ z.2
def Y (q : Polynomial) := q.inv ∘ q.level
def V (q : Polynomial) (z : ℝ × ℝ) := q.velocity (q.Y z) z.2

theorem start_smooth {e : ℝ} (he : 0 < e) : ContDiffAt ℝ ω start e := by
  unfold start
  fun_prop (disch := positivity)

theorem start_deriv {e : ℝ} (he : 0 < e) : HasDerivAt start (1 / start e) e := by
  apply (((hasDerivAt_id' e).const_mul 2).sqrt (by positivity)).congr_deriv
  unfold start
  ring

theorem start_eq {p : ℝ} (hp : 0 ≤ p) : start (p ^ 2 / 2) = p := by
  rw [start, show 2 * (p ^ 2 / 2) = p ^ 2 by ring, Real.sqrt_sq hp]

structure At (q : Polynomial) (z : ℝ × ℝ) : Prop where
  start_pos : 0 < z.1
  start_safe : safe q.f (start z.1)
  safeU : safe q.f z.2
  safeY : safe q.a (q.Y z)
  level_eq : q.phase (q.Y z) = q.level z
  den_pos : 0 < q.den (q.Y z) z.2

namespace At
variable {z : ℝ × ℝ} (h : q.At z)
include h

theorem level_smooth : ContDiffAt ℝ ω q.level z := by
  have he : ContDiffAt ℝ ω (fun p : ℝ × ℝ => start p.1) z :=
    (start_smooth h.start_pos).comp z contDiffAt_fst
  have hh := (ρ_analytic h.start_safe).comp z he
  exact hh.sub ((ρ_analytic h.safeU).comp z contDiffAt_snd)

theorem inv_smooth : ContDiffAt ℝ ω q.inv (q.level z) := by
  rw [← h.level_eq]
  exact (inv_local h.safeY).1

theorem Y_smooth : ContDiffAt ℝ ω q.Y z := h.inv_smooth.comp z h.level_smooth

theorem V_smooth : ContDiffAt ℝ ω q.V z := by
  have hy := h.Y_smooth
  have hn := h.den_pos.ne'
  unfold V velocity den a
  fun_prop (disch := exact hn)

theorem near : ∀ᶠ u in 𝓝 z, q.At u := by
  have hs := ((start_smooth h.start_pos).comp z contDiffAt_fst).continuousAt.tendsto
  have h₁ : ContinuousAt (fun w : ℝ × ℝ => q.den (q.Y w) w.2) z :=
    continuousAt_const.sub ((continuousAt_const.mul h.Y_smooth.continuousAt).mul continuousAt_snd)
  have h₂ := (inv_local h.safeY).2
  rw [h.level_eq] at h₂
  filter_upwards [continuousAt_fst.eventually_const_lt h.start_pos,
    hs.eventually (safe_near q.f_cont h.start_safe),
    continuousAt_snd.tendsto.eventually (safe_near q.f_cont h.safeU),
    h.level_smooth.continuousAt.tendsto.eventually h₂, h₁.eventually_const_lt h.den_pos]
    with w hp hp' hu he hd
  exact ⟨hp, hp', hu, he.1, he.2, hd⟩

theorem Y_velocity : HasDerivAt (fun u => q.Y (z.1, u)) (-q.a (q.Y z) * z.2 / q.f z.2) z.2 := by
  have hi := inv_deriv h.safeY
  rw [h.level_eq] at hi
  have hf : HasDerivAt (fun u => q.level (z.1, u)) (-(z.2 / q.f z.2)) z.2 :=
    (ρ_deriv h.safeU).const_sub (q.ρ (start z.1))
  exact (hi.comp z.2 hf).congr_deriv (by ring)

theorem V_velocity : HasDerivAt (fun u => q.V (z.1, u))
    ((q.a (q.Y z) + q.b (q.Y z) * q.V z) * q.den (q.Y z) z.2 / q.f z.2) z.2 := by
  have hf := h.safeU _ right_mem_uIcc
  have hd := h.den_pos
  have hu := h.Y_velocity
  have ha := ((q.a_deriv (q.Y z)).comp z.2 hu).mul (hasDerivAt_id' z.2)
  have hb := (((hu.const_mul q.d).mul (hasDerivAt_id' z.2))).const_sub q.A
  apply (ha.div hb hd.ne').congr_deriv
  change ((_ * z.2 + q.a (q.Y z) * 1) * q.den (q.Y z) z.2 - q.a (q.Y z) * z.2 * _) /
    q.den (q.Y z) z.2 ^ 2 = _
  unfold V velocity
  field_simp
  unfold k a den b f
  ring

theorem DX_Y : Response.DX q.Y z = -q.a (q.Y z) * z.2 / q.f z.2 :=
  (Response.derivative_DX h.Y_smooth).unique h.Y_velocity

theorem DX_V : Response.DX q.V z =
    (q.a (q.Y z) + q.b (q.Y z) * q.V z) * q.den (q.Y z) z.2 / q.f z.2 :=
  (Response.derivative_DX h.V_smooth).unique h.V_velocity

theorem dynamics :
    Response.DX (Response.energy q.V) z = (-q.a (q.Y z) - q.b (q.Y z) * q.V z) * Response.DX q.Y z := by
  have hh := (Response.derivative_DX ((h.V_smooth.pow 2).div_const 2)).unique
    ((h.V_velocity.pow 2).div_const 2)
  change Response.DX (Response.energy q.V) z = _ at hh
  rw [hh, h.DX_Y]
  have hf := h.safeU _ right_mem_uIcc
  have hd := h.den_pos
  dsimp [V, velocity]
  field_simp
  ring

theorem kinetic : Response.Kinetic q.Y q.V q.b (-q.a) z :=
  ⟨h.Y_smooth, h.V_smooth, h.near.mono (fun _ h => h.dynamics)⟩

end At

def heightPoly (q : Polynomial) (r v : ℝ) :=
  q.a r ^ 2 + q.a r * q.b r * v + q.k r * v ^ 2 + q.d * v ^ 3

theorem heightPoly_eq {x : ℝ} (hx : q.R x = r) (u : ℝ) : q.P.value x u = q.heightPoly r u := by
  simp only [P, Velocity.Coefficients.value, heightPoly, hx]

@[simp] theorem heightPoly_zero (q : Polynomial) (u : ℝ) : q.heightPoly 0 u = q.f u :=
  (heightPoly_eq q.R_zero u).symm.trans (q.P_zero u)

namespace At
variable {z : ℝ × ℝ} (h : q.At z)
include h

theorem Y_energy : HasDerivAt (fun e => q.Y (e, z.2)) (q.a (q.Y z) / q.f (start z.1)) z.1 := by
  have hi := inv_deriv h.safeY
  rw [h.level_eq] at hi
  have hf : HasDerivAt (fun e => q.level (e, z.2)) (1 / q.f (start z.1)) z.1 := by
    apply (((ρ_deriv h.start_safe).comp z.1 (start_deriv h.start_pos)).sub_const (q.ρ z.2)).congr_deriv
    have he : 0 < start z.1 := Real.sqrt_pos.mpr (mul_pos two_pos h.start_pos)
    have hv := h.start_safe _ right_mem_uIcc
    field_simp
  exact (hi.comp z.1 hf).congr_deriv (by ring)

theorem V_energy : HasDerivAt (fun e => q.V (e, z.2))
    ((q.k (q.Y z) + q.d * q.V z) * q.V z / q.f (start z.1)) z.1 := by
  have hf := h.start_safe _ right_mem_uIcc
  have hd := h.den_pos
  have hu := h.Y_energy
  have ha := ((q.a_deriv (q.Y z)).comp z.1 hu).mul_const z.2
  have hb := (((hu.const_mul q.d).mul_const z.2)).const_sub q.A
  apply (ha.div hb hd.ne').congr_deriv
  change (_ * q.den (q.Y z) z.2 - q.a (q.Y z) * z.2 * _) / q.den (q.Y z) z.2 ^ 2 = _
  unfold V velocity
  field_simp
  ring

theorem column :
    Response.column q.Y q.V q.b (-q.a) z = q.heightPoly (q.Y z) (q.V z) / q.f (start z.1) := by
  have hh := (Response.derivative_D ((h.V_smooth.pow 2).div_const 2)).unique
    ((h.V_energy.pow 2).div_const 2)
  change Response.D (Response.energy q.V) z = _ at hh
  rw [Response.column, hh, (Response.derivative_D h.Y_smooth).unique h.Y_energy]
  dsimp [heightPoly]
  ring

theorem transverse (hu : z.2 ≠ 0) : Response.DX q.Y z ≠ 0 := by
  rw [h.DX_Y]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (h.safeY _ right_mem_uIcc).ne') hu)
    (h.safeU _ right_mem_uIcc).ne'

theorem turn (hu : z.2 = 0) : q.V z = 0 ∧ Response.DX q.Y z = 0 ∧ 0 < Response.DX q.V z := by
  have hv : q.V z = 0 := by simp [V, velocity, hu]
  refine ⟨hv, by rw [h.DX_Y, hu, mul_zero, zero_div], ?_⟩
  rw [h.DX_V, hv, mul_zero, add_zero]
  exact div_pos (mul_pos (h.safeY _ right_mem_uIcc) h.den_pos) (h.safeU _ right_mem_uIcc)

end At

end Polynomial
end FourCycles.Cubic.ModelFlight
