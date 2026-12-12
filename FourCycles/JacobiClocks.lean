module

public import FourCycles.JacobiIncoming
public import Mathlib.Analysis.Calculus.LHopital

@[expose] public section

/-!
# Equal-height visits and moving Jacobi columns (Lemmas 15.4 and 15.6)

The argument differentiates the two visits with respect to their
separation in time. Ratios of the Jacobi columns to the velocity give
the inward logarithmic derivatives at the turn. All derivatives in
the cut time are taken on the open interval.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter
open scoped Topology

variable {tE tiEE teEE T : ℝ}

/-- The two visits have elapsed times `s(t)` and `s(t)+t`. -/
structure Visits (i : SingularFlight tE tiEE) (T : ℝ) where
  s : ℝ → ℝ
  Y : ℝ → ℝ
  W : ℝ → ℝ
  duration : T = i.C.t
  cont : ContinuousOn s (Icc 0 T)
  diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ s t
  turn : s 0 = i.C.τ
  launch : s T = 0
  out : ∀ t ∈ Ioo 0 T, s t ∈ Ioo 0 i.C.τ
  back : ∀ t ∈ Ioo 0 T, s t+t ∈ Ioo i.C.τ T
  meet : ∀ t ∈ Ioo 0 T, Y (s t) = Y (s t+t)
  height : ∀ x ∈ Ioo 0 T, HasDerivAt Y (i.vel x) x
  force : ∀ x ∈ Ioo 0 T, HasDerivAt i.vel (-i.vel x-W (Y x)) x

namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

def r (t : ℝ) := a.s t + t

def p := i.vel ∘ a.s

def n := - (i.vel ∘ a.r)

def u := a.n / a.p

def drop := a.p^2 - a.n^2

include a in
theorem duration_pos : 0 < T := a.duration.symm ▸ i.C.t_pos

theorem out_mem {t : ℝ} (ht : t ∈ Ioo 0 T) : a.s t ∈ Ioo 0 i.C.t :=
  ⟨(a.out _ ht).1, (a.out _ ht).2.trans i.C.turn.2⟩

theorem back_mem {t : ℝ} (ht : t ∈ Ioo 0 T) : a.r t ∈ Ioo 0 i.C.t :=
  ⟨i.C.turn.1.trans (a.back _ ht).1, (a.back _ ht).2.trans_eq a.duration⟩

theorem r_end : a.r T = i.C.t := by rw [r, a.launch, zero_add, a.duration]

theorem closed {t : ℝ} (ht : t ∈ Icc 0 T) :
    a.s t ∈ Icc 0 i.C.t ∧ a.r t ∈ Icc 0 i.C.t := by
  rcases ht.1.eq_or_lt with rfl | hl
  · simp only [r, a.turn, add_zero]
    exact ⟨Ioo_subset_Icc_self i.C.turn, Ioo_subset_Icc_self i.C.turn⟩
  rcases ht.2.eq_or_lt with rfl | hu
  · rw [a.launch, a.r_end]
    exact ⟨⟨le_rfl, i.C.t_pos.le⟩, ⟨i.C.t_pos.le, le_rfl⟩⟩
  exact ⟨Ioo_subset_Icc_self (a.out_mem ⟨hl, hu⟩), Ioo_subset_Icc_self (a.back_mem ⟨hl, hu⟩)⟩

theorem ends : a.p T = i.C.U 0 ∧ a.n T = i.C.V i.C.t := by
  simp [p, n, SingularFlight.vel, a.launch, a.r_end, i.C.launch, i.C.finish]

theorem positive {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 < a.p t ∧ 0 < a.n t := by
  rcases ht.2.eq_or_lt with rfl | hu
  · rw [a.ends.1, a.ends.2]
    exact ⟨i.C.launch_pos, i.C.finish_pos⟩
  have h := a.out _ ⟨ht.1, hu⟩
  have h' := a.back _ ⟨ht.1, hu⟩
  exact ⟨sub_pos.mpr (i.C.outgoing _ ⟨h.1.le, h.2⟩),
    neg_pos.mpr (sub_neg.mpr (i.C.returning _ ⟨h'.1, (h'.2.trans_eq a.duration).le⟩))⟩

theorem r_cont : ContinuousOn a.r (Icc 0 T) := a.cont.add continuousOn_id

theorem p_cont : ContinuousOn a.p (Icc 0 T) :=
  (i.C.uCont.sub i.C.vCont).comp a.cont (fun _ ht => (a.closed ht).1)

theorem n_cont : ContinuousOn a.n (Icc 0 T) :=
  ((i.C.uCont.sub i.C.vCont).comp a.r_cont (fun _ ht => (a.closed ht).2)).neg

theorem times {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.s (-a.n t / (a.p t + a.n t)) t ∧
    HasDerivAt a.r (a.p t / (a.p t + a.n t)) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  have hsum := (add_pos hp hn).ne'
  have hs := (a.diff _ ht).hasDerivAt
  have hr : HasDerivAt a.r (deriv a.s t + 1) t := hs.add (hasDerivAt_id t)
  have heq : a.Y ∘ a.s =ᶠ[𝓝 t] a.Y ∘ a.r := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    exact a.meet _ hz
  have h₁ := (a.height (a.s t) ⟨(a.out_mem ht).1, (a.out_mem ht).2.trans_eq a.duration.symm⟩).comp t hs
  have h₂ := (a.height (a.r t) ⟨(a.back_mem ht).1, (a.back_mem ht).2.trans_eq a.duration.symm⟩).comp t hr
  have h := h₁.unique (h₂.congr_of_eventuallyEq heq)
  have hv : i.vel (a.r t) = -a.n t := by simp [n]
  change a.p t * deriv a.s t = i.vel (a.r t) * (deriv a.s t + 1) at h
  rw [hv] at h
  constructor
  · convert! hs using 1
    rw [div_eq_iff hsum]
    linarith only [h]
  · convert! hr using 1
    rw [div_eq_iff hsum]
    linarith only [h]

theorem speeds {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.p ((a.p t + a.W (a.Y (a.s t)))*a.n t/(a.p t+a.n t)) t ∧
    HasDerivAt a.n ((-a.n t + a.W (a.Y (a.s t)))*a.p t/(a.p t+a.n t)) t := by
  have hp := (a.force (a.s t) ⟨(a.out_mem ht).1, (a.out_mem ht).2.trans_eq a.duration.symm⟩).comp t (a.times ht).1
  have hn := ((a.force (a.r t) ⟨(a.back_mem ht).1, (a.back_mem ht).2.trans_eq a.duration.symm⟩).comp t (a.times ht).2).neg
  constructor
  · convert! hp using 1
    simp only [p, Function.comp_apply]
    ring
  · convert! hn using 1
    rw [a.meet _ ht]
    simp only [n, r, Function.comp_apply, Pi.neg_apply]
    ring

theorem drop_cont : ContinuousOn a.drop (Icc 0 T) := (a.p_cont.pow 2).sub (a.n_cont.pow 2)

theorem drop_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt a.drop (2*a.p t*a.n t) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  convert! ((a.speeds ht).1.pow 2).sub ((a.speeds ht).2.pow 2) using 1
  field_simp
  ring

theorem loss {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 < a.drop t := by
  have hm : StrictMonoOn a.drop (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) a.drop_cont
    rw [interior_Icc]
    intro x hx
    obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self hx)
    rw [(a.drop_deriv hx).deriv]
    positivity
  have h₀ : a.drop 0 = 0 := by simp [drop, p, n, r]
  rw [← h₀]
  exact hm ⟨le_rfl, a.duration_pos.le⟩ (Ioc_subset_Icc_self ht) ht.1

theorem ratio_mem {t : ℝ} (ht : t ∈ Ioc 0 T) : a.u t ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hp, hn⟩ := a.positive ht
  have h := a.loss ht
  change 0 < a.p t ^2 - a.n t ^2 at h
  exact ⟨div_pos hn hp, (div_lt_one hp).mpr ((sq_lt_sq₀ hn.le hp.le).mp (sub_pos.mp h))⟩

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

def F (t : ℝ) := 4*i.C.ρ*i.J (1/2)*Real.exp (-a.s t)/a.drop t

def A (t : ℝ) := i.aTurn + 4*i.J (1/2)*(i.C.V (a.s t)/a.p t)

def h (t : ℝ) := i.hTurn + 4*i.J (1/2)*(i.C.U (a.r t)/a.n t)

def N := a.A - a.h

theorem terminal : a.A T = i.aTurn ∧ a.h T = i.hTurn ∧ a.N T = -deriv i.J (1/2) := by
  have he : a.A T = i.aTurn := by simp [A, a.launch, i.C.launch]
  have he' : a.h T = i.hTurn := by simp [h, a.r_end, i.C.finish]
  refine ⟨he, he', ?_⟩
  rw [N, Pi.sub_apply, he, he', SingularFlight.aTurn, SingularFlight.hTurn]
  ring

theorem inequality {t : ℝ} (ht : t ∈ Ioc 0 T) : a.n t < a.p t :=
  (div_lt_one (a.positive ht).1).mp (a.ratio_mem ht).2

theorem u_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.u (-a.u t + a.W (a.Y (a.s t))*(a.p t-a.n t)/a.p t^2) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  convert! (a.speeds ht).2.div (a.speeds ht).1 hp.ne' using 1
  simp only [u, Pi.div_apply]
  field_simp
  ring

theorem exterior {t : ℝ} (ht : t ∈ Ioo 0 T) (hw : 0 < a.W (a.Y (a.s t))) :
    -a.u t < deriv a.u t := by
  rw [(a.u_deriv ht).deriv]
  have h := Ioo_subset_Ioc_self ht
  exact lt_add_of_pos_right _ (div_pos (mul_pos hw (sub_pos.mpr (a.inequality h)))
    (sq_pos_of_pos (a.positive h).1))

theorem F_pos {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 < a.F t := by
  have hρ : 0 < i.C.ρ := i.C.positive
  have hj : 0 < i.J (1/2) := i.rate.pos (by norm_num)
  have hd := a.loss ht
  unfold F
  positivity

theorem F_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.F (-Cut.w (a.u t)*a.F t) t := by
  have h := Ioo_subset_Ioc_self ht
  obtain ⟨hp, hn⟩ := a.positive h
  have hd : 0 < a.p t^2-a.n t^2 := a.loss h
  have hlt := sub_pos.mpr (a.inequality h)
  convert! (((a.times ht).1.neg.exp.const_mul (4*i.C.ρ*i.J (1/2))).div
    (a.drop_deriv ht) (a.loss h).ne') using 1
  simp only [Pi.neg_apply, F, drop, Pi.sub_apply, Pi.pow_apply, u, Pi.div_apply, Cut.w]
  field_simp
  ring

theorem A_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt a.A (-a.F t*Cut.θ (a.u t)) t := by
  have h := Ioo_subset_Ioc_self ht
  obtain ⟨hp, hn⟩ := a.positive h
  have hd : 0 < a.p t^2-a.n t^2 := a.loss h
  have hvel : i.C.U (a.s t)-i.C.V (a.s t) = a.p t := rfl
  have h₁ := (i.C.velocity_deriv (a.out_mem ht)
    (sub_ne_zero.mp (hvel.symm ▸ hp.ne'))).1
  convert! (((h₁.comp t (a.times ht).1).const_mul (4*i.J (1/2))).const_add i.aTurn) using 1
  simp only [hvel, F, drop, Pi.sub_apply, Pi.pow_apply, u, Pi.div_apply, Cut.θ]
  field_simp
  ring

theorem h_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.h (-(a.F t * Cut.base t^3 * (1-a.u t)/a.u t^2)) t := by
  have hm := Ioo_subset_Ioc_self ht
  obtain ⟨hp, hn⟩ := a.positive hm
  have hd : 0 < a.p t^2-a.n t^2 := a.loss hm
  have hv : ∀ u, i.C.U (a.r u)-i.C.V (a.r u) = -a.n u := by
    intro u; simp [n, SingularFlight.vel]
  have h₁ := (i.C.velocity_deriv (a.back_mem ht)
    (sub_ne_zero.mp ((hv t).symm ▸ neg_ne_zero.mpr hn.ne'))).2
  have he : Real.exp (-a.r t) = Real.exp (-a.s t) * Cut.base t^3 := by
    rw [Cut.base, ← Real.exp_nat_mul, ← Real.exp_add]
    unfold r
    congr 1
    ring
  have hder := ((h₁.comp t (a.times ht).2).const_mul (4*i.J (1/2))).const_sub i.hTurn
  have hfun : a.h = fun u => i.hTurn - 4*i.J (1/2) * (i.C.U/(i.C.U-i.C.V)) (a.r u) := by
    funext u
    simp only [h, Pi.div_apply, Pi.sub_apply, hv, div_neg, mul_neg, sub_neg_eq_add]
  rw [hfun]
  convert! hder using 1
  simp only [hv, he, F, drop, Pi.sub_apply, Pi.pow_apply, u, Pi.div_apply]
  field_simp
  ring

theorem N_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.N (-a.F t * Cut.ψ (Cut.base t) (a.u t)) t := by
  convert! (a.A_deriv ht).sub (a.h_deriv ht) using 1
  unfold Cut.θ Cut.ψ
  ring

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  (a : Visits i T) (b : Visits e T)

theorem A_cont : ContinuousOn a.A (Ioc 0 T) := by
  have hc := i.C.vCont.comp a.cont (fun _ hx => (a.closed hx).1)
  exact continuousOn_const.add (continuousOn_const.mul
    ((hc.mono Ioc_subset_Icc_self).div (a.p_cont.mono Ioc_subset_Icc_self)
      (fun _ hx => (a.positive hx).1.ne')))

theorem h_cont : ContinuousOn a.h (Ioc 0 T) := by
  have hc := i.C.uCont.comp a.r_cont (fun _ hx => (a.closed hx).2)
  exact continuousOn_const.add (continuousOn_const.mul
    ((hc.mono Ioc_subset_Icc_self).div (a.n_cont.mono Ioc_subset_Icc_self)
      (fun _ hx => (a.positive hx).2.ne')))

def clock : Cut.Clock T where
  u := a.u
  F := a.F
  a := a.A
  uCont := (a.n_cont.mono Ioc_subset_Icc_self).div (a.p_cont.mono Ioc_subset_Icc_self)
    (fun _ hx => (a.positive hx).1.ne')
  fCont := (continuousOn_const.mul (a.cont.neg.rexp.mono Ioc_subset_Icc_self)).div
    (a.drop_cont.mono Ioc_subset_Icc_self) (fun _ ht => (a.loss ht).ne')
  aCont := a.A_cont
  speed := fun _ ht => a.ratio_mem ht
  pos := fun _ ht => a.F_pos ht
  diff := fun _ ht => (a.u_deriv ht).differentiableAt
  fEq := fun _ ht => a.F_deriv ht
  aEq := fun _ ht => a.A_deriv ht

def cut := fun (hlim : Tendsto (fun t => a.N t+1/3-3*(1-Cut.base t)^3*a.F t) (𝓝[>] 0) (𝓝 0)) =>
  (⟨a.clock, a.N, a.A_cont.sub a.h_cont, fun _ ht => a.N_deriv ht, hlim⟩ : Cut.CutPair T)

def returning : ReturnCut T where
  clock := a.clock
  time := a.r
  cont := a.r_cont.mono Ioc_subset_Icc_self
  endTime := a.r_end.trans a.duration.symm
  derivTime := by
    intro t ht
    obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
    convert! (a.times ht).2 using 1
    change 1/(1+a.n t/a.p t) = _
    field_simp

theorem terminal_match (h₀ : i.C.U 0 = e.C.U 0) (h₁ : i.C.V i.C.t = e.C.V e.C.t) :
    a.u T = b.u T ∧ a.F T/b.F T = i.J (1/2)/e.J (1/2) := by
  have hp : a.p T = b.p T := by rw [a.ends.1, b.ends.1, h₀]
  have hn : a.n T = b.n T := by rw [a.ends.2, b.ends.2, h₁]
  have he : a.drop T = b.drop T := by simp only [drop, Pi.sub_apply, Pi.pow_apply, hp, hn]
  have ht := b.loss ⟨b.duration_pos, le_rfl⟩
  have hj : 0 < e.J (1/2) := e.rate.pos (by norm_num)
  have hE := i.tE_pos
  constructor
  · simp only [u, Pi.div_apply, hp, hn]
  · simp only [F, a.launch, b.launch, he, i.wronskian, e.wronskian, neg_zero, Real.exp_zero, mul_one]
    field_simp

/-- At a common speed ratio this factor is independent of the flight. -/
def factor (t u : ℝ) := 4/tE*Real.exp t*u^2/(1-u^2)

theorem kinetic_weight {t : ℝ} (ht : t ∈ Ioc 0 T) :
    a.F t * i.kinetic (a.r t) = factor (tE := tE) t (a.u t) * i.J (1/2) := by
  obtain ⟨hp, hn⟩ := a.positive ht
  have he := i.tE_pos
  have hd : 0 < a.p t^2-a.n t^2 := a.loss ht
  have hvel : i.vel (a.r t) = -a.n t := by simp [n]
  unfold F SingularFlight.kinetic factor
  rw [hvel, i.wronskian, r, Real.exp_add, Real.exp_neg]
  simp only [u, Pi.div_apply, drop, Pi.sub_apply, Pi.pow_apply]
  field_simp

end Visits

/-- Continuity forces equality at the switch itself. -/
theorem Cut.OneSwitch.meet {a b : Cut.Clock T} (p : Cut.OneSwitch a b) :
    a.u p.time = b.u p.time := by
  have hc : ContinuousAt (a.u-b.u) p.time :=
    (a.uCont.sub b.uCont).continuousAt (Ioc_mem_nhds p.atTime.1 p.atTime.2)
  have he : (a.u-b.u) p.time ≤ 0 := by
    apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio p.time)))
    filter_upwards [Ioo_mem_nhdsLT p.atTime.1] with t ht
    exact sub_nonpos.mpr (p.before t ht).le
  have he' : 0 ≤ (a.u-b.u) p.time := by
    apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi p.time)))
    filter_upwards [Ioo_mem_nhdsGT p.atTime.2] with t ht
    exact sub_nonneg.mpr (p.after t ht)
  exact sub_eq_zero.mp (le_antisymm he he')

/-- The switch and matching endpoints give the hypotheses of the
return-leg argument in Lemma 15.5. -/
def Visits.switch {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (a : Visits i e.C.t) (b : Visits e e.C.t) (sw : Cut.OneSwitch a.clock b.clock)
    (hstrict : ∃ t ∈ Ioo sw.time e.C.t, b.u t < a.u t)
    (h₀ : i.C.U 0 = e.C.U 0) (h₁ : i.C.V i.C.t = e.C.V e.C.t) : ReturningSwitch i e where
  inner := a.returning
  outer := b.returning
  sw := sw
  strictOrder := hstrict
  onInner := ⟨(a.back _ sw.atTime).1, (a.back _ sw.atTime).2.trans_eq a.duration⟩
  onOuter := b.back _ sw.atTime
  factor := factor (tE := tE) sw.time (a.u sw.time)
  factorPos := by
    have hu := a.ratio_mem (Ioo_subset_Ioc_self sw.atTime)
    have hh := sub_pos.mpr (pow_lt_one₀ hu.1.le hu.2 (by norm_num : 2 ≠ 0))
    have he := i.tE_pos
    unfold factor
    positivity
  innerWeight := a.kinetic_weight (Ioo_subset_Ioc_self sw.atTime)
  outerWeight := by
    have h := b.kinetic_weight (Ioo_subset_Ioc_self sw.atTime)
    have hu : a.u sw.time = b.u sw.time := sw.meet
    rwa [← hu] at h
  endRatio := (a.terminal_match b h₀ h₁).2


/-! ## The first terms at an ordinary turn -/

namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

def L := a.p + a.n

def W₀ := a.W (a.Y i.C.τ)

theorem turn_speed : i.vel i.C.τ = 0 := sub_eq_zero.mpr i.C.atTurn

theorem force_turn : a.W₀ = 2*i.J (1/2)*i.C.Y i.C.τ := by
  have hh := a.force _ ⟨i.C.turn.1, i.C.turn.2.trans_eq a.duration.symm⟩
  have h := i.speed_rate i.C.turn hh
  rw [turn_speed, i.C.r_turn] at h
  unfold W₀
  linarith only [h]

theorem force_pos : 0 < a.W₀ := by
  rw [a.force_turn]
  exact mul_pos (mul_pos (by norm_num) (i.rate.pos (by norm_num))) (i.C.y_pos (Ioo_subset_Icc_self i.C.turn))

theorem force_sq : a.W₀^2 = 4*i.C.ρ*i.J (1/2)*Real.exp (-i.C.τ) := by
  have hh := i.rate.eqRate _ (Ioo_subset_Icc_self i.C.turn)
  have hy := i.C.y_pos (Ioo_subset_Icc_self i.C.turn)
  rw [Columns.rate, i.C.r_turn, eq_div_iff (pow_ne_zero _ hy.ne')] at hh
  rw [a.force_turn]
  linear_combination 4*i.J (1/2)*hh

/-- The force along the trajectory has zero time derivative at the turn.
This follows from the equation for the columns. -/
theorem force_deriv {s : ℝ} (hs : s ∈ Ioo 0 i.C.t) :
    HasDerivAt (a.W ∘ a.Y) (i.C.a s * i.vel s) s := by
  have he : a.W ∘ a.Y =ᶠ[𝓝 s] -(i.C.U-i.C.V) - (deriv i.C.U-deriv i.C.V) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    have h := (a.force x ⟨hx.1, hx.2.trans_eq a.duration.symm⟩).unique
      ((i.C.uDiff _ hx).hasDerivAt.sub (i.C.vDiff _ hx).hasDerivAt)
    simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, SingularFlight.vel] at h ⊢
    linarith only [h]
  convert! ((((i.C.uDiff _ hs).hasDerivAt.sub (i.C.vDiff _ hs).hasDerivAt).neg.sub
    ((i.C.uEq _ hs).sub (i.C.vEq _ hs))).congr_of_eventuallyEq he) using 1
  unfold SingularFlight.vel
  ring

theorem total_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt a.L (a.W (a.Y (a.s t))) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  convert! (a.speeds ht).1.add (a.speeds ht).2 using 1
  field_simp
  ring

theorem turn_limit {f : ℝ → ℝ} (ht : 0 < T) (hc : ContinuousOn f (Icc 0 T)) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  refine (hc 0 ⟨le_rfl, ht.le⟩).mono_left (le_inf nhdsWithin_le_nhds ?_)
  exact le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT ht) Ioo_subset_Icc_self)

private theorem to_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem s_limit : Tendsto a.s (𝓝[>] 0) (𝓝 i.C.τ) := by
  simpa only [a.turn] using turn_limit a.duration_pos a.cont

theorem r_limit : Tendsto a.r (𝓝[>] 0) (𝓝 i.C.τ) := by
  simpa only [r, a.turn, add_zero] using turn_limit a.duration_pos a.r_cont

theorem W_limit : Tendsto (fun t => a.W (a.Y (a.s t))) (𝓝[>] 0) (𝓝 a.W₀) :=
  (a.force_deriv i.C.turn).continuousAt.tendsto.comp a.s_limit

theorem L_limit : Tendsto a.L (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousOn a.L (Icc 0 T) := a.p_cont.add a.n_cont
  have hz : a.L 0 = 0 := by simp [L, p, n, r]
  simpa only [hz] using turn_limit a.duration_pos hc

theorem drop_limit : Tendsto a.drop (𝓝[>] 0) (𝓝 0) := by
  have hz : a.drop 0 = 0 := by simp [drop, p, n, r]
  simpa only [hz] using turn_limit a.duration_pos a.drop_cont

theorem power_limit {f g : ℝ → ℝ} {k : ℕ} {l : ℝ} (hT : 0 < T) (hk : 0 < k)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t) (h₀ : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hg : Tendsto (fun t => g t / ((k:ℝ)*t^(k-1))) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun t => f t / t^k) (𝓝[>] 0) (𝓝 l) := by
  have h : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t : ℝ => t^k) ((k:ℝ)*t^(k-1)) t := by
    intro t _; exact hasDerivAt_pow k t
  exact HasDerivAt.lhopital_zero_right_on_Ioo hT hd h (fun t ht =>
    (mul_pos (Nat.cast_pos.mpr hk) (pow_pos ht.1 _)).ne') h₀
      (by simpa only [zero_pow hk.ne'] using to_zero.pow k) hg

private theorem first_limit {f g : ℝ → ℝ} {l : ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t) (h₀ : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 l)) : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 l) := by
  simpa only [pow_one] using power_limit (k := 1) (l := l) hT Nat.zero_lt_one hd h₀ (by simpa using hg)

theorem total_limit : Tendsto (fun t => a.L t / t) (𝓝[>] 0) (𝓝 a.W₀) :=
  first_limit a.duration_pos (fun _ ht => a.total_deriv ht) a.L_limit a.W_limit

theorem drop₂ : Tendsto (fun t => a.drop t/t^2) (𝓝[>] 0) (𝓝 0) := by
  apply power_limit a.duration_pos (by norm_num) (fun _ ht => a.drop_deriv ht) a.drop_limit
  have hl : Tendsto (fun t => a.L t / t * a.L t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using a.total_limit.mul a.L_limit
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
    have h := ht.1
    obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
    positivity
  · filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
    have h := ht.1
    obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, L, Pi.add_apply]
    field_simp
    nlinarith only [sq_nonneg (a.p t), sq_nonneg (a.n t), mul_nonneg hp.le hn.le]

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

theorem speeds_limit :
    Tendsto (fun t => a.p t/t) (𝓝[>] 0) (𝓝 (a.W₀/2)) ∧
    Tendsto (fun t => a.n t/t) (𝓝[>] 0) (𝓝 (a.W₀/2)) := by
  have hd : Tendsto (fun t => (a.p t - a.n t)/t) (𝓝[>] 0) (𝓝 0) := by
    have h := a.drop₂.div a.total_limit a.force_pos.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
    have h := ht.1
    obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
    simp only [L, drop, Pi.div_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
    field_simp
    ring
  constructor
  · have h := (a.total_limit.add hd).div_const 2
    rw [add_zero] at h
    refine h.congr' (.of_forall fun t => ?_)
    simp only [L, Pi.add_apply]
    ring
  · have h := (a.total_limit.sub hd).div_const 2
    rw [sub_zero] at h
    refine h.congr' (.of_forall fun t => ?_)
    simp only [L, Pi.add_apply]
    ring

theorem drop₃ : Tendsto (fun t => a.drop t/t^3) (𝓝[>] 0) (𝓝 (a.W₀^2/6)) := by
  apply power_limit a.duration_pos (by norm_num) (fun _ ht => a.drop_deriv ht) a.drop_limit
  have h := ((a.speeds_limit.1.mul a.speeds_limit.2).const_mul 2).div_const 3
  rw [show 2*(a.W₀/2*(a.W₀/2))/3 = a.W₀^2/6 by ring] at h
  refine h.congr' (.of_forall fun t => ?_)
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  ring

theorem F_limit : Tendsto (fun t => t^3*a.F t) (𝓝[>] 0) (𝓝 6) := by
  have hw := a.force_pos
  have h := (a.s_limit.neg.rexp.const_mul (4*i.C.ρ*i.J (1/2))).div
    a.drop₃ (by positivity)
  rw [← a.force_sq, show a.W₀^2 / (a.W₀^2/6) = 6 by field_simp] at h
  refine h.congr' (.of_forall fun t => ?_)
  simp only [Pi.div_apply, F, div_div_eq_mul_div]
  ring

theorem ratio_initial {e : SingularFlight tE teEE} (b : Visits e T) :
    Tendsto (a.F/b.F) (𝓝[>] 0) (𝓝 1) := by
  have h := a.F_limit.div b.F_limit (by norm_num)
  rw [div_self (by norm_num : (6:ℝ) ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  exact mul_div_mul_left _ _ (pow_ne_zero _ ht.1.ne')

theorem speed_gap : Tendsto (fun t => (a.p t-a.n t)/t^2) (𝓝[>] 0) (𝓝 (a.W₀/6)) := by
  have h := a.drop₃.div a.total_limit a.force_pos.ne'
  rw [show a.W₀^2/6 / a.W₀ = a.W₀/6 by have := a.force_pos; field_simp] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have ht' := ht.1
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  simp only [L, drop, Pi.div_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

/-- The two visits separate at opposite half-speeds from the turn. -/
theorem time_slope :
    Tendsto (fun t => (a.s t-i.C.τ)/t) (𝓝[>] 0) (𝓝 (-(1/2))) ∧
    Tendsto (fun t => (a.r t-i.C.τ)/t) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hg := (a.speeds_limit.2.neg).div a.total_limit a.force_pos.ne'
  rw [show -(a.W₀/2)/a.W₀ = -(1/2) by have := a.force_pos; field_simp] at hg
  have h₁ : Tendsto (fun t => (a.s t-i.C.τ)/t) (𝓝[>] 0) (𝓝 (-(1/2))) := by
    apply first_limit a.duration_pos (fun _ ht => (a.times ht).1.sub_const _)
      (by simpa only [sub_self] using a.s_limit.sub_const i.C.τ)
    refine hg.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
    obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
    have := ht.1
    simp only [Pi.div_apply, L, Pi.add_apply]
    field_simp
  refine ⟨h₁, ?_⟩
  have h := h₁.add_const 1
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  unfold r
  field_simp
  ring

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

private theorem shift_deriv {f s : ℝ → ℝ} {u d l : ℝ}
    (hd : HasDerivAt f d u) (h : Tendsto s (𝓝[>] 0) (𝓝 u))
    (hne : ∀ᶠ t in 𝓝[>] 0, s t ≠ u) (hs : Tendsto (fun t => (s t-u)/t) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun t => (f (s t)-f u)/t) (𝓝[>] 0) (𝓝 (d*l)) := by
  have ht : Tendsto s (𝓝[>] 0) (𝓝[≠] u) := tendsto_nhdsWithin_iff.mpr ⟨h, hne⟩
  refine (((hasDerivAt_iff_tendsto_slope.mp hd).comp ht).mul hs).congr' ?_
  filter_upwards [hne] with t ht'
  have hv := sub_ne_zero.mpr ht'
  simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul]
  field_simp

theorem out_slope {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d i.C.τ) :
    Tendsto (fun t => (f (a.s t)-f i.C.τ)/t) (𝓝[>] 0) (𝓝 (-d/2)) := by
  have he : ∀ᶠ t in 𝓝[>] 0, a.s t ≠ i.C.τ := by
    filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
    exact (a.out _ ht).2.ne
  convert! shift_deriv hd a.s_limit he a.time_slope.1 using 1
  congr 1
  ring

theorem back_slope {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d i.C.τ) :
    Tendsto (fun t => (f (a.r t)-f i.C.τ)/t) (𝓝[>] 0) (𝓝 (d/2)) := by
  have he : ∀ᶠ t in 𝓝[>] 0, a.r t ≠ i.C.τ := by
    filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
    exact (a.back _ ht).1.ne'
  convert! shift_deriv hd a.r_limit he a.time_slope.2 using 1
  congr 1
  ring

theorem total₂ : Tendsto (fun t => (a.L t - a.W₀*t)/t^2) (𝓝[>] 0) (𝓝 0) := by
  apply power_limit (g := fun t => a.W (a.Y (a.s t))-a.W₀) a.duration_pos (by norm_num)
  · intro t ht
    convert! (a.total_deriv ht).sub ((hasDerivAt_id t).const_mul a.W₀) using 1
    rw [mul_one]
  · simpa only [mul_zero, sub_zero] using a.L_limit.sub (to_zero.const_mul a.W₀)
  have hd := a.out_slope (a.force_deriv i.C.turn)
  rw [turn_speed, mul_zero, neg_zero, zero_div] at hd
  have h := hd.div_const 2
  rw [zero_div] at h
  refine h.congr' (.of_forall fun t => ?_)
  simp only [Function.comp_apply, W₀, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

theorem speeds₂ :
    Tendsto (fun t => (a.p t - a.W₀*t/2)/t^2) (𝓝[>] 0) (𝓝 (a.W₀/12)) ∧
    Tendsto (fun t => (a.n t - a.W₀*t/2)/t^2) (𝓝[>] 0) (𝓝 (-a.W₀/12)) := by
  constructor
  · have h := (a.total₂.add a.speed_gap).div_const 2
    rw [show (0 + a.W₀/6)/2 = a.W₀/12 by ring] at h
    refine h.congr' (.of_forall fun t => ?_)
    simp only [L, Pi.add_apply]
    ring
  · have h := (a.total₂.sub a.speed_gap).div_const 2
    rw [show (0 - a.W₀/6)/2 = -a.W₀/12 by ring] at h
    refine h.congr' (.of_forall fun t => ?_)
    simp only [L, Pi.add_apply]
    ring

theorem drop₄ : Tendsto (fun t => (a.drop t - a.W₀^2*t^3/6)/t^4) (𝓝[>] 0) (𝓝 0) := by
  apply power_limit (g := fun t => 2*a.p t*a.n t-a.W₀^2*t^2/2) a.duration_pos (by norm_num)
  · intro t ht
    convert! (a.drop_deriv ht).sub (((hasDerivAt_pow 3 t).const_mul (a.W₀^2)).div_const 6) using 1
    ring
  · simpa using a.drop_limit.sub (((to_zero.pow 3).const_mul (a.W₀^2)).div_const 6)
  have h := ((a.speeds₂.1.mul a.speeds_limit.2).add (a.speeds₂.2.const_mul (a.W₀/2))).div_const 2
  rw [show (a.W₀/12*(a.W₀/2)+a.W₀/2*(-a.W₀/12))/2 = 0 by ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  field_simp
  ring

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

theorem at_turn :
    4*i.J (1/2)*i.C.V i.C.τ = a.W₀ ∧ 4*i.J (1/2)*i.C.U i.C.τ = a.W₀ ∧
    4*i.J (1/2)*deriv i.C.V i.C.τ = (i.aTurn-1/2)*a.W₀ ∧
    4*i.J (1/2)*deriv i.C.U i.C.τ = -(i.hTurn+1/2)*a.W₀ := by
  have hs := i.C.turn
  have h₁ := i.rate.log_derivative hs
  rw [i.C.r_turn] at h₁
  have h₂ : deriv i.C.U i.C.τ - deriv i.C.V i.C.τ = -a.W₀ := by
    have hv := ((i.C.uDiff _ hs).hasDerivAt.sub (i.C.vDiff _ hs).hasDerivAt).unique
      (a.force _ ⟨hs.1, hs.2.trans_eq a.duration.symm⟩)
    simpa only [turn_speed, neg_zero, zero_sub, W₀] using hv
  rw [a.force_turn] at h₂ ⊢
  constructor
  · rw [Columns.Y, i.C.atTurn]; ring
  constructor
  · rw [Columns.Y, i.C.atTurn]; ring
  constructor
  · unfold SingularFlight.aTurn
    linear_combination i.J (1/2) * (h₁ - 2*h₂)
  · unfold SingularFlight.hTurn
    linear_combination i.J (1/2) * (h₁ + 2*h₂)

/-- The two columns have the same leading singularity and opposite
constant terms. -/
theorem column_limits :
    Tendsto (fun t => a.A t - 2/t) (𝓝[>] 0) (𝓝 (1/6)) ∧
    Tendsto (fun t => a.h t - 2/t) (𝓝[>] 0) (𝓝 (-(1/6))) := by
  obtain ⟨hV, hU, hdV, hdU⟩ := a.at_turn
  have hw := a.force_pos
  constructor
  · have h₁ := (a.out_slope (i.C.vDiff _ i.C.turn).hasDerivAt).const_mul (4*i.J (1/2))
    have h := ((h₁.sub (a.speeds₂.1.const_mul 2)).div a.speeds_limit.1 (by positivity)).const_add i.aTurn
    have he : i.aTurn + (4*i.J (1/2)*(-deriv i.C.V i.C.τ/2)-2*(a.W₀/12))/(a.W₀/2) = 1/6 := by
      field_simp
      nlinarith only [hdV]
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
    have ht' := ht.1
    have hp := (a.positive (Ioo_subset_Ioc_self ht)).1
    simp only [A, Pi.div_apply]
    rw [← hV]
    field_simp
    ring
  · have h₁ := (a.back_slope (i.C.uDiff _ i.C.turn).hasDerivAt).const_mul (4*i.J (1/2))
    have h := ((h₁.sub (a.speeds₂.2.const_mul 2)).div a.speeds_limit.2 (by positivity)).const_add i.hTurn
    have he : i.hTurn + (4*i.J (1/2)*(deriv i.C.U i.C.τ/2)-2*(-a.W₀/12))/(a.W₀/2) = -(1/6) := by
      field_simp
      nlinarith only [hdU]
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
    have ht' := ht.1
    have hn := (a.positive (Ioo_subset_Ioc_self ht)).2
    simp only [Visits.h, Pi.div_apply]
    rw [← hU]
    field_simp
    ring

theorem N_limit : Tendsto a.N (𝓝[>] 0) (𝓝 (1/3)) := by
  have h := a.column_limits.1.sub a.column_limits.2
  rw [show (1/6:ℝ)-(-(1/6)) = 1/3 by norm_num] at h
  refine h.congr' (.of_forall fun t => ?_)
  simp only [N, Pi.sub_apply]
  ring

theorem base_limit :
    Tendsto (fun t => (1-Cut.base t)/t) (𝓝[>] 0) (𝓝 (1/3)) := by
  have hd : HasDerivAt (fun t => 1-Cut.base t) (1/3) 0 := by
    convert! ((((hasDerivAt_id (0:ℝ)).neg.div_const 3).exp).const_sub 1) using 1
    norm_num
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  refine h.congr' (.of_forall fun t => ?_)
  simp [slope, Cut.base, div_eq_inv_mul]

theorem initial :
    Tendsto (fun t => a.N t+1/3-3*(1-Cut.base t)^3*a.F t) (𝓝[>] 0) (𝓝 0) := by
  have h := (a.N_limit.add_const (1/3)).sub (((base_limit.pow 3).const_mul 3).mul a.F_limit)
  rw [show (1/3:ℝ)+1/3 - 3*(1/3)^3*6 = 0 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  field_simp

/-- Moving cuts with the turn limit proved from the columns. -/
def moving : Cut.CutPair T := a.cut a.initial

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  (a : Visits i T) (b : Visits e T)

/-- The first correction is the same on the two matched flights. -/
theorem F₂ : Tendsto (fun t => t^2*a.F t - 6/t) (𝓝[>] 0) (𝓝 3) := by
  let f := fun t => 4*i.C.ρ*i.J (1/2)*Real.exp (-t)
  have hw := a.force_pos
  have he : f i.C.τ = a.W₀^2 := a.force_sq.symm
  have hd : HasDerivAt f (-a.W₀^2) i.C.τ := by
    convert! ((hasDerivAt_id i.C.τ).neg.exp.const_mul (4*i.C.ρ*i.J (1/2))) using 1
    simp only [Pi.neg_apply, id_eq, a.force_sq]
    ring
  have h := ((a.out_slope hd).sub (a.drop₄.const_mul 6)).div a.drop₃ (by positivity)
  rw [he, show (-(-a.W₀^2)/2-6*0)/(a.W₀^2/6)=3 by field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  have := a.loss (Ioo_subset_Ioc_self ht)
  simp only [Pi.div_apply, F, f]
  field_simp
  ring

theorem u_limit : Tendsto a.u (𝓝[>] 0) (𝓝 1) := by
  have hw := a.force_pos
  have h := a.speeds_limit.2.div a.speeds_limit.1 (by positivity)
  rw [div_self (by positivity : a.W₀/2 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  have := (a.positive (Ioo_subset_Ioc_self ht)).1
  simp only [u, Pi.div_apply]
  field_simp

theorem u_slope : Tendsto (fun t => (1-a.u t)/t) (𝓝[>] 0) (𝓝 (1/3)) := by
  have hw := a.force_pos
  have h := a.speed_gap.div a.speeds_limit.1 (by positivity)
  rw [show a.W₀/6/(a.W₀/2) = 1/3 by field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  have := (a.positive (Ioo_subset_Ioc_self ht)).1
  simp only [u, Pi.div_apply]
  field_simp

theorem coefficient_limit :
    Tendsto (fun t => Cut.χ₀ (a.u t) (b.u t)/t^2) (𝓝[>] 0) (𝓝 (-(1/9))) := by
  have h := (b.u_slope.pow 2).mul ((b.u_limit.const_mul 2).const_sub 1)
  rw [show (1/3:ℝ)^2*(1-2*1) = -(1/9) by norm_num] at h
  have ha := a.u_limit.eventually (eventually_gt_nhds (by norm_num : (2/3:ℝ) < 1))
  have hb := b.u_limit.eventually (eventually_gt_nhds (by norm_num : (2/3:ℝ) < 1))
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos, ha, hb] with t ht ha hb
  have he : Cut.χ₀ (a.u t) (b.u t) = Cut.χ (b.u t) := by
    rw [← Cut.chi_eq (b.ratio_mem (Ioo_subset_Ioc_self ht)).2.le, Cut.χ₀, Cut.χ₀,
      min_eq_right ha.le, min_eq_right hb.le]
  rw [he, Cut.χ, div_pow]
  ring

theorem gap_limit : Tendsto (Cut.gap a.clock b.clock) (𝓝[>] 0) (𝓝 0) := by
  have h := (a.column_limits.1.sub b.column_limits.1).sub
    ((a.coefficient_limit b).mul (a.F₂.sub b.F₂))
  simp only [sub_self, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  simp only [Cut.gap, clock]
  field_simp
  ring

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  (a : Visits i T) (b : Visits e T)

/-- The imbalance used in the response equations of §3. -/
def z (t : ℝ) := (a.p t-a.n t)/(a.p t+a.n t)

theorem order {t : ℝ} (ht : t ∈ Ioc 0 T) : a.u t < b.u t ↔ b.z t < a.z t := by
  obtain ⟨hp, hn⟩ := a.positive ht
  obtain ⟨hp', hn'⟩ := b.positive ht
  simp only [u, z, Pi.div_apply]
  rw [div_lt_div_iff₀ hp hp', div_lt_div_iff₀ (add_pos hp' hn') (add_pos hp hn)]
  constructor <;> intro h <;> nlinarith only [h]

def Ordered : Prop := ∃ h ∈ Ioo 0 T, (∀ t ∈ Ioo 0 h, b.z t < a.z t) ∧
  (∀ t ∈ Ioo h T, a.z t ≤ b.z t) ∧ ∃ t ∈ Ioo h T, a.z t < b.z t

/-- Lemma 15.4 given the imbalance switch from the response equations. -/
theorem orderSwitch (h : a.Ordered b) :
    ∃ s : Cut.OneSwitch a.clock b.clock, ∃ t ∈ Ioo s.time T, b.u t < a.u t := by
  obtain ⟨u, hu, hl, hr, t, ht, hv⟩ := h
  have h₁ : ∀ s ∈ Ioo 0 u, a.u s < b.u s := fun s hs =>
    (a.order b ⟨hs.1, (hs.2.trans hu.2).le⟩).mpr (hl _ hs)
  have h₂ : ∀ s ∈ Ioo u T, b.u s ≤ a.u s := by
    intro s hs
    by_contra! hn
    exact ((a.order b ⟨hu.1.trans hs.1, hs.2.le⟩).mp hn).not_ge (hr s hs)
  exact ⟨⟨u, hu, h₁, h₂, a.ratio_initial b⟩, t, ht,
    (b.order a ⟨hu.1.trans ht.1, ht.2.le⟩).mpr hv⟩

theorem returnSwitch (a : Visits i e.C.t) (b : Visits e e.C.t) (h : a.Ordered b)
    (h₀ : i.C.U 0 = e.C.U 0) (h₁ : i.C.V i.C.t = e.C.V e.C.t) :
    Nonempty (ReturningSwitch i e) := by
  obtain ⟨s, hs⟩ := a.orderSwitch b h
  exact ⟨a.switch b s hs h₀ h₁⟩

end Visits

end FourCycles.Jacobi
