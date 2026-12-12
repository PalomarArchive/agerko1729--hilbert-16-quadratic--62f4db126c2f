module

public import FourCycles.JacobiSwitch

@[expose] public section

/-!
# Positivity somewhere on both Jacobi legs (Lemma 15.5)

The integral of the reciprocal rate is the time between two visits in
Jacobi coordinates. The proof compares these integrals directly, using
the original orbits and their velocities.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter MeasureTheory
open scoped Topology

variable {tE tiEE teEE : ℝ}

namespace SingularFlight

variable (i : SingularFlight tE tiEE)

def vel (s : ℝ) := i.C.U s - i.C.V s

def kinetic (s : ℝ) := Real.exp s * (i.vel s)^2

theorem coordinate_mem {s : ℝ} (hs : s ∈ Icc 0 i.C.t) : i.C.r s ∈ Icc (0:ℝ) 1 := by
  rw [← i.C.r_image]
  exact ⟨s, hs, rfl⟩

theorem kinetic_eq {s : ℝ} (hs : s ∈ Icc 0 i.C.t) :
    i.kinetic s = 1/tE * (1-2*i.C.r s)^2 / i.J (i.C.r s) := by
  rw [kinetic, vel, i.C.velocity hs, ← i.wronskian, i.rate.eqRate _ hs, Columns.rate]
  have hρ : 0 < i.C.ρ := i.C.positive
  have hY := i.C.y_pos hs
  rw [Real.exp_neg]
  field_simp

private theorem kinetic_cont : ContinuousOn i.kinetic (Icc 0 i.C.t) :=
  Real.continuous_exp.continuousOn.mul ((i.C.uCont.sub i.C.vCont).pow 2)

theorem kinetic_deriv {s W : ℝ} (h : HasDerivAt i.vel (-i.vel s - W) s) :
    HasDerivAt i.kinetic (-Real.exp s * i.vel s * (i.vel s + 2*W)) s := by
  convert! (Real.hasDerivAt_exp s).mul (h.pow 2) using 1
  simp only [Pi.pow_apply]
  ring

theorem return_rise {W : ℝ → ℝ}
    (hd : ∀ s ∈ Ioo i.C.τ i.C.t, HasDerivAt i.vel (-i.vel s - W s) s)
    (hb : ∀ s ∈ Ioo i.C.τ i.C.t, -i.vel s < 2 * W s) :
    StrictMonoOn i.kinetic (Icc i.C.τ i.C.t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (i.kinetic_cont.mono (Icc_subset_Icc_left i.C.turn.1.le))
  rw [interior_Icc]
  intro s hs
  rw [(i.kinetic_deriv (hd s hs)).deriv]
  have hv : i.vel s < 0 := sub_neg.mpr (i.C.returning s ⟨hs.1, hs.2.le⟩)
  exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.exp_pos _)) hv)
    (by linarith only [hb s hs])

theorem outgoing_fall {W : ℝ → ℝ}
    (hd : ∀ s ∈ Ioo 0 i.C.τ, HasDerivAt i.vel (-i.vel s - W s) s)
    (hb : ∀ s ∈ Ioo 0 i.C.τ, 0 ≤ W s) :
    StrictAntiOn i.kinetic (Icc 0 i.C.τ) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (i.kinetic_cont.mono (Icc_subset_Icc_right i.C.turn.2.le))
  rw [interior_Icc]
  intro s hs
  rw [(i.kinetic_deriv (hd s hs)).deriv]
  have hv : 0 < i.vel s := sub_pos.mpr (i.C.outgoing s ⟨hs.1.le, hs.2⟩)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) hv)
    (by linarith only [hb s hs, hv])

private theorem recip_cont : ContinuousOn (fun r => 1 / i.J r) (Icc 0 1) :=
  continuousOn_const.div i.jCont (fun _ hx => (i.rate.pos hx).ne')

/-- Elapsed time in the common coordinate, including the two endpoints. -/
theorem elapsed {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ i.C.t) :
    (∫ r in i.C.r a..i.C.r b, 1 / i.J r) = b - a := by
  have hsub : uIcc a b ⊆ Icc 0 i.C.t := by
    rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb
  have hder : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivWithinAt i.C.r (i.C.rate x) (Ioi x) x := by
    rw [min_eq_left hab, max_eq_right hab]
    exact fun _ hx => (i.C.r_deriv ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩).hasDerivWithinAt
  have hmap : i.C.r '' uIcc a b ⊆ Icc 0 1 := by
    rw [← i.C.r_image]
    exact image_mono hsub
  have h := intervalIntegral.integral_comp_mul_deriv'' (i.C.r_cont.mono hsub)
    hder (i.C.rate_cont.mono hsub) (i.recip_cont.mono hmap)
  rw [← h]
  trans ∫ _ in a..b, (1 : ℝ)
  · apply intervalIntegral.integral_congr
    intro s hs
    simp only [Function.comp_apply, i.rate.eqRate s (hsub hs), one_div,
      inv_mul_cancel₀ (i.C.rate_pos (hsub hs)).ne']
  · simp

end SingularFlight

variable (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE)

private theorem time_comparison {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hle : ∀ x ∈ Ioo a b, i.J x ≤ e.J x) :
    (∫ r in a..b, 1 / e.J r) ≤ ∫ r in a..b, 1 / i.J r := by
  have hs : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab
    ((e.recip_cont.mono hs).intervalIntegrable_of_Icc hab)
    ((i.recip_cont.mono hs).intervalIntegrable_of_Icc hab) ?_
  exact fun x hx => one_div_le_one_div_of_le (i.rate.pos (hs (Ioo_subset_Icc_self hx))) (hle x hx)

private theorem kinetic_order {s t : ℝ} (hs : s ∈ Icc 0 i.C.t) (ht : t ∈ Icc 0 e.C.t)
    (heq : i.C.r s = e.C.r t) (hle : i.J (i.C.r s) ≤ e.J (i.C.r s)) :
    e.kinetic t ≤ i.kinetic s := by
  have hp := i.tE_pos
  rw [i.kinetic_eq hs, e.kinetic_eq ht, ← heq]
  exact div_le_div_of_nonneg_left (by positivity) (i.rate.pos (i.coordinate_mem hs)) hle

/-- Positivity on or after the interior returning coordinate at the
switch, given the elapsed-time and cut-speed comparisons at that switch. -/
theorem returning_positive {s t : ℝ} (hs : s ∈ Ioo i.C.τ i.C.t) (ht : t ∈ Ioo e.C.τ e.C.t)
    (hT : i.C.t = e.C.t) (hclock : t < s) (hweight : i.kinetic s ≤ e.kinetic t)
    (hrise : StrictMonoOn e.kinetic (Icc e.C.τ e.C.t)) :
    ∃ x ∈ Ico (i.C.r s) 1, e.J x < i.J x := by
  by_contra! hn
  have hi : s ∈ Icc 0 i.C.t := ⟨(i.C.turn.1.trans hs.1).le, hs.2.le⟩
  have hx := i.coordinate_mem hi
  have hx' : i.C.r s < 1 := by
    rw [← i.C.r_end]
    exact i.C.r_strictMono hi ⟨i.C.t_pos.le, le_rfl⟩ hs.2
  obtain ⟨v, hv, hvs⟩ : i.C.r s ∈ e.C.r '' Icc 0 e.C.t := e.C.r_image.symm ▸ hx
  have hcmp := time_comparison i e hx.1 hx.2 le_rfl (fun r hr => hn r ⟨hr.1.le, hr.2⟩)
  have hh := i.elapsed hi.1 hi.2 le_rfl
  have hh' := e.elapsed hv.1 hv.2 le_rfl
  rw [i.C.r_end] at hh
  rw [e.C.r_end, hvs] at hh'
  rw [hh, hh', hT] at hcmp
  have htv : t < v := lt_of_lt_of_le hclock (by linarith only [hcmp])
  have hgt := hrise (Ioo_subset_Icc_self ht) ⟨(ht.1.trans htv).le, hv.2⟩ htv
  have hle := kinetic_order i e hi hv hvs.symm (hn _ ⟨le_rfl, hx'⟩)
  exact hgt.not_ge (hle.trans hweight)


/-- Data at a moving returning cut. `time` is elapsed time from launch,
parameterized by the duration of the cut. -/
structure ReturnCut (T : ℝ) where
  clock : Cut.Clock T
  time : ℝ → ℝ
  cont : ContinuousOn time (Ioc 0 T)
  endTime : time T = T
  derivTime : ∀ t ∈ Ioo 0 T, HasDerivAt time (1 / (1 + clock.u t)) t

/-- Returning passage of the interior cut at the switch is strictly
later. The speed order need be strict at only one subsequent point. -/
theorem returning_time {T : ℝ} (A B : ReturnCut T)
    (s : Cut.OneSwitch A.clock B.clock)
    (hstrict : ∃ t ∈ Ioo s.time T, B.clock.u t < A.clock.u t) :
    B.time s.time < A.time s.time := by
  have hs : Icc s.time T ⊆ Ioc (0:ℝ) T := fun _ hx => ⟨s.atTime.1.trans_le hx.1, hx.2⟩
  let f := B.time - A.time
  have hd : ∀ t ∈ Ioo s.time T, HasDerivAt f (1/(1+B.clock.u t) - 1/(1+A.clock.u t)) t :=
    fun t ht => (B.derivTime t ⟨s.atTime.1.trans ht.1, ht.2⟩).sub
      (A.derivTime t ⟨s.atTime.1.trans ht.1, ht.2⟩)
  have hpos : ∀ t ∈ Ioo s.time T, 0 < 1 + B.clock.u t :=
    fun t ht => add_pos zero_lt_one (B.clock.speed _ (hs (Ioo_subset_Icc_self ht))).1
  have hm : MonotoneOn f (Icc s.time T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((B.cont.sub A.cont).mono hs)
    · rw [interior_Icc]
      exact fun t h => (hd t h).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    change 0 ≤ deriv f t
    rw [(hd t ht).deriv]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (hpos t ht) (add_le_add_right (s.after t ht) 1))
  obtain ⟨x, hx, hlt⟩ := hstrict
  have hg : 0 < deriv f x := by
    rw [(hd x hx).deriv]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (hpos x hx) (add_lt_add_right hlt 1))
  obtain ⟨y, hy, hy'⟩ := ((grows hg).and (Ioo_mem_nhdsGT hx.2)).exists
  have hleft := hm ⟨le_rfl, s.atTime.2.le⟩ (Ioo_subset_Icc_self hx) hx.1.le
  have hright := hm ⟨(hx.1.trans hy'.1).le, hy'.2.le⟩ ⟨s.atTime.2.le, le_rfl⟩ hy'.2.le
  have hh := (hleft.trans_lt hy).trans_le hright
  simpa [f, B.endTime, A.endTime] using hh

/-- The common factor in the two kinetic identities at the switch
is `4ρ exp(t₁) u²/(1-u²)` in the paper's notation. -/
structure ReturningSwitch where
  inner : ReturnCut e.C.t
  outer : ReturnCut e.C.t
  sw : Cut.OneSwitch inner.clock outer.clock
  strictOrder : ∃ t ∈ Ioo sw.time e.C.t, outer.clock.u t < inner.clock.u t
  onInner : inner.time sw.time ∈ Ioo i.C.τ i.C.t
  onOuter : outer.time sw.time ∈ Ioo e.C.τ e.C.t
  factor : ℝ
  factorPos : 0 ≤ factor
  innerWeight : inner.clock.F sw.time * i.kinetic (inner.time sw.time) = factor * i.J (1/2)
  outerWeight : outer.clock.F sw.time * e.kinetic (outer.time sw.time) = factor * e.J (1/2)
  endRatio : inner.clock.F e.C.t / outer.clock.F e.C.t = i.J (1/2) / e.J (1/2)

theorem ReturningSwitch.positive {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (a : ReturningSwitch i e) (ht : i.C.t = e.C.t)
    (hrise : StrictMonoOn e.kinetic (Icc e.C.τ e.C.t)) :
    ∃ x ∈ Ioo (1/2 : ℝ) 1, e.J x < i.J x := by
  have hx := a.sw.atTime
  have hi := a.inner.clock.pos _ (Ioo_subset_Ioc_self hx)
  have he := a.outer.clock.pos _ (Ioo_subset_Ioc_self hx)
  have hJ := e.rate.pos (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
  have hq := a.sw.shape.2 ⟨le_rfl, hx.2.le⟩ ⟨hx.2.le, le_rfl⟩ hx.2.le
  rw [Pi.div_apply, Pi.div_apply, a.endRatio, div_le_div_iff₀ hJ he] at hq
  have hk : i.kinetic (a.inner.time a.sw.time) ≤ e.kinetic (a.outer.time a.sw.time) := by
    apply le_of_mul_le_mul_left _ (mul_pos hi he)
    nlinarith only [mul_le_mul_of_nonneg_left hq a.factorPos,
      congrArg (a.outer.clock.F a.sw.time * ·) a.innerWeight,
      congrArg (a.inner.clock.F a.sw.time * ·) a.outerWeight]
  obtain ⟨x, h₀, h₁⟩ := returning_positive i e a.onInner a.onOuter ht
    (returning_time _ _ a.sw a.strictOrder) hk hrise
  have hs := i.C.r_strictMono (Ioo_subset_Icc_self i.C.turn)
    ⟨(i.C.turn.1.trans a.onInner.1).le, a.onInner.2.le⟩ a.onInner.1
  rw [i.C.r_turn] at hs
  exact ⟨x, ⟨hs.trans_le h₀.1, h₀.2⟩, h₁⟩


/-! ## The outgoing leg -/

/-- If the Jacobi rate is ordered all the way to the turn, then the
interior velocity is larger at *equal elapsed time* and the interior
turn is no earlier. -/
theorem outgoing_order
    (hle : ∀ r ∈ Ioo (0:ℝ) (1/2), i.J r ≤ e.J r)
    (hdec : StrictAntiOn e.kinetic (Icc 0 e.C.τ)) :
    e.C.τ ≤ i.C.τ ∧ ∀ s ∈ Ioo 0 e.C.τ, e.vel s ≤ i.vel s := by
  have htime : ∀ s ∈ Ioc 0 i.C.τ, ∀ t ∈ Icc 0 e.C.t, e.C.r t = i.C.r s → t ≤ s := by
    intro s hs t ht heq
    have hs' : s ∈ Icc 0 i.C.t := ⟨hs.1.le, hs.2.trans i.C.turn.2.le⟩
    have hi := i.elapsed le_rfl hs'.1 hs'.2
    have he := e.elapsed le_rfl ht.1 ht.2
    rw [i.C.r_start, sub_zero] at hi
    rw [e.C.r_start, heq, sub_zero] at he
    have hc := i.coordinate_mem hs'
    have hturn : i.C.r s ≤ 1/2 := by
      rw [← i.C.r_turn]
      exact i.C.r_strictMono.monotoneOn hs' (Ioo_subset_Icc_self i.C.turn) hs.2
    have ht' := time_comparison i e le_rfl hc.1 hc.2 (fun _ h => hle _ ⟨h.1, h.2.trans_le hturn⟩)
    rwa [he, hi] at ht'
  have hτ := htime i.C.τ ⟨i.C.turn.1, le_rfl⟩ e.C.τ (Ioo_subset_Icc_self e.C.turn)
    (e.C.r_turn.trans i.C.r_turn.symm)
  refine ⟨hτ, ?_⟩
  intro s hs
  have hi : s ∈ Icc 0 i.C.t := ⟨hs.1.le, ((hs.2.trans_le hτ).trans i.C.turn.2).le⟩
  have hr : i.C.r s ∈ Ioo (0:ℝ) (1/2) := by
    rw [← i.C.r_turn]
    exact ⟨i.C.r_start ▸ i.C.r_strictMono ⟨le_rfl, i.C.t_pos.le⟩ hi hs.1,
      i.C.r_strictMono hi (Ioo_subset_Icc_self i.C.turn) (hs.2.trans_le hτ)⟩
  obtain ⟨t, ht, heq⟩ : i.C.r s ∈ e.C.r '' Icc 0 e.C.t := e.C.r_image.symm ▸ i.coordinate_mem hi
  have hts := htime s ⟨hs.1, hs.2.le.trans hτ⟩ t ht heq
  have h₁ := hdec.antitoneOn ⟨ht.1, hts.trans hs.2.le⟩ (Ioo_subset_Icc_self hs) hts
  have h₂ := kinetic_order i e hi ht heq.symm (hle _ hr)
  have hh := le_of_mul_le_mul_left (h₁.trans h₂) (Real.exp_pos s)
  exact (sq_le_sq₀ (sub_pos.mpr (e.C.outgoing s ⟨hs.1.le, hs.2⟩)).le
    (sub_pos.mpr (i.C.outgoing s ⟨hs.1.le, hs.2.trans_le hτ⟩)).le).mp hh

/-- Common height representation of the two speed magnitudes. With
unit damping they satisfy the two opposite first-order equations. -/
structure HeightData where
  H : ℝ
  Y : ℝ → ℝ
  p : ℝ → ℝ
  n : ℝ → ℝ
  W : ℝ → ℝ
  heightPos : 0 < H
  heightCont : ContinuousOn Y (Icc 0 i.C.τ)
  heightStart : Y 0 = 0
  heightTurn : Y i.C.τ = H
  heightDeriv : ∀ s ∈ Ioo 0 i.C.τ, HasDerivAt Y (i.vel s) s
  onHeight : ∀ s ∈ Icc 0 i.C.τ, p (Y s) = i.vel s
  pCont : ContinuousOn p (Icc 0 H)
  nCont : ContinuousOn n (Icc 0 H)
  pPos : ∀ x ∈ Ico 0 H, 0 < p x
  nPos : ∀ x ∈ Ico 0 H, 0 < n x
  pTurn : p H = 0
  nTurn : n H = 0
  pDeriv : ∀ x ∈ Ioo 0 H, HasDerivAt p (-1-W x / p x) x
  nDeriv : ∀ x ∈ Ioo 0 H, HasDerivAt n (1-W x / n x) x

theorem HeightData.rising {i : SingularFlight tE tiEE} (a : HeightData i) :
    StrictMonoOn a.Y (Icc 0 i.C.τ) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) a.heightCont
  rw [interior_Icc]
  intro s hs
  rw [(a.heightDeriv s hs).deriv]
  exact sub_pos.mpr (i.C.outgoing s ⟨hs.1.le, hs.2⟩)

theorem HeightData.visits {i : SingularFlight tE tiEE} (a : HeightData i)
    {x : ℝ} (hx : x ∈ Ioo 0 a.H) : ∃ s ∈ Ioo 0 i.C.τ, a.Y s = x := by
  have h := intermediate_value_Icc i.C.turn.1.le a.heightCont
  rw [a.heightStart, a.heightTurn] at h
  obtain ⟨s, hs, heq⟩ := h (Ioo_subset_Icc_self hx)
  refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩, heq⟩
  · rintro rfl; exact hx.1.ne (a.heightStart.symm.trans heq)
  · rintro rfl; exact hx.2.ne (heq.symm.trans a.heightTurn)

/-- Compare the velocities at *equal height*. -/
theorem height_order (a : HeightData i) (b : HeightData e) (hτ : e.C.τ ≤ i.C.τ)
    (hv : ∀ s ∈ Ioo 0 e.C.τ, e.vel s ≤ i.vel s) (hp : AntitoneOn e.vel (Icc 0 e.C.τ)) :
    b.H ≤ a.H ∧ ∀ x ∈ Ioo 0 b.H, b.p x ≤ a.p x := by
  let f := a.Y - b.Y
  have hs : Icc (0:ℝ) e.C.τ ⊆ Icc 0 i.C.τ := Icc_subset_Icc_right hτ
  have hd : ∀ s ∈ Ioo 0 e.C.τ, HasDerivAt f (i.vel s - e.vel s) s :=
    fun s hs => (a.heightDeriv s ⟨hs.1, hs.2.trans_le hτ⟩).sub (b.heightDeriv s hs)
  have hm : MonotoneOn f (Icc 0 e.C.τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((a.heightCont.mono hs).sub b.heightCont)
    · rw [interior_Icc]; exact fun _ h => (hd _ h).differentiableAt.differentiableWithinAt
    rw [interior_Icc]; intro x hx
    change 0 ≤ deriv f x
    rw [(hd x hx).deriv, sub_nonneg]
    exact hv _ hx
  have hY : ∀ s ∈ Icc 0 e.C.τ, b.Y s ≤ a.Y s := by
    intro s hs
    simpa [f, a.heightStart, b.heightStart] using hm ⟨le_rfl, e.C.turn.1.le⟩ hs hs.1
  have hH : b.H ≤ a.H := by
    rw [← b.heightTurn, ← a.heightTurn]
    exact (hY _ ⟨e.C.turn.1.le, le_rfl⟩).trans
      (a.rising.monotoneOn ⟨e.C.turn.1.le, hτ⟩ ⟨i.C.turn.1.le, le_rfl⟩ hτ)
  refine ⟨hH, ?_⟩
  intro x hx
  obtain ⟨s, hi, heqi⟩ := a.visits ⟨hx.1, hx.2.trans_le hH⟩
  obtain ⟨t, he, heqe⟩ := b.visits hx
  have hst : s ≤ t := by
    by_contra! hn
    have hh := a.rising (hs (Ioo_subset_Icc_self he)) (Ioo_subset_Icc_self hi) hn
    linarith only [heqi, heqe, hh, hY t (Ioo_subset_Icc_self he)]
  have hs' : s ∈ Ioo 0 e.C.τ := ⟨hi.1, hst.trans_lt he.2⟩
  have hh := (hp (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self he) hst).trans (hv s hs')
  rwa [← a.onHeight _ (Ioo_subset_Icc_self hi), ← b.onHeight _ (Ioo_subset_Icc_self he), heqi, heqe] at hh


/-- Maximum principle for the scalar equation. Its nonnegative
coefficient may diverge at the final endpoint. -/
private theorem gap_zero {f k : ℝ → ℝ} {H : ℝ}
    (hc : ContinuousOn f (Icc 0 H)) (hk : ContinuousOn k (Ico 0 H))
    (h₀ : f 0 = 0) (h₁ : f H ≤ 0)
    (hd : ∀ x ∈ Ioo 0 H, DifferentiableAt ℝ f x)
    (hs : ∀ x ∈ Ioo 0 H, 0 ≤ k x ∧ k x * f x ≤ deriv f x) :
    ∀ x ∈ Ioo 0 H, f x = 0 := by
  have hpos : ∀ x ∈ Ioo 0 H, 0 ≤ f x := by
    intro x hx
    by_contra! hn
    have hsub : Icc (0:ℝ) x ⊆ Ico 0 H := fun _ hy => ⟨hy.1, hy.2.trans_lt hx.2⟩
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx.1.le, le_rfl⟩ (hk.mono hsub)
    let K := k m + 1
    let D := fun t : ℝ => Real.exp (-K*t) * f t
    have hv : Continuous (fun t => Real.exp (-K*t)) := by fun_prop
    have hc' : ContinuousOn D (Icc 0 x) := hv.continuousOn.mul (hc.mono (Icc_subset_Icc_right hx.2.le))
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx.1.le, le_rfl⟩ hc'
    have hz : D u < 0 := (hmin ⟨hx.1.le, le_rfl⟩).trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) hn)
    have hfu : f u < 0 := neg_of_mul_neg_right hz (Real.exp_pos _).le
    have hu' : u ∈ Ioo (0 : ℝ) H := ⟨hu.1.lt_of_ne (by rintro rfl; linarith), hu.2.trans_lt hx.2⟩
    have hD : HasDerivAt D (Real.exp (-K*u) * (deriv f u - K*f u)) u := by
      convert! (((hasDerivAt_id u).const_mul (-K)).exp).mul ((hd _ hu').hasDerivAt) using 1
      simp only [id_eq]
      ring
    have hd' : 0 < Real.exp (-K*u) * (deriv f u - K*f u) := by
      have hk' : k u < K := lt_of_le_of_lt (hmax hu) (lt_add_one _)
      exact mul_pos (Real.exp_pos _)
        (sub_pos.mpr ((mul_lt_mul_of_neg_right hk' hfu).trans_le (hs _ hu').2))
    have hsl := ((hasDerivAt_iff_tendsto_slope.mp hD).mono_left
      (nhdsLT_le_nhdsNE u)).eventually (eventually_gt_nhds hd')
    obtain ⟨y, hy, hy'⟩ := (hsl.and (Ioo_mem_nhdsLT hu'.1)).exists
    have hh : 0 < (D y - D u)/(y-u) := by simpa [slope, div_eq_inv_mul] using hy
    rw [lt_div_iff_of_neg (sub_neg.mpr hy'.2), zero_mul, sub_neg] at hh
    exact hh.not_ge (hmin ⟨hy'.1.le, hy'.2.le.trans hu.2⟩)
  have hm : MonotoneOn f (Icc 0 H) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]; exact fun x hx => (hd _ hx).differentiableWithinAt
    rw [interior_Icc]
    exact fun x hx => (mul_nonneg (hs x hx).1 (hpos _ hx)).trans (hs x hx).2
  intro x hx
  exact le_antisymm ((hm (Ioo_subset_Icc_self hx) ⟨(hx.1.trans hx.2).le, le_rfl⟩ hx.2.le).trans h₁)
    (hpos x hx)

namespace HeightData

variable {i : SingularFlight tE tiEE} (a : HeightData i)

def drop (x : ℝ) := (a.p x)^2 - (a.n x)^2

theorem drop_cont : ContinuousOn a.drop (Icc 0 a.H) := (a.pCont.pow 2).sub (a.nCont.pow 2)

/-- The force cancels from the derivative of the energy loss. -/
theorem drop_deriv {x : ℝ} (hx : x ∈ Ioo 0 a.H) : HasDerivAt a.drop (-2*(a.p x+a.n x)) x := by
  have hp := (a.pPos _ (Ioo_subset_Ico_self hx)).ne'
  have hn := (a.nPos _ (Ioo_subset_Ico_self hx)).ne'
  convert! ((a.pDeriv _ hx).pow 2).sub ((a.nDeriv _ hx).pow 2) using 1
  field_simp
  ring

theorem nonneg {x : ℝ} (hx : x ∈ Icc 0 a.H) : 0 ≤ a.drop x := by
  have ha : StrictAntiOn a.drop (Icc 0 a.H) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) a.drop_cont
    rw [interior_Icc]
    intro u hu
    rw [(a.drop_deriv hu).deriv]
    linarith only [a.pPos _ (Ioo_subset_Ico_self hu), a.nPos _ (Ioo_subset_Ico_self hu)]
  have h := ha.antitoneOn hx ⟨a.heightPos.le, le_rfl⟩ hx.2
  simpa [drop, a.pTurn, a.nTurn] using h

end HeightData


/-- Equality of the endpoint energy losses excludes a strict ordering
of the outgoing speeds. This is the Volterra step in Lemma 15.5. -/
theorem forces_equal_of_speed_order (a : HeightData i) (b : HeightData e)
    (h₀ : a.drop 0 = b.drop 0) (hH : b.H ≤ a.H)
    (hord : ∀ x ∈ Ioo 0 b.H, b.p x ≤ a.p x) :
    ∀ x ∈ Ioo 0 b.H, a.W x = b.W x := by
  have hsub : Ioo (0:ℝ) b.H ⊆ Ioo 0 a.H := fun _ hx => ⟨hx.1, hx.2.trans_le hH⟩
  let g := b.drop - a.drop
  let k := fun x => 2 / (a.n x + b.n x)
  have hn : ∀ x ∈ Ico 0 b.H, 0 < a.n x + b.n x :=
    fun x hx => add_pos (a.nPos _ ⟨hx.1, hx.2.trans_le hH⟩) (b.nPos _ hx)
  have hc : ContinuousOn g (Icc 0 b.H) :=
    b.drop_cont.sub (a.drop_cont.mono (Icc_subset_Icc_right hH))
  have hk : ContinuousOn k (Ico 0 b.H) := by
    exact continuousOn_const.div ((a.nCont.mono
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hH))).add (b.nCont.mono Ico_subset_Icc_self))
        (fun _ hx => (hn _ hx).ne')
  have hinit : g 0 = 0 := sub_eq_zero.mpr h₀.symm
  have hfinal : g b.H ≤ 0 := by
    have hb : b.drop b.H = 0 := by simp [HeightData.drop, b.pTurn, b.nTurn]
    exact sub_nonpos.mpr (hb.trans_le (a.nonneg ⟨b.heightPos.le, hH⟩))
  have hd : ∀ x ∈ Ioo 0 b.H, HasDerivAt g (2*((a.p x - b.p x) + (a.n x - b.n x))) x := by
    intro x hx
    convert! (b.drop_deriv hx).sub (a.drop_deriv (hsub hx)) using 1
    ring
  have heq : ∀ x ∈ Ioo 0 b.H, (a.n x + b.n x) * (deriv g x - k x * g x) =
      2 * (a.p x - b.p x) * (a.n x + b.n x + (a.p x + b.p x)) := by
    intro x hx
    rw [(hd x hx).deriv]
    have hpos := hn _ (Ioo_subset_Ico_self hx)
    simp only [k, g, Pi.sub_apply, HeightData.drop]
    field_simp
    ring
  have hsum : ∀ x ∈ Ioo 0 b.H, 0 < a.n x + b.n x + (a.p x + b.p x) :=
    fun x hx => add_pos (hn _ (Ioo_subset_Ico_self hx))
      (add_pos (a.pPos _ (Ioo_subset_Ico_self (hsub hx))) (b.pPos _ (Ioo_subset_Ico_self hx)))
  have hg := gap_zero hc hk hinit hfinal (fun _ hx => (hd _ hx).differentiableAt) (by
    intro x hx
    have hn' := hn _ (Ioo_subset_Ico_self hx)
    have hprod := mul_nonneg (show 0 ≤ 2*(a.p x - b.p x) by linarith only [hord x hx]) (hsum x hx).le
    rw [← heq x hx] at hprod
    exact ⟨(div_pos (by norm_num) hn').le, sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hn')⟩)
  have hp : ∀ x ∈ Ioo 0 b.H, a.p x = b.p x := by
    intro x hx
    have hz : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hg y hy
    have hh := heq x hx
    simp only [hg x hx, hz.deriv_eq, deriv_const, mul_zero, sub_zero] at hh
    have h := (mul_eq_zero.mp hh.symm).resolve_right (hsum x hx).ne'
    linarith
  intro x hx
  have he : a.p =ᶠ[𝓝 x] b.p := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hp y hy
  have hh := he.deriv_eq
  rw [(a.pDeriv _ (hsub hx)).deriv, (b.pDeriv _ hx).deriv, hp _ hx] at hh
  have hnn := (b.pPos _ (Ioo_subset_Ico_self hx)).ne'
  field_simp at hh
  linarith only [hh]

/-- The two forces differ somewhere (for example at opposite poles). -/
theorem outgoing_positive (a : HeightData i) (b : HeightData e)
    (he : ∀ x ∈ Ioo 0 b.H, 0 ≤ b.W x) (h₀ : a.drop 0 = b.drop 0)
    (hne : ∃ x ∈ Ioo 0 (min a.H b.H), a.W x ≠ b.W x) :
    ∃ x ∈ Ioo (0:ℝ) (1/2), e.J x < i.J x := by
  have hmap : ∀ t ∈ Ioo 0 e.C.τ, b.Y t ∈ Ioo 0 b.H := by
    intro x hx
    have h₁ := b.rising ⟨le_rfl, e.C.turn.1.le⟩ (Ioo_subset_Icc_self hx) hx.1
    have h₂ := b.rising (Ioo_subset_Icc_self hx) ⟨e.C.turn.1.le, le_rfl⟩ hx.2
    exact ⟨b.heightStart ▸ h₁, b.heightTurn ▸ h₂⟩
  have hd : ∀ t ∈ Ioo 0 e.C.τ, HasDerivAt e.vel (-e.vel t - b.W (b.Y t)) t := by
    intro t ht
    have heq : e.vel =ᶠ[𝓝 t] b.p ∘ b.Y := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact (b.onHeight _ (Ioo_subset_Icc_self hx)).symm
    convert! ((b.pDeriv _ (hmap _ ht)).comp t (b.heightDeriv _ ht)).congr_of_eventuallyEq heq using 1
    rw [← b.onHeight _ (Ioo_subset_Icc_self ht)]
    have hn := (b.pPos _ (Ioo_subset_Ico_self (hmap _ ht))).ne'
    field_simp
  have hfall := e.outgoing_fall hd (fun _ ht => he _ (hmap _ ht))
  have hanti : StrictAntiOn e.vel (Icc 0 e.C.τ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((e.C.uCont.sub e.C.vCont).mono (Icc_subset_Icc_right e.C.turn.2.le))
    rw [interior_Icc]
    intro x hx
    change deriv e.vel x < 0
    rw [(hd _ hx).deriv]
    have hv : 0 < e.vel x := sub_pos.mpr (e.C.outgoing _ ⟨hx.1.le, hx.2⟩)
    linarith only [hv, he _ (hmap _ hx)]
  by_contra! hn
  obtain ⟨hτ, hv⟩ := outgoing_order i e hn hfall
  obtain ⟨hH, hp⟩ := height_order i e a b hτ hv hanti.antitoneOn
  obtain ⟨x, hx, hh⟩ := hne
  exact hh (forces_equal_of_speed_order i e a b h₀ hH hp x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩)


theorem HeightData.start {i : SingularFlight tE tiEE} (a : HeightData i) :
    a.p 0 = i.C.U 0 := by
  simpa only [a.heightStart, SingularFlight.vel, i.C.launch, sub_zero] using
    a.onHeight 0 ⟨le_rfl, i.C.turn.1.le⟩

/-- High-slope data expressed in terms of moving cuts and speed
profiles. The singular flight and modified ratio hypotheses still
include the ODE, section variation, decay, and comparison tests. -/
structure FlightComparison (d3 : ℝ) where
  tE : ℝ
  tiEE : ℝ
  teEE : ℝ
  i : SingularFlight tE tiEE
  e : SingularFlight tE teEE
  duration : d3 = Real.exp (-e.C.t) * (tiEE - teEE)
  time : i.C.t = e.C.t
  launch : i.C.U 0 = e.C.U 0
  finish : i.C.V i.C.t = e.C.V e.C.t
  lower : 0 < e.δ
  upper : i.δ < 0
  exterior : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ e.Z r
  innerHeight : HeightData i
  outerHeight : HeightData e
  innerEnd : innerHeight.n 0 = i.C.V i.C.t
  outerEnd : outerHeight.n 0 = e.C.V e.C.t
  distinctForces : ∃ x ∈ Ioo 0 (min innerHeight.H outerHeight.H),
    innerHeight.W x ≠ outerHeight.W x
  outerPositive : ∀ x ∈ Ioo 0 outerHeight.H, 0 ≤ outerHeight.W x
  returning : ReturningSwitch i e
  returnDeriv : ∀ s ∈ Ioo e.C.τ e.C.t, HasDerivAt e.vel (-e.vel s - outerHeight.W (outerHeight.Y s)) s
  returnBound : ∀ s ∈ Ioo e.C.τ e.C.t, -e.vel s < 2 * outerHeight.W (outerHeight.Y s)
  comparison : TurnComparison i e
  shape : ∀ σ hs, RisingShape (comparison.m σ hs)
  cuts : e.J (1/2) < i.J (1/2) → Nonempty (MatchedCuts i e) ∧ 1/2 ≤ (shape (-1) (Or.inl rfl)).stop

theorem FlightComparison.positive {d3 : ℝ} (p : FlightComparison d3)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) :
    ∃ x ∈ Ioo (0:ℝ) (1/2), (p.e.leg σ hs).F x < (p.i.leg σ hs).F x := by
  change ∃ x ∈ Ioo (0:ℝ) (1/2), p.e.J (point σ x) < p.i.J (point σ x)
  rcases hs with rfl | rfl
  · have h₀ : p.innerHeight.drop 0 = p.outerHeight.drop 0 := by
      rw [HeightData.drop, HeightData.drop, p.innerHeight.start, p.outerHeight.start, p.launch,
        p.innerEnd, p.outerEnd, p.finish]
    obtain ⟨x, hx, hh⟩ := outgoing_positive p.i p.e p.innerHeight p.outerHeight p.outerPositive
      h₀ p.distinctForces
    refine ⟨1/2 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    rwa [show point (-1) (1 / 2 - x) = x by unfold point; ring]
  · obtain ⟨x, hx, hh⟩ := p.returning.positive p.time (p.e.return_rise p.returnDeriv p.returnBound)
    refine ⟨x - 1/2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    rwa [show point 1 (x - 1 / 2) = x by unfold point; ring]

def FlightComparison.pair {d3 : ℝ} (p : FlightComparison d3) : CurvaturePair d3 :=
  ⟨p.tE, p.tiEE, p.teEE, p.i, p.e, p.duration, p.time, p.launch, p.finish, p.lower, p.upper,
    p.exterior, p.positive, p.comparison, p.shape, fun hp => by
      obtain ⟨⟨m⟩, hb⟩ := p.cuts hp
      exact ⟨m.switch_data hp, hb⟩⟩

/-- Theorem 15.18 given the flight and moving-cut estimates. -/
theorem FlightComparison.sign {d3 : ℝ} (p : FlightComparison d3) : d3 < 0 := p.pair.sign

end FourCycles.Jacobi
