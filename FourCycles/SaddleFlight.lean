module

public import FourCycles.SaddleHeight
public import FourCycles.Arcs
public import FourCycles.IndefiniteSides
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# From a periodic trajectory to two ordinary flights

We invert each monotone arc in ordinate and then each wing in height.
The two clocks are obtained from a primitive of the reduced divergence.
Thus physical time reversal on the exterior is explicit and the difference
of the durations equals the integral of the trace over the closed turn.
-/

namespace FourCycles.Saddle
open Set Filter Excursion
open scoped Topology
noncomputable section

theorem continuous_inverse {f g : ℝ → ℝ} {s t : Set ℝ} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hg : MapsTo g t s)
    (hl : LeftInvOn g f s) (hr : RightInvOn g f t) : ContinuousOn g t := by
  rw [continuousOn_iff_isClosed]
  intro u hu
  refine ⟨f '' (s ∩ u), ((hs.inter_right hu).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · exact fun h => ⟨⟨g x, ⟨hg h.2, h.1⟩, hr h.2⟩, h.2⟩
  · rintro ⟨⟨v, hv, rfl⟩, ht⟩
    exact ⟨show g (f v) ∈ u by rw [hl hv.1]; exact hv.2, ht⟩

theorem left_zero (p : Params) (hp : p.saddleRange) : left p 0 = p.A := by
  rw [← height_zero p, left_inv p hp (A_pos p hp) le_rfl]

theorem right_zero (p : Params) (hp : p.saddleRange) : right p 0 = p.A := by
  rw [← height_zero p, right_inv p hp le_rfl]

theorem left_cont (p : Params) (hp : p.saddleRange) {y : ℝ}
    (hy : 0 < y) (hA : y < p.A) : ContinuousOn (left p) (Icc 0 (height p y)) := by
  apply continuous_inverse (s := Icc y p.A) (f := height p) isCompact_Icc
  · exact fun t ht => (height_derivative p hp (hy.trans_le ht.1)).continuousAt.continuousWithinAt
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hx'
    · rw [left_zero p hp]; exact ⟨hA.le, le_rfl⟩
    obtain ⟨h₁, h₂, _⟩ := left_spec p hp hy hA ⟨hx', hx.2⟩
    exact ⟨h₁, h₂.le⟩
  · exact fun t ht => left_inv p hp (hy.trans_le ht.1) ht.2
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hx'
    · rw [left_zero p hp, height_zero]
    exact (left_spec p hp hy hA ⟨hx', hx.2⟩).2.2.1

theorem right_cont (p : Params) (hp : p.saddleRange) {y : ℝ}
    (hA : p.A < y) : ContinuousOn (right p) (Icc 0 (height p y)) := by
  apply continuous_inverse (s := Icc p.A y) (f := height p) isCompact_Icc
  · exact fun t ht =>
      (height_derivative p hp ((A_pos p hp).trans_le ht.1)).continuousAt.continuousWithinAt
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hx'
    · rw [right_zero p hp]; exact ⟨le_rfl, hA.le⟩
    obtain ⟨h₁, h₂, _⟩ := right_spec p hp hA ⟨hx', hx.2⟩
    exact ⟨h₁.le, h₂⟩
  · exact fun t ht => right_inv p hp ht.1
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hx'
    · rw [right_zero p hp, height_zero]
    exact (right_spec p hp hA ⟨hx', hx.2⟩).2.2.1

namespace TwoArcs

variable {p : Params} {L : Loop p.field} (d : TwoArcs p L)

def y (_ : TwoArcs p L) (t : ℝ) := (L.z t).2
def dy (_ : TwoArcs p L) (t : ℝ) := (p.field.eval (L.z t)).2
def lo := d.y d.a
def hi := d.y d.b

theorem middle : d.lo < p.A ∧ p.A < d.hi := d.straddle
theorem cy : d.y d.c = d.lo := congrArg Prod.snd d.closed
theorem y_deriv (t : ℝ) : HasDerivAt d.y (d.dy t) t := by
  simpa [y, dy] using! (L.ode t).hasFDerivAt.snd.hasDerivAt
theorem y_cont : Continuous d.y := L.continuous.snd

/-- The time at which an ordinate is visited on one monotone arc. -/
structure Arc (ε : ℝ) where
  τ : ℝ → ℝ
  unit : ε ^ 2 = 1
  cont : ContinuousOn τ (Icc d.lo d.hi)
  ordinate : ∀ z ∈ Icc d.lo d.hi, d.y (τ z) = z
  sign : ∀ z ∈ Ioo d.lo d.hi, 0 < ε * d.dy (τ z)
  bottom : d.dy (τ d.lo) = 0
  top : d.dy (τ d.hi) = 0

def riseTime := Function.invFunOn d.y (Icc d.a d.b)
def fallTime := Function.invFunOn d.y (Icc d.b d.c)

theorem rising_mono : StrictMonoOn d.y (Icc d.a d.b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) d.y_cont.continuousOn
  rw [interior_Icc]
  exact fun t ht => (d.y_deriv t).deriv.symm ▸ d.rising t ht

theorem falling_anti : StrictAntiOn d.y (Icc d.b d.c) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) d.y_cont.continuousOn
  rw [interior_Icc]
  exact fun t ht => (d.y_deriv t).deriv.symm ▸ d.falling t ht

theorem rise_end : d.riseTime d.lo = d.a ∧ d.riseTime d.hi = d.b :=
  ⟨d.rising_mono.injOn.leftInvOn_invFunOn ⟨le_rfl, d.ab.le⟩,
    d.rising_mono.injOn.leftInvOn_invFunOn ⟨d.ab.le, le_rfl⟩⟩

theorem fall_end : d.fallTime d.lo = d.c ∧ d.fallTime d.hi = d.b := by
  rw [← d.cy]
  exact ⟨d.falling_anti.injOn.leftInvOn_invFunOn ⟨d.bc.le, le_rfl⟩,
    d.falling_anti.injOn.leftInvOn_invFunOn ⟨le_rfl, d.bc.le⟩⟩

def up : d.Arc 1 := by
  have hs : SurjOn d.y (Icc d.a d.b) (Icc d.lo d.hi) :=
    intermediate_value_Icc d.ab.le d.y_cont.continuousOn
  refine ⟨d.riseTime, by norm_num, continuous_inverse isCompact_Icc d.y_cont.continuousOn
    hs.mapsTo_invFunOn d.rising_mono.injOn.leftInvOn_invFunOn hs.rightInvOn_invFunOn,
    hs.rightInvOn_invFunOn, ?_, ?_, ?_⟩
  · intro y hy
    have ht : d.riseTime y ∈ Icc d.a d.b := hs.mapsTo_invFunOn ⟨hy.1.le, hy.2.le⟩
    have he : d.y (d.riseTime y) = y := hs.rightInvOn_invFunOn ⟨hy.1.le, hy.2.le⟩
    rw [one_mul]
    apply d.rising
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro hx; rw [← hx] at he; exact hy.1.ne he
    · intro hx; rw [hx] at he; exact hy.2.ne' he
  · rw [d.rise_end.1]; exact d.turn_a
  · rw [d.rise_end.2]; exact d.turn_b

def down : d.Arc (-1) := by
  have hs : SurjOn d.y (Icc d.b d.c) (Icc d.lo d.hi) := by
    rw [← d.cy]
    exact intermediate_value_Icc' d.bc.le d.y_cont.continuousOn
  refine ⟨d.fallTime, by norm_num, continuous_inverse isCompact_Icc d.y_cont.continuousOn
    hs.mapsTo_invFunOn d.falling_anti.injOn.leftInvOn_invFunOn hs.rightInvOn_invFunOn,
    hs.rightInvOn_invFunOn, ?_, ?_, ?_⟩
  · intro y hy
    have ht : d.fallTime y ∈ Icc d.b d.c := hs.mapsTo_invFunOn ⟨hy.1.le, hy.2.le⟩
    have he : d.y (d.fallTime y) = y := hs.rightInvOn_invFunOn ⟨hy.1.le, hy.2.le⟩
    rw [neg_one_mul, neg_pos]
    apply d.falling
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro hx; rw [← hx] at he; exact hy.2.ne' he
    · intro hx; rw [hx, d.cy] at he; exact hy.1.ne he
  · rw [d.fall_end.1, dy, d.closed]; exact d.turn_a
  · rw [d.fall_end.2]; exact d.turn_b

theorem Arc.deriv {d : TwoArcs p L} {ε x : ℝ} (z : d.Arc ε) (hx : x ∈ Ioo d.lo d.hi) :
    HasDerivAt z.τ (d.dy (z.τ x))⁻¹ x := by
  have ht : Icc d.lo d.hi ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  apply HasDerivAt.of_local_left_inverse (z.cont.continuousAt ht) (d.y_deriv (z.τ x))
    (right_ne_zero_of_mul (z.sign x hx).ne')
  filter_upwards [ht] with t ht'
  exact z.ordinate t ht'

/-- Mechanical velocity, signed in physical time. -/
def v (t : ℝ) := S p (d.y t) * d.dy t / d.y t ^ 2
def trace (_ : TwoArcs p L) (t : ℝ) := p.field.trace (L.z t)
def clock (t : ℝ) := (∫ s in d.a..t, d.trace s) - (1 + 2 * p.q) * Real.log (d.y t)

theorem dy_eq (t : ℝ) : d.dy t = (L.z t).1 * d.y t + p.A * p.t := by
  rw [dy, Params.field_eval]
  rfl

theorem dy_deriv (t : ℝ) :
    HasDerivAt d.dy ((p.field.eval (L.z t)).1 * d.y t + (L.z t).1 * d.dy t) t := by
  have hx : HasDerivAt (fun x => (L.z x).1) (p.field.eval (L.z t)).1 t := by
    simpa using (L.ode t).hasFDerivAt.fst.hasDerivAt
  exact ((hx.mul (d.y_deriv t)).add_const (p.A * p.t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall d.dy_eq)

theorem trace_cont : Continuous d.trace := by
  have := L.continuous
  unfold trace Field.trace Poly.dx Poly.dy
  fun_prop

theorem clock_deriv (hq : 1 + 2 * p.q ≠ 0) (t : ℝ) :
    HasDerivAt d.clock (p.h (d.y t)) t := by
  have hf := d.trace_cont
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable d.a t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hy : d.y t ≠ 0 := (d.pos t).ne'
  have he : d.trace t = (1 + 2 * p.q) * d.dy t / d.y t + p.h (d.y t) := by
    rw [d.dy_eq, ← p.divergence _ hy hq]
    unfold trace Field.trace Poly.dx Poly.dy Params.field y
    ring
  convert! hd.sub (((d.y_deriv t).log hy).const_mul (1 + 2 * p.q)) using 1
  rw [he]
  ring

theorem clock_cycle :
    d.clock d.c - d.clock d.a = ∫ s in d.a..d.c, p.field.trace (L.z s) := by
  unfold clock trace
  rw [d.cy, intervalIntegral.integral_same]
  unfold lo
  ring

theorem v_cont : Continuous d.v := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hy : 0 < d.y t := d.pos t
  exact (((S_deriv p hy).comp t (d.y_deriv t)).mul (d.dy_deriv t) |>.div
    ((d.y_deriv t).pow 2) (pow_ne_zero _ hy.ne')).continuousAt

theorem height_velocity (t : ℝ) : heightD p (d.y t) * d.dy t = p.h (d.y t) * d.v t := by
  unfold v Params.h heightD
  ring

theorem v_deriv (hq : 1 + 2 * p.q ≠ 0) (t : ℝ) (hne : d.y t ≠ p.A) :
    HasDerivAt d.v (p.h (d.y t) * (d.v t - W p (d.y t))) t := by
  have hy : 0 < d.y t := d.pos t
  have he := (((S_deriv p hy).comp t (d.y_deriv t)).mul (d.dy_deriv t)).div
    ((d.y_deriv t).pow 2) (pow_ne_zero _ hy.ne')
  convert! he using 1
  simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold v W Sd Params.h
  rw [p.R_expand hy.ne', d.dy_eq, Params.field_eval]
  simp only [y] at hy hne ⊢
  unfold Params.t
  field_simp [hq, mul_comm p.q 2]
  unfold Params.k
  ring

/-- A wing of the height chart, closed at both section and turn. -/
structure Wing (Y : ℝ → ℝ) where
  h : ℝ
  pos : 0 < h
  zero : Y 0 = p.A
  stop : Y h = d.lo ∨ Y h = d.hi
  cont : ContinuousOn Y (Icc 0 h)
  middle : ∀ t ∈ Ioo 0 h, Y t ∈ Ioo d.lo d.hi
  eq : ∀ t ∈ Ioc 0 h, height p (Y t) = t
  deriv : ∀ t ∈ Ioc 0 h, HasDerivAt Y (heightD p (Y t))⁻¹ t

def inner (hp : p.saddleRange) : d.Wing (left p) where
  h := height p d.lo
  pos := height_pos p hp (d.pos d.a) d.middle.1.ne
  zero := left_zero p hp
  stop := .inl (left_inv p hp (d.pos d.a) d.middle.1.le)
  cont := left_cont p hp (d.pos d.a) d.middle.1
  middle t ht := by
    obtain ⟨h₁, h₂, h₃, _⟩ := left_spec p hp (d.pos d.a) d.middle.1 ⟨ht.1, ht.2.le⟩
    exact ⟨lt_of_le_of_ne h₁ (by intro he; rw [← he] at h₃; exact ht.2.ne' h₃),
      h₂.trans d.middle.2⟩
  eq t ht := (left_spec p hp (d.pos d.a) d.middle.1 ht).2.2.1
  deriv t ht := (left_spec p hp (d.pos d.a) d.middle.1 ht).2.2.2

def outer (hp : p.saddleRange) : d.Wing (right p) where
  h := height p d.hi
  pos := height_pos p hp (d.pos d.b) d.middle.2.ne'
  zero := right_zero p hp
  stop := .inr (right_inv p hp d.middle.2.le)
  cont := right_cont p hp d.middle.2
  middle t ht := by
    obtain ⟨h₁, h₂, h₃, _⟩ := right_spec p hp d.middle.2 ⟨ht.1, ht.2.le⟩
    exact ⟨d.middle.1.trans h₁, lt_of_le_of_ne h₂ (by intro he; rw [he] at h₃; exact ht.2.ne' h₃)⟩
  eq t ht := (right_spec p hp d.middle.2 ht).2.2.1
  deriv t ht := (right_spec p hp d.middle.2 ht).2.2.2

namespace Wing

variable {d : TwoArcs p L} {Y : ℝ → ℝ} (w : d.Wing Y) {ε : ℝ} (z : d.Arc ε)

theorem map : MapsTo Y (Icc 0 w.h) (Icc d.lo d.hi) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h₁
  · rw [w.zero]; exact ⟨d.middle.1.le, d.middle.2.le⟩
  rcases ht.2.eq_or_lt with rfl | h₂
  · rcases w.stop with he | he <;> rw [he]
    · exact ⟨le_rfl, (d.middle.1.trans d.middle.2).le⟩
    · exact ⟨(d.middle.1.trans d.middle.2).le, le_rfl⟩
  obtain ⟨ha, hb⟩ := w.middle t ⟨h₁, h₂⟩
  exact ⟨ha.le, hb.le⟩

theorem diff {t : ℝ} (ht : t ∈ Ioc 0 w.h) : Y t ≠ p.A := by
  intro he
  have hh := w.eq t ht
  rw [he, height_zero] at hh
  exact ht.1.ne hh

/-- Physical time, speed magnitude and elapsed time in the folded equation. -/
def time (_ : d.Wing Y) (z : d.Arc ε) (x : ℝ) := z.τ (Y x)
def speed (x : ℝ) := ε * d.v (w.time z x)
def elapsed (x : ℝ) := ε * (d.clock (w.time z x) - d.clock (z.τ p.A))

theorem y_time {x : ℝ} (hx : x ∈ Icc 0 w.h) : d.y (w.time z x) = Y x :=
  z.ordinate _ (w.map hx)

theorem time_cont : ContinuousOn (w.time z) (Icc 0 w.h) := z.cont.comp w.cont w.map

theorem speed_pos {x : ℝ} (hx : Y x ∈ Ioo d.lo d.hi) : 0 < w.speed z x := by
  have h := z.sign _ hx
  have hy : 0 < d.y (w.time z x) := d.pos _
  have ht : 0 < ε * d.dy (w.time z x) := h
  unfold speed v
  rw [← mul_div_assoc, mul_left_comm ε]
  exact div_pos (mul_pos (S_pos p hy) ht) (sq_pos_of_pos hy)

theorem speed_zero : w.speed z 0 = ε * d.v (z.τ p.A) := by simp only [speed, time, w.zero]
theorem elapsed_zero : w.elapsed z 0 = 0 := by simp [elapsed, time, w.zero]

theorem speed_stop : w.speed z w.h = 0 := by
  unfold speed v time
  rcases w.stop with he | he
  · rw [he, z.bottom, mul_zero, zero_div, mul_zero]
  · rw [he, z.top, mul_zero, zero_div, mul_zero]

theorem time_deriv {x : ℝ} (hx : x ∈ Ioo 0 w.h) :
    HasDerivAt (w.time z) (p.h (Y x) * d.v (w.time z x))⁻¹ x := by
  have hd := (z.deriv (w.middle x hx)).comp x (w.deriv x ⟨hx.1, hx.2.le⟩)
  have hy := w.y_time z ⟨hx.1.le, hx.2.le⟩
  have he := d.height_velocity (w.time z x)
  rw [hy] at he
  rw [← he, mul_inv_rev]
  exact hd

theorem equations (hq : 1 + 2 * p.q ≠ 0) {x : ℝ} (hx : x ∈ Ioo 0 w.h) :
    HasDerivAt (fun s => w.speed z s ^ 2 / 2) (ε * w.speed z x - W p (Y x)) x ∧
      HasDerivAt (w.elapsed z) (1 / w.speed z x) x := by
  have hy := w.y_time z ⟨hx.1.le, hx.2.le⟩
  have hne := w.diff ⟨hx.1, hx.2.le⟩
  have hy' : 0 < Y x := hy ▸ d.pos (w.time z x)
  have hH : p.h (Y x) ≠ 0 := by
    have := sub_ne_zero.mpr hne
    unfold Params.h
    positivity
  have hspeed := (w.speed_pos z (w.middle x hx)).ne'
  have heps : ε ≠ 0 := left_ne_zero_of_mul hspeed
  have hv : d.v (w.time z x) ≠ 0 := right_ne_zero_of_mul hspeed
  have hd := w.time_deriv z hx
  have hvel := (d.v_deriv hq _ (hy.trans_ne hne)).comp x hd
  have hclock := (d.clock_deriv hq _).comp x hd
  rw [hy] at hvel hclock
  constructor
  · convert! ((hvel.const_mul ε).pow 2).div_const 2 using 1
    simp only [speed, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    linear_combination W p (Y x) * z.unit
  · convert! (hclock.sub_const (d.clock (z.τ p.A))).const_mul ε using 1
    unfold speed
    field_simp
    exact z.unit.symm

def leg (hq : 1 + 2 * p.q ≠ 0) : Leg 0 w.h ε (W p ∘ Y) where
  speed := w.speed z
  clock := w.elapsed z
  cont := continuousOn_const.mul (d.v_cont.comp_continuousOn (w.time_cont z))
  ctime := by
    have hc : Continuous d.clock := continuous_iff_continuousAt.mpr fun t => (d.clock_deriv hq t).continuousAt
    exact continuousOn_const.mul ((hc.comp_continuousOn (w.time_cont z)).sub continuousOn_const)
  pos x hx := w.speed_pos z (w.middle x hx)
  energy x hx := (w.equations z hq hx).1
  time x hx := (w.equations z hq hx).2

end Wing

theorem force_cont (hq : 1 + 2 * p.q ≠ 0) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    ContinuousAt (W p) y := by
  have hs := (S_deriv p hy).continuousAt
  have hd : (y - p.A) * (1 + y) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) (by positivity)
  have hd' : (1 + 2 * p.q) * y ≠ 0 := mul_ne_zero hq hy.ne'
  unfold W Params.R Params.xNull
  fun_prop (disch := assumption)

namespace Wing

variable {d : TwoArcs p L} {Y : ℝ → ℝ} (w : d.Wing Y)

/-- The descending arc gives the outgoing leg on both wings. -/
def flight (hq : 1 + 2 * p.q ≠ 0) : Flight (W p ∘ Y) where
  h := w.h
  h_pos := w.pos
  p := w.leg d.down hq
  n := w.leg d.up hq
  p_zero := w.elapsed_zero d.down
  n_zero := w.elapsed_zero d.up
  p_rest := w.speed_stop d.down
  n_rest := w.speed_stop d.up
  p_pos := w.speed_pos d.down (by rw [w.zero]; exact d.middle)
  n_pos := w.speed_pos d.up (by rw [w.zero]; exact d.middle)
  continuous := by
    intro x hx
    have hy : 0 < Y x := (d.pos d.a).trans_le (w.map ⟨hx.1.le, hx.2⟩).1
    exact ((force_cont hq hy (w.diff hx)).comp (w.deriv x hx).continuousAt).continuousWithinAt

theorem match_flight {Z : ℝ → ℝ} (v : d.Wing Z) (hq : 1 + 2 * p.q ≠ 0) :
    (w.flight hq).Match (v.flight hq) := by
  exact ⟨(w.speed_zero d.down).trans (v.speed_zero d.down).symm,
    (w.speed_zero d.up).trans (v.speed_zero d.up).symm⟩

theorem duration (hq : 1 + 2 * p.q ≠ 0) :
    (w.flight hq).duration = d.clock (d.fallTime p.A) - d.clock (d.fallTime (Y w.h)) +
      d.clock (d.riseTime (Y w.h)) - d.clock (d.riseTime p.A) := by
  change (-1) * (d.clock (d.fallTime (Y w.h)) - d.clock (d.fallTime p.A)) +
    1 * (d.clock (d.riseTime (Y w.h)) - d.clock (d.riseTime p.A)) = _
  ring

end Wing

private theorem W_left_pos {y : ℝ} (hy : 0 < y) (hA : y < p.A) (hR : 0 < p.R y) :
    0 < W p y := div_pos_of_neg_of_neg
  (mul_neg_of_neg_of_pos (neg_neg_of_pos (S_pos p hy)) hR)
  (mul_neg_of_neg_of_pos (sub_neg.mpr hA) (by linarith))

private theorem W_right_pos {y : ℝ} (hy : 0 < y) (hA : p.A < y) (hR : p.R y < 0) :
    0 < W p y := div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (S_pos p hy)) hR)
      (mul_pos (sub_pos.mpr hA) (by linarith))

/-- Fields of the returned match use the exact two height inverses. -/
def paired (hp : p.saddleRange) : Flights p where
  l := left p
  n := right p
  i := (d.inner hp).flight hp.2.2.2
  e := (d.outer hp).flight hp.2.2.2
  common := (d.outer hp).match_flight (d.inner hp) hp.2.2.2
  left t ht := by
    obtain ⟨hy, hA, he, _⟩ := left_spec p hp (d.pos d.a) d.middle.1 ht
    exact ⟨(d.pos d.a).trans_le hy, hA, he⟩
  right t ht := by
    obtain ⟨hA, _, he, _⟩ := right_spec p hp d.middle.2 ht
    exact ⟨hA, he⟩
  l_deriv := (d.inner hp).deriv
  n_deriv := (d.outer hp).deriv
  turn := by
    change 0 < W p (right p (height p d.hi))
    rw [right_inv p hp d.middle.2.le]
    exact W_right_pos (d.pos d.b) d.middle.2 d.top
  restoring ha t ht := by
    obtain ⟨h₁, h₂, _⟩ := right_spec p hp d.middle.2 ht
    exact W_right_pos (hp.1.trans h₁) h₁ (d.restoring ha _ ⟨h₁, h₂⟩)
  restoring_left ha t ht := by
    obtain ⟨h₁, h₂, _⟩ := left_spec p hp (d.pos d.a) d.middle.1 ht
    exact W_left_pos ((d.pos d.a).trans_le h₁) h₂ (d.restoring_left ha _ ⟨h₁, h₂⟩)

/-- Physical divergence integrated around one period. -/
theorem paired_duration (hp : p.saddleRange) :
    (d.paired hp).e.duration - (d.paired hp).i.duration =
      ∫ t in d.a..d.c, p.field.trace (L.z t) := by
  have hl : left p (d.inner hp).h = d.lo := left_inv p hp (d.pos d.a) d.middle.1.le
  have hr : right p (d.outer hp).h = d.hi := right_inv p hp d.middle.2.le
  change ((d.outer hp).flight hp.2.2.2).duration - ((d.inner hp).flight hp.2.2.2).duration = _
  rw [Wing.duration, Wing.duration, hr, hl, d.rise_end.1, d.rise_end.2, d.fall_end.1, d.fall_end.2,
    ← d.clock_cycle]
  ring

theorem flights (hp : p.saddleRange) :
    ∃ z : Flights p, z.e.duration - z.i.duration = ∫ t in d.a..d.c, p.field.trace (L.z t) :=
  ⟨d.paired hp, d.paired_duration hp⟩

end TwoArcs
end
end FourCycles.Saddle
