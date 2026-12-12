module

public import FourCycles.CubicModelForce
public import FourCycles.DoubleGraph

@[expose] public section

/-!
# From the closed polynomial to a two-leg excursion

Invert the increasing primitives on the positive and negative velocity
intervals. Their common terminal value fixes one turn height. The
kinetic polynomial stays positive and its logarithm gives both clocks.
-/

noncomputable section

namespace FourCycles.Cubic.ModelFlight.Polynomial

open Set Filter DoubleParams
open scoped Topology

variable {q : Polynomial} {δ v B x : ℝ}

structure Leg (q : Polynomial) (δ v B : ℝ) where
  turn : q.Turn B
  range : q.valid δ v
  value : q.η δ v = B
  I : Pullback (q.η δ) 0 v 0 B

def makeLeg (h : q.Turn B) (hv : q.valid δ v) (he : q.η δ v = B) : q.Leg δ v B :=
  ⟨h, hv, he, Classical.choice (Pullback.of_mono hv.2.1.le hv.cont hv.mono (q.η_zero δ) he)⟩

namespace Leg

variable (g : q.Leg δ v B)

def H := q.X g.turn.r
def y (x : ℝ) := B - q.phase (q.R x)
def U (x : ℝ) := δ * g.I.x (y (q := q) (B := B) x)
def V (x : ℝ) := q.velocity (q.R x) (g.U x)
def speed (x : ℝ) := δ * g.V x
def valueP (x : ℝ) := q.P.value x (g.V x)
def clock (x : ℝ) := δ * (Real.log (q.f (δ * v)) - Real.log (g.valueP x))

theorem H_pos : 0 < g.H := by
  simpa only [X_zero] using! q.X_mono (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) g.turn.pos.le g.turn.pos

theorem ready_at (hx : x ∈ Icc 0 g.H) : q.ready (q.R x) :=
  g.turn.regular.of_le (q.R_range g.turn.pos.le hx).1

theorem y_range (hx : x ∈ Icc 0 g.H) : y (q := q) (B := B) x ∈ Icc 0 B := by
  have hh := (q.R_range g.turn.pos.le hx).1
  have hm := g.turn.regular.phase_mono.monotoneOn
  have h₁ := hm ⟨le_rfl, g.turn.pos.le⟩ hh hh.1
  have h₂ := hm hh ⟨g.turn.pos.le, le_rfl⟩ hh.2
  rw [phase_zero] at h₁
  rw [g.turn.value] at h₂
  exact ⟨sub_nonneg.mpr h₂, sub_le_self _ h₁⟩

theorem y_inside (hx : x ∈ Ioo 0 g.H) : y (q := q) (B := B) x ∈ Ioo 0 B := by
  have hh := q.R_inside g.turn.pos.le hx
  have he := g.turn.regular.phase_mono (Ioo_subset_Icc_self hh) ⟨g.turn.pos.le, le_rfl⟩ hh.2
  rw [g.turn.value] at he
  exact ⟨sub_pos.mpr he, sub_lt_self _ ((g.ready_at (Ioo_subset_Icc_self hx)).phase_pos hh.1)⟩

theorem U_range (hx : x ∈ Icc 0 g.H) :
    0 < q.f (g.U x) ∧ 0 < q.den (q.R x) (g.U x) ∧ q.phase (q.R x) + q.ρ (g.U x) = B := by
  have h₁ := g.I.closed (g.y_range hx)
  have h₂ := g.I.right _ (g.y_range hx)
  have he : q.phase (q.R x) + q.η δ (g.I.x (y (q := q) (B := B) x)) = B := by
    rw [h₂, y]; ring
  exact ⟨g.range.2.2 _ h₁, g.range.den_pos (g.ready_at hx) h₁ (he.trans g.value.symm), he⟩

theorem U_cont : ContinuousOn g.U (Icc 0 g.H) := by
  have h : ContinuousOn (y (q := q) (B := B)) (Icc 0 g.H) :=
    continuousOn_const.sub (g.turn.regular.phase_cont.comp q.R_cont.continuousOn
      (fun _ hx => (q.R_range g.turn.pos.le hx).1))
  exact continuousOn_const.mul (g.I.cont.comp h (fun _ hx => g.y_range hx))

theorem V_cont : ContinuousOn g.V (Icc 0 g.H) := by
  have h₁ := (q.a_cont.comp q.R_cont).continuousOn (s := Icc 0 g.H)
  have h₂ := q.R_cont.continuousOn (s := Icc 0 g.H)
  exact (h₁.mul g.U_cont).div (continuousOn_const.sub ((continuousOn_const.mul h₂).mul g.U_cont))
    (fun x hx => (g.U_range hx).2.1.ne')

@[simp] theorem U_zero : g.U 0 = δ * v := by
  simp only [U, y, R_zero, phase_zero, sub_zero]
  have he := g.I.left v ⟨g.range.2.1.le, le_rfl⟩
  rw [g.value] at he
  rw [he]

@[simp] theorem U_turn : g.U g.H = 0 := by
  simp only [U, y, H, q.RX g.turn.pos.le, g.turn.value, sub_self]
  have he := g.I.left 0 ⟨le_rfl, g.range.2.1.le⟩
  rw [η_zero] at he
  rw [he, mul_zero]

@[simp] theorem V_zero : g.V 0 = δ * v := by
  simp only [V, R_zero, U_zero, velocity, den, mul_zero, zero_mul, sub_zero, a_zero,
    mul_div_cancel_left₀ _ q.A_pos.ne']

@[simp] theorem V_turn : g.V g.H = 0 := by simp [V, velocity]

@[simp] theorem speed_zero : g.speed 0 = v := by
  rw [speed, g.V_zero, ← mul_assoc, ← pow_two, g.range.1, one_mul]

theorem speed_pos (hx : x ∈ Ioo 0 g.H) : 0 < g.speed x := by
  have hp := (g.I.interior (g.y_inside hx)).1
  have he : δ * g.U x = g.I.x (y (q := q) (B := B) x) := by
    rw [U, ← mul_assoc, ← pow_two, g.range.1, one_mul]
  have hh := (g.ready_at (Ioo_subset_Icc_self hx)).pos
  have hd := (g.U_range (Ioo_subset_Icc_self hx)).2.1
  rw [speed, V, velocity, ← mul_div_assoc, mul_left_comm, he]
  positivity

theorem U_deriv (hx : x ∈ Ioo 0 g.H) :
    HasDerivAt g.U (-q.f (g.U x) / (g.U x * q.a (q.R x) * q.b (q.R x))) x := by
  have hs := q.shape_pos hx.1
  have hr := g.ready_at (Ioo_subset_Icc_self hx)
  have hi := g.I.interior (g.y_inside hx)
  have ho := (g.U_range (Ioo_subset_Icc_self hx)).1
  let w := g.I.x (y (q := q) (B := B) x)
  have hw : 0 < w := hi.1
  have hd : HasDerivAt (q.η δ) (w / q.f (g.U x)) w := g.range.deriv (Ioo_subset_Icc_self hi)
  have hh := g.I.deriv (g.y_inside hx) hd (div_ne_zero hw.ne' ho.ne')
  have hv := (hr.phase_deriv.comp x (q.R_deriv hs)).const_sub B
  apply ((hh.comp x hv).const_mul δ).congr_deriv
  change δ * ((w / q.f (g.U x))⁻¹ * -(1 / q.a (q.R x) * (1 / q.b (q.R x)))) =
    -q.f (g.U x) / (δ * w * q.a (q.R x) * q.b (q.R x))
  field_simp [g.range.δ_ne, hr.pos.ne', (q.b_pos_of_shape hs).ne']
  rw [g.range.1]

theorem V_deriv (hx : x ∈ Ioo 0 g.H) : HasDerivAt g.V (-1 - q.W x / g.V x) x := by
  have hn : g.U x ≠ 0 := mul_ne_zero g.range.δ_ne (g.I.interior (g.y_inside hx)).1.ne'
  exact q.velocity_deriv (q.shape_pos hx.1) (g.ready_at (Ioo_subset_Icc_self hx)).pos
    hn (g.U_range (Ioo_subset_Icc_self hx)).2.1 (g.U_deriv hx)

theorem energy (hx : x ∈ Ioo 0 g.H) :
    HasDerivAt (fun y => g.speed y ^ 2 / 2) (-δ * g.speed x - q.W x) x := by
  have hv := (g.speed_pos hx).ne'
  have hn : g.V x ≠ 0 := right_ne_zero_of_mul hv
  apply ((((g.V_deriv hx).const_mul δ).pow 2).div_const 2).congr_deriv
  dsimp [speed]
  field_simp
  rw [g.range.1]
  ring

theorem P_pos (hx : x ∈ Icc 0 g.H) : 0 < g.valueP x := by
  obtain ⟨hf, hd, _⟩ := g.U_range hx
  have ha := (g.ready_at hx).pos
  have hp := q.A_pos
  rw [valueP, V, q.projective rfl hd.ne']
  positivity

theorem P_cont : ContinuousOn g.valueP (Icc 0 g.H) := by
  have hv := g.V_cont
  have hr := q.R_cont
  unfold valueP Velocity.Coefficients.value P a b k
  fun_prop

theorem P_deriv (hx : x ∈ Ioo 0 g.H) : HasDerivAt g.valueP (-g.valueP x / g.V x) x := by
  have hv := g.V_deriv hx
  have hn : g.V x ≠ 0 := right_ne_zero_of_mul (g.speed_pos hx).ne'
  have h := q.propagates (q.shape_pos hx.1)
  have h₁ := h.linear.mul hv
  have h₂ := h.quadratic.mul (hv.pow 2)
  have h₃ := (hv.pow 3).const_mul q.P.a₃
  apply (((h.constant.add h₁).add h₂).add h₃).congr_deriv
  dsimp [valueP, Velocity.Coefficients.value]
  rw [h.force]
  field_simp
  ring

theorem clock_cont : ContinuousOn g.clock (Icc 0 g.H) :=
  continuousOn_const.mul (continuousOn_const.sub (g.P_cont.log (fun _ hx => (g.P_pos hx).ne')))

theorem time (hx : x ∈ Ioo 0 g.H) : HasDerivAt g.clock (1 / g.speed x) x := by
  have hv := (g.P_pos (Ioo_subset_Icc_self hx)).ne'
  have hn : g.V x ≠ 0 := right_ne_zero_of_mul (g.speed_pos hx).ne'
  apply ((((g.P_deriv hx).log hv).const_sub (Real.log (q.f (δ * v)))).const_mul δ).congr_deriv
  unfold speed
  field_simp [g.range.δ_ne]
  exact g.range.1

@[simp] theorem clock_zero : g.clock 0 = 0 := by
  simp only [clock, valueP, V_zero, q.P_zero, sub_self, mul_zero]

theorem clock_turn : g.clock g.H = δ * (Real.log (q.f (δ * v)) - Real.log (q.P.value g.H 0)) := by
  rw [clock, valueP, g.V_turn]

def kinetic (ε : ℝ) (he : ε = -δ) : Excursion.Leg 0 g.H ε q.W where
  speed := g.speed
  clock := g.clock
  cont := continuousOn_const.mul g.V_cont
  ctime := g.clock_cont
  pos := fun _ hx => g.speed_pos hx
  energy := fun _ hx => by rw [he]; exact g.energy hx
  time := fun _ hx => g.time hx

end Leg

structure Pair (q : Polynomial) (p n : ℝ) where
  up : q.valid 1 p
  down : q.valid (-1) n
  closed : q.η (-1) n = q.η 1 p

variable {p n : ℝ}

theorem pair (hp : 0 < p) (hn : 0 < n) (hf : ∀ u ∈ Icc (-n) p, 0 < q.f u)
    (he : Velocity.closure q.f (-n) p = 0) : Nonempty (q.Pair p n) := by
  have hi : ContinuousOn (fun u => u / q.f u) (Icc (-n) p) :=
    continuousOn_id.div q.f_cont.continuousOn (fun u hu => (hf u hu).ne')
  have ha := (hi.mono (Icc_subset_Icc_right hp.le)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (neg_nonpos.mpr hn.le)
  have hb := (hi.mono (Icc_subset_Icc_left (neg_nonpos.mpr hn.le))).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hp.le
  have hh := intervalIntegral.integral_add_adjacent_intervals ha hb
  change _ = Velocity.closure q.f (-n) p at hh
  rw [he, intervalIntegral.integral_symm] at hh
  refine ⟨⟨⟨by norm_num, hp, ?_⟩, ⟨by norm_num, hn, ?_⟩, ?_⟩⟩
  · intro x hx; rw [one_mul]; exact hf _ ⟨(neg_nonpos.mpr hn.le).trans hx.1, hx.2⟩
  · intro x hx; rw [neg_one_mul]; exact hf _ ⟨neg_le_neg hx.2, (neg_nonpos.mpr hx.1).trans hp.le⟩
  · simp only [η, neg_one_mul, one_mul, ρ]
    linarith only [hh]

namespace Pair
variable (w : q.Pair p n)

def top : q.Turn (q.η 1 p) := Classical.choice (turn w.up)
def outgoing := makeLeg w.top w.up rfl
def incoming := makeLeg w.top w.down w.closed
def H := q.X w.top.r
theorem H_pos : 0 < w.H := w.outgoing.H_pos

theorem force (hx : x ∈ Ioc 0 w.H) : 0 < q.W x :=
  q.force_pos (q.shape_pos hx.1) (w.outgoing.ready_at (Ioc_subset_Icc_self hx)).pos

def flight : Excursion.Flight q.W where
  h := w.H
  h_pos := w.H_pos
  p := w.outgoing.kinetic (-1) rfl
  n := w.incoming.kinetic 1 (by norm_num)
  p_zero := w.outgoing.clock_zero
  n_zero := w.incoming.clock_zero
  p_rest := by change w.outgoing.speed w.outgoing.H = 0; simp [Leg.speed]
  n_rest := by change w.incoming.speed w.incoming.H = 0; simp [Leg.speed]
  p_pos := by change 0 < w.outgoing.speed 0; rw [Leg.speed_zero]; exact w.up.2.1
  n_pos := by change 0 < w.incoming.speed 0; rw [Leg.speed_zero]; exact w.down.2.1
  continuous := fun _ hx => (q.W_deriv (q.shape_pos hx.1)).continuousAt.continuousWithinAt

theorem speeds : w.flight.p.speed 0 = p ∧ w.flight.n.speed 0 = n :=
  ⟨w.outgoing.speed_zero, w.incoming.speed_zero⟩

theorem out_eq : w.flight.p.clock w.flight.h =
    Real.log (q.f p) - Real.log (q.P.value w.H 0) := by
  have h := w.outgoing.clock_turn
  rw [one_mul, one_mul] at h
  exact h

theorem in_eq : w.flight.n.clock w.flight.h =
    -(Real.log (q.f (-n)) - Real.log (q.P.value w.H 0)) := by
  have h := w.incoming.clock_turn
  rw [neg_one_mul, neg_one_mul] at h
  exact h

theorem duration : w.flight.duration = Real.log (q.f p) - Real.log (q.f (-n)) := by
  rw [Excursion.Flight.duration, w.out_eq, w.in_eq]
  ring

end Pair

/-- Polynomial-to-excursion direction of Lemma 4.4. -/
theorem realizes (hp : 0 < p) (hn : 0 < n) (hf : ∀ u ∈ Icc (-n) p, 0 < q.f u)
    (he : Velocity.closure q.f (-n) p = 0) :
    ∃ w : Excursion.Flight q.W, w.p.speed 0 = p ∧ w.n.speed 0 = n ∧
      w.duration = Real.log (q.f p) - Real.log (q.f (-n)) ∧ ∀ x ∈ Ioc 0 w.h, 0 < q.W x := by
  obtain ⟨w⟩ := pair hp hn hf he
  exact ⟨w.flight, w.speeds.1, w.speeds.2, w.duration, fun _ hx => w.force hx⟩

end FourCycles.Cubic.ModelFlight.Polynomial
