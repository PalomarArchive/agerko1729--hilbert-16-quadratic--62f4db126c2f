module

public import FourCycles.CubicRealization
public import FourCycles.CubicModelRows
public import FourCycles.MeasuredVariation
public import FourCycles.Folding
public import FourCycles.RestrictedLines

@[expose] public section

/-!
# The measured wave of the comparison polynomial

The model has the required duration, launch speeds and response data
from a single analytic kinetic family. Use the auxiliary height before
folding so the pole is a regular transverse section as well.
-/

noncomputable section

namespace FourCycles.Response.Traversal.Profile

open Set Filter
open scoped Topology

variable {M τ : ℝ → ℝ} {E r : ℝ} {v : Traversal M τ E} (d : v.Profile)

include d in
theorem wave_cont : ContinuousOn v.z (Icc 0 (τ E)) := by
  have h := Order.extend d.curve.zcont d.curve.z_zero
  have he : d.curve.z 0 = 0 := by
    change v.z 0 = 0
    simp [v.z_eq, v.speed_stop.1, v.speed_stop.2]
  have hh := Function.update_eq_self 0 d.curve.z
  rw [he] at hh
  rwa [hh] at h

def asWave (f : v.Folding) (hr : r = τ E) : Order.Wave r where
  toCurve := Order.Wave.takeCurve d.curve hr.le
  U := f.U
  p := v.p
  n := v.n
  W := f.W
  S := f.S
  Uc := hr.symm ▸ f.Uc
  pc := hr.symm ▸ v.speed_cont.1
  nc := hr.symm ▸ v.speed_cont.2
  zc := by change ContinuousOn v.z _; rw [hr]; exact d.wave_cont
  zero := by rw [hr, Folding.U, Function.comp_apply, v.Xstart, f.origin]
  p0 := v.speed_stop.1
  n0 := v.speed_stop.2
  speeds _ ht := v.velocities ⟨ht.1, ht.2.trans_eq hr⟩
  ratio t _ := v.z_eq t
  companion t ht := by
    change v.σ t = _
    rw [Traversal.σ, f.folded _ (v.X_interior ⟨ht.1, ht.2.trans_eq hr⟩)]
    rfl
  value _ ht := f.input_eq (v.X_interior ⟨ht.1, ht.2.trans_eq hr⟩)
  slope x hx := by
    rw [Folding.U, Function.comp_apply, v.Xstop] at hx
    exact f.slope _ hx
  Ud _ ht := f.Ud ⟨ht.1, ht.2.trans_eq hr⟩
  pd t ht := by
    have ht' : t ∈ Ioo 0 (τ E) := ⟨ht.1, ht.2.trans_eq hr⟩
    have he := (v.speed_derivatives ht').1
    rw [f.folded _ (v.X_interior ht')] at he
    exact he
  nd t ht := by
    have ht' : t ∈ Ioo 0 (τ E) := ⟨ht.1, ht.2.trans_eq hr⟩
    have he := (v.speed_derivatives ht').2
    rw [f.folded _ (v.X_interior ht')] at he
    exact he

end FourCycles.Response.Traversal.Profile

namespace FourCycles.Cubic.ModelFlight

open Set Filter
open scoped Topology ContDiff

namespace Polynomial.Pair

variable {q : Polynomial} {p n : ℝ} (w : q.Pair p n)

def fold : w.traversal.Folding where
  H := q.X
  W := q.W
  S := deriv q.W
  origin := q.X_zero
  height := fun x _ => q.X_deriv x
  folded := by
    intro x hx
    change -(-q.a x) / q.b x = q.W (q.X x)
    rw [W, q.RX hx.1.le, neg_neg]
  slope := fun _ hx => (q.W_deriv (q.shape_pos hx.1)).differentiableAt.hasDerivAt

theorem data :
    w.traversal.z (w.τ (E (p := p))) = Response.z p n ∧
    w.traversal.T (w.τ (E (p := p))) =
      Response.T (Response.Q (w.τ (E (p := p))) p n) (deriv w.τ (E (p := p))) ∧
    w.traversal.G (w.τ (E (p := p))) =
      Response.G (Response.Q (w.τ (E (p := p))) p n) (deriv w.τ (E (p := p))) (iteratedDeriv 2 w.τ (E (p := p))) := by
  have hh := w.traversal.data
  have he : Real.sqrt (2 * E (p := p)) = p := w.start_speed
  have hn : Real.sqrt (2 * w.M (E (p := p))) = n := by
    rw [w.end_energy, w.end_value, neg_sq]
    exact start_eq w.down.2.1.le
  simpa only [he, hn] using hh

end Polynomial.Pair

namespace Datum

variable {t z T : ℝ} (m : Datum t z T)

def launchE := m.c.p ^ 2 / 2

theorem elapsed : m.pair.τ m.launchE = t := m.pair.duration_eq.trans m.duration

def wave := m.pair.profile.asWave m.pair.fold m.elapsed.symm

theorem asymmetry : Response.z m.c.p m.c.n = z := by
  have hz := m.c.z_pos
  have hh := sub_pos.mpr m.c.z_lt_one
  have hd := m.c.d_pos
  have hn := (add_pos m.c.p_pos m.c.n_pos).ne'
  apply (div_eq_iff hn).mpr
  unfold Closure.Coordinates.p Closure.Coordinates.n
  field_simp
  ring

theorem op_eq {u : ℝ} (hu : u ≠ 0) : Velocity.op m.poly.f u = m.c.coeff.D u := by
  rw [Velocity.op, m.polynomial, ← m.c.coeff_value, (m.c.coeff.first hu).deriv]
  exact mul_div_cancel_left₀ _ hu

theorem op₂_eq {u : ℝ} (hu : u ≠ 0) : Velocity.op (Velocity.op m.poly.f) u = m.c.coeff.DD u := by
  have he : Velocity.op m.poly.f =ᶠ[𝓝 u] m.c.coeff.D :=
    (eventually_ne_nhds hu).mono (fun x hx => m.op_eq hx)
  rw [Velocity.op, he.deriv_eq, (m.c.coeff.second hu).deriv]
  exact mul_div_cancel_left₀ _ hu

theorem readings : m.wave.z t = z ∧ m.pair.traversal.T t = T ∧
    m.pair.traversal.G t = Closure.Motion.response (t, z, T) := by
  let w := m.pair
  have he : w.τ (Polynomial.Pair.E (p := m.c.p)) = t := m.elapsed
  have hd := w.data
  rw [he] at hd
  have hf : ContDiff ℝ 2 m.poly.f := by unfold Polynomial.f; fun_prop
  have hn : Polynomial.start (Polynomial.Pair.E (p := m.c.p)) ^ 2 - w.terminal (Polynomial.Pair.E (p := m.c.p)) ^ 2 = 1 := by
    rw [w.start_speed, w.end_value, neg_sq]
    exact m.c.normalized_energy.1
  have hm : m.poly.f (Polynomial.start (Polynomial.Pair.E (p := m.c.p))) =
      Real.exp (w.τ (Polynomial.Pair.E (p := m.c.p)) / 2) := by rw [w.start_speed, he]; exact m.launch_eq
  have hi := Velocity.normalized_responses hf w.endpoints hn hm
  have hτ : Velocity.duration m.poly.f Polynomial.start w.terminal = w.τ := rfl
  simp only [hτ, w.start_speed, w.end_value, neg_neg, he] at hi
  have hp := m.c.p_pos.ne'
  have hv := neg_ne_zero.mpr m.c.n_pos.ne'
  rw [m.op₂_eq hp, m.op₂_eq hv, m.op_eq hp, m.op_eq hv, m.launch_eq, m.terminal_eq] at hi
  have hG : Closure.Motion.response (t, z, T) = m.c.G := m.toMatch.response_eq
  refine ⟨hd.1.trans m.asymmetry, (hd.2.1.trans hi.1).trans m.first, ?_⟩
  rw [hG, Closure.Coordinates.G, m.launch, m.terminal]
  exact hd.2.2.trans hi.2

theorem endpoints : m.wave.p t = m.c.p ∧ m.wave.n t = m.c.n := by
  let w := m.pair
  have he : w.τ (Polynomial.Pair.E (p := m.c.p)) = t := m.elapsed
  have h := w.traversal.speed_start
  rw [he, w.end_energy, w.end_value, neg_sq] at h
  exact ⟨h.1.trans w.start_speed, h.2.trans (Polynomial.start_eq m.c.n_pos.le)⟩

def varying : Response.Order.Varying t :=
  (m.pair.traversal.varying m.pair.rest.2.1 m.pair.turn_curvature m.pair.rest.2.2.ne').take m.elapsed.ge

theorem aligned : m.varying.toCurve = m.wave.toCurve := rfl

theorem end_rate : Closure.Motion.velocity (t, z, T) =
    (1 - m.wave.z t ^ 2) / 2 - 2 * m.wave.z t * m.wave.W 0 / m.wave.speed t := by
  rw [Closure.Motion.speed (u := (t, z, T)) m.toMatch, m.readings.1, Response.Order.Wave.speed,
    m.endpoints.1, m.endpoints.2, show m.wave.W 0 = m.c.force from m.speed]
  rfl

theorem regular_shape (hr : 0 < m.c.coeff.a₁) : 0 < m.poly.shape 0 := by
  have hs : 0 < m.poly.s := div_pos hr (mul_pos (by norm_num) m.poly.A_pos)
  simpa only [Polynomial.shape, mul_zero, add_zero] using sq_pos_of_pos hs

end Datum
end FourCycles.Cubic.ModelFlight
