module

public import FourCycles.CubicCoordinates
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Linearized endpoint equations and the partial derivatives (4.18)

A variation may have a simple pole at zero velocity. The closure
condition in the linearized system uses the polynomial `v g`, which
extends through that pole. The two endpoint conditions, variation of
the first response, residue and integral determine the variation.
-/

noncomputable section

namespace FourCycles.Cubic.Closure

open Set MeasureTheory

/-- A cubic polynomial plus a possible term `res / v`. -/
structure Variation where
  res : ℝ
  a₀ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  a₃ : ℝ

namespace Variation

variable (g : Variation)

def weighted (v : ℝ) := g.res + v * (g.a₀ + g.a₁ * v + g.a₂ * v ^ 2 + g.a₃ * v ^ 3)
def value (v : ℝ) := g.res / v + g.a₀ + g.a₁ * v + g.a₂ * v ^ 2 + g.a₃ * v ^ 3
def D (v : ℝ) := -g.res / v ^ 3 + g.a₁ / v + 2 * g.a₂ + 3 * g.a₃ * v
def DD (v : ℝ) := 3 * g.res / v ^ 5 - g.a₁ / v ^ 3 + 3 * g.a₃ / v

theorem regular {v : ℝ} (hv : v ≠ 0) : v * g.value v = g.weighted v := by
  unfold value weighted
  field_simp
  ring

theorem first {v : ℝ} (hv : v ≠ 0) : HasDerivAt g.value (v * g.D v) v := by
  have h := hasDerivAt_id' v
  apply ((((((hasDerivAt_const v g.res).fun_div h hv).add_const g.a₀).add
    (h.const_mul g.a₁)).add ((h.pow 2).const_mul g.a₂)).add
    ((h.pow 3).const_mul g.a₃)).congr_deriv
  unfold D
  dsimp
  field_simp
  ring

theorem second {v : ℝ} (hv : v ≠ 0) : HasDerivAt g.D (v * g.DD v) v := by
  have h := hasDerivAt_id' v
  apply (((((hasDerivAt_const v (-g.res)).div (h.pow 3) (pow_ne_zero _ hv)).add
    ((hasDerivAt_const v g.a₁).div h hv)).add_const (2 * g.a₂)).add
    (h.const_mul (3 * g.a₃))).congr_deriv
  unfold DD
  dsimp
  field_simp
  ring

/-- A linear combination in coefficient space. -/
def combination (a b c : ℝ) (f g h : Variation) : Variation :=
  ⟨a * f.res + b * g.res + c * h.res, a * f.a₀ + b * g.a₀ + c * h.a₀,
    a * f.a₁ + b * g.a₁ + c * h.a₁, a * f.a₂ + b * g.a₂ + c * h.a₂,
    a * f.a₃ + b * g.a₃ + c * h.a₃⟩

theorem weighted_combination (a b c : ℝ) (f g h : Variation) (v : ℝ) :
    (combination a b c f g h).weighted v = a * f.weighted v + b * g.weighted v + c * h.weighted v := by
  unfold weighted combination
  ring

theorem D_combination (a b c : ℝ) (f g h : Variation) (v : ℝ) :
    (combination a b c f g h).D v = a * f.D v + b * g.D v + c * h.D v := by
  unfold D combination
  ring

theorem DD_combination (a b c : ℝ) (f g h : Variation) (v : ℝ) :
    (combination a b c f g h).DD v = a * f.DD v + b * g.DD v + c * h.DD v := by
  unfold DD combination
  ring

/-- Equal residues and cubic terms leave a quadratic polynomial.
The operator differences give its linear term. The values at the
two endpoints of distinct energy give the remaining two terms. -/
theorem eq_of_endpoint_data {f g : Variation} {p n : ℝ} (hp : 0 < p) (hn : 0 < n)
    (he : p ^ 2 - n ^ 2 = 1) (hr : f.res = g.res) (h₃ : f.a₃ = g.a₃)
    (hP : f.weighted p = g.weighted p) (hN : f.weighted (-n) = g.weighted (-n))
    (hD : f.D p - f.D (-n) = g.D p - g.D (-n)) : f = g := by
  unfold D at hD
  rw [hr, h₃] at hD
  have hlin : (f.a₁ - g.a₁) * (1 / p + 1 / n) = 0 := by linear_combination hD
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (by positivity))
  unfold weighted at hP hN
  rw [hr, h₃, h₁] at hP hN
  have hpl : f.a₀ + f.a₂ * p ^ 2 = g.a₀ + g.a₂ * p ^ 2 := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [hP]
  have hmi : f.a₀ + f.a₂ * n ^ 2 = g.a₀ + g.a₂ * n ^ 2 := by
    apply mul_left_cancel₀ hn.ne'
    linarith only [hN]
  have h₂ : f.a₂ = g.a₂ := by
    linear_combination hpl - hmi - (f.a₂ - g.a₂) * he
  rw [h₂] at hpl
  have h₀ : f.a₀ = g.a₀ := by linarith only [hpl]
  cases f; cases g
  cases hr; cases h₀; cases h₁; cases h₂; cases h₃
  rfl

end Variation

namespace Coordinates

variable {z : ℝ} (c : Coordinates z)

/-- Coefficients of the normalized section polynomial. -/
def coeff : Variation :=
  ⟨0, c.a₀, c.a₀ * c.d * (3 * z - c.b), c.a₀ * c.d ^ 2 * (3 * z ^ 2 - 2 * c.b * z + c.w.a - 1),
    c.a₀ * c.d ^ 3 * (z ^ 3 - c.b * z ^ 2 + (c.w.a - 1) * z + c.b * (1 + c.w.r))⟩

theorem coeff_value : c.coeff.value = c.f := by
  funext v
  unfold coeff Variation.value f
  ring

def E := c.a₀ * (c.w.a + c.b * c.w.r) / (1 - z) ^ 3
def M := c.a₀ * (c.w.a - c.b * c.w.r) / (1 + z) ^ 3

theorem end_values : c.f c.p = c.E ∧ c.f (-c.n) = c.M := by
  rw [← c.v_ends.1, ← c.v_ends.2, c.f_eval (by norm_num), c.f_eval (by norm_num)]
  unfold E M poly Weights.s Weights.δ Weights.h
  constructor <;> ring

def T := c.coeff.D c.p - c.coeff.D (-c.n)
def G := c.E * c.coeff.DD c.p - c.M * c.coeff.DD (-c.n) -
  (c.coeff.D c.p ^ 2 - c.coeff.D (-c.n) ^ 2) / 2
def S (g : Variation) := c.E * g.DD c.p - c.M * g.DD (-c.n) - c.T * g.D c.p

/-- Coefficient vectors for L²/v, vL and (v+1/e)L. -/
def square : Variation :=
  ⟨(c.p * c.n) ^ 2, -2 * c.p * c.n * (c.n - c.p), (c.n - c.p) ^ 2 - 2 * c.p * c.n,
    2 * (c.n - c.p), 1⟩
def kinetic : Variation := ⟨0, 0, -c.p * c.n, c.n - c.p, 1⟩
def mixed : Variation :=
  ⟨0, -c.p * c.n / (z * c.d), -c.p * c.n + (c.n - c.p) / (z * c.d),
    c.n - c.p + 1 / (z * c.d), 1⟩

theorem weighted_basis (v : ℝ) : c.square.weighted v = c.L v ^ 2 ∧
    c.kinetic.weighted v = v ^ 2 * c.L v ∧
    c.mixed.weighted v = v * (v + 1 / (z * c.d)) * c.L v := by
  unfold Variation.weighted square kinetic mixed L
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem D_basis : c.square.D c.p - c.square.D (-c.n) = 0 ∧
    c.kinetic.D c.p - c.kinetic.D (-c.n) = 2 * (c.p + c.n) ∧
    c.mixed.D c.p - c.mixed.D (-c.n) = 0 := by
  have hp := c.p_pos
  have hn := c.n_pos
  have hz := c.z_pos
  have hd := c.d_pos
  have ho := sub_pos.mpr c.z_lt_one
  unfold Variation.D square kinetic mixed
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · unfold p n
    field_simp
    ring

set_option maxHeartbeats 1500000 in
theorem S_basis :
    c.S c.square = 8 * c.p * c.n * (c.p + c.n) * c.a₀ * c.d ^ 4 * c.w.a ∧
    c.S c.kinetic = 2 * (c.p + c.n) * (2 * c.a₀ * c.d ^ 2 + c.coeff.D (-c.n)) ∧
    c.S c.mixed = -2 * (c.p + c.n) * c.a₀ * c.d ^ 2 * c.b * (2 + 3 * c.w.r) / z := by
  have hp := c.p_pos
  have hn := c.n_pos
  have hz := c.z_pos
  have hd := c.d_pos
  have ho := sub_pos.mpr c.z_lt_one
  unfold S T E M Variation.D Variation.DD coeff square kinetic mixed p n
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

def shape (A B C : ℝ) : Variation := Variation.combination A B C c.square c.kinetic c.mixed

theorem S_shape (A B C : ℝ) :
    c.S (c.shape A B C) = A * c.S c.square + B * c.S c.kinetic + C * c.S c.mixed := by
  simp only [S, shape, Variation.D_combination, Variation.DD_combination]
  ring

theorem D_shape (A B C : ℝ) :
    (c.shape A B C).D c.p - (c.shape A B C).D (-c.n) = B * (2 * (c.p + c.n)) := by
  simp only [shape, Variation.D_combination]
  obtain ⟨ha, hb, hc⟩ := c.D_basis
  linear_combination A * ha + B * hb + C * hc

theorem weighted_shape (A B C v : ℝ) :
    (c.shape A B C).weighted v = A * c.L v ^ 2 + B * (v ^ 2 * c.L v) +
      C * (v * (v + 1 / (z * c.d)) * c.L v) := by
  rw [shape, Variation.weighted_combination, (c.weighted_basis v).1,
    (c.weighted_basis v).2.1, (c.weighted_basis v).2.2]

/-- The three endpoint equations leave one coefficient free. -/
theorem endpoint_shape (g : Variation) (rate : ℝ) (hP : g.weighted c.p = 0)
    (hN : g.weighted (-c.n) = 0) (hD : g.D c.p - g.D (-c.n) = rate) :
    ∃ C, g = c.shape (g.res / (c.p * c.n) ^ 2) (rate / (2 * (c.p + c.n))) C := by
  have hp := c.p_pos
  have hn := c.n_pos
  let A := g.res / (c.p * c.n) ^ 2
  let B := rate / (2 * (c.p + c.n))
  refine ⟨g.a₃ - A - B, ?_⟩
  apply Variation.eq_of_endpoint_data hp hn c.normalized_energy.1
  · simp only [shape, Variation.combination, square, kinetic, mixed, mul_zero, add_zero]
    field_simp
  · simp only [shape, Variation.combination, square, kinetic, mixed, mul_one]
    unfold A B
    ring
  · rw [hP, c.weighted_shape]
    simp [L]
  · rw [hN, c.weighted_shape]
    simp [L]
  · rw [hD, c.D_shape]
    field_simp

def moment (g : Variation) := ∫ v in (-c.n)..c.p, g.weighted v / c.f v ^ 2

theorem moment_shape (hf : c.Positive) (A B C : ℝ) :
    c.moment (c.shape A B C) =
      A * (2 * (c.p * c.n) ^ 2 / (c.a₀ ^ 2 * c.d) * c.w.I₂) +
      B * (-2 * c.p * c.n / (c.a₀ ^ 2 * c.d ^ 3) * c.w.I₁) +
      C * (-2 * c.p * c.n / (c.a₀ ^ 2 * z * c.d ^ 3) * c.N) := by
  have hk (F : ℝ → ℝ) (hF : Continuous F) :
      IntervalIntegrable (fun u => F u / c.f u ^ 2) volume (-c.n) c.p :=
    (hF.continuousOn.div (c.continuous_f.continuousOn.pow 2)
      (fun u hu => pow_ne_zero 2 (hf u hu).ne')).intervalIntegrable_of_Icc
        (le_trans (neg_nonpos.mpr c.n_pos.le) c.p_pos.le)
  let F := fun u => c.L u ^ 2
  let G := fun u => u ^ 2 * c.L u
  let H := fun u => u * (u + 1 / (z * c.d)) * c.L u
  have hi := (hk F (c.continuous_L.pow 2)).const_mul A
  have hj := (hk G ((continuous_id.pow 2).mul c.continuous_L)).const_mul B
  have hl := (hk H ((continuous_id.mul (continuous_id.add continuous_const)).mul
    c.continuous_L)).const_mul C
  have he : c.moment (c.shape A B C) = ∫ v in (-c.n)..c.p,
      A * (F v / c.f v ^ 2) + B * (G v / c.f v ^ 2) + C * (H v / c.f v ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [F, G, H]
    rw [c.weighted_shape]
    ring
  rw [he, intervalIntegral.integral_add (hi.add hj) hl, intervalIntegral.integral_add hi hj]
  simp only [intervalIntegral.integral_const_mul, F, G, H, c.square_integral hf,
    c.kinetic_integral hf, c.mixed_eq hf, Weights.I₂, Weights.I₁]

/-- At fixed duration the two normalized endpoint values do not
vary. We record the linearized equations with arbitrary speed of
the normalized terminal energy and arbitrary first-response rate. -/
structure Linearized (g : Variation) (speed rate : ℝ) : Prop where
  residue : g.res = speed * c.coeff.a₁
  launch : g.weighted c.p = 0
  terminal : g.weighted (-c.n) = 0
  first : g.D c.p - g.D (-c.n) = rate
  closure : c.moment g = 0

theorem linearized_shape (hf : c.Positive) (hc : c.Closed) {g : Variation} {s t : ℝ}
    (hg : c.Linearized g s t) :
    g = c.shape (s * c.coeff.a₁ / (c.p * c.n) ^ 2) (t / (2 * (c.p + c.n)))
      (s * c.coeff.a₁ * z * c.d ^ 2 * c.w.I₂ / (c.p * c.n * c.N) -
        t * z * c.w.I₁ / (2 * (c.p + c.n) * c.N)) := by
  obtain ⟨C, he⟩ := c.endpoint_shape g t hg.launch hg.terminal hg.first
  rw [hg.residue] at he
  have hh := hg.closure
  rw [he, c.moment_shape hf] at hh
  have hp := c.p_pos
  have hn := c.n_pos
  have hz := c.z_pos
  have hd := c.d_pos
  have ha := c.a₀_pos
  have hN := c.N_ne hf hc
  rw [he]
  congr 1
  field_simp at hh ⊢
  linarith only [hh]

/-- Both identities (4.18) follow by choosing the two coordinate
directions. Here N and b need not be positive. -/
theorem linearized_response (hf : c.Positive) (hc : c.Closed) {g : Variation} {s t : ℝ}
    (hg : c.Linearized g s t) :
    c.S g - t * c.coeff.D (-c.n) =
      -s * (2 * (c.p + c.n) * c.a₀ * c.d ^ 4 * c.coeff.a₁ / (c.p * c.n)) * c.w.secondRatio +
        t * (c.a₀ * c.d ^ 2 * c.w.firstRatio) := by
  rw [c.linearized_shape hf hc hg, c.S_shape, c.S_basis.1, c.S_basis.2.1, c.S_basis.2.2]
  have hp := c.p_pos
  have hn := c.n_pos
  have hz := c.z_pos
  have hb := c.b_ne
  have hw := c.w.b_pos
  have hN := (c.w.integral_inequalities (c.admissible hf) ((c.closed_iff hf).mp hc)).1
  unfold N Weights.firstRatio Weights.secondRatio
  field_simp
  ring

theorem pole_identity (hb : c.b = 3 * z) :
    (4 * c.a₀ * c.d ^ 2 - 2 * c.G / c.T - z * c.E) / c.a₀ =
      z * (c.w.a * (z ^ 2 + 4 * z + 7) + 3 * c.w.r * z * (z ^ 2 + 4 * z - 1)) /
        ((1 - z) ^ 2 * (1 + z) ^ 3) := by
  have hz := c.z_pos
  have ho := sub_pos.mpr c.z_lt_one
  have hp := c.p_pos
  have hn := c.n_pos
  have hd := c.d_pos
  have ha := c.a₀_pos
  have hw := c.w.a_pos
  have hr := c.w.r_pos
  have h₁ : c.coeff.a₁ = 0 := by simp [coeff, hb]
  have h₃ : 0 < c.coeff.a₃ := by
    have hi : 0 < 1 - z ^ 2 := by nlinarith only [hz, ho]
    have he : c.coeff.a₃ = c.a₀ * c.d ^ 3 * z * (2 * (1 - z ^ 2) + c.w.a + 3 * c.w.r) := by
      simp only [coeff, hb]
      ring
    rw [he]
    positivity
  have hT : c.T = 3 * c.coeff.a₃ * (c.p + c.n) := by
    unfold T Variation.D
    rw [h₁, show c.coeff.res = 0 from rfl]
    ring
  have hG : 2 * c.G / c.T =
      2 * (c.E / c.p + c.M / c.n) / (c.p + c.n) - 4 * c.coeff.a₂ -
        3 * c.coeff.a₃ * (c.p - c.n) := by
    unfold G Variation.DD Variation.D
    rw [hT, h₁, show c.coeff.res = 0 from rfl]
    field_simp
    ring
  rw [hG]
  have hsum : c.p + c.n = 2 / (c.d * (1 - z) * (1 + z)) := by
    unfold p n
    field_simp
    ring
  rw [hsum]
  simp only [p, n, E, M, coeff, hb]
  have he : c.d ^ 2 = 4 * z / ((1 - z) ^ 2 * (1 + z) ^ 2) := by
    apply (eq_div_iff (by positivity)).mpr
    linarith only [c.normalized]
  field_simp
  rw [he]
  field_simp
  ring

end Coordinates
end FourCycles.Cubic.Closure
