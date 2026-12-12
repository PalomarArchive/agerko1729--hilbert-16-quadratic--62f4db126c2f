module

public import FourCycles.CubicGraph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-!
# Trigonometric representation at the affine edge

This proof uses the quadratic velocity polynomial itself. The
polarization at the two endpoints gives the cosine. Integrating
the logarithmic derivative against the closure condition gives the
angular interval when the discriminant is negative.
-/

noncomputable section

namespace FourCycles.Cubic.Closure

open Set MeasureTheory

structure Quadratic where
  A : ℝ
  B : ℝ
  C : ℝ
  p : ℝ
  n : ℝ
  hp : 0 < p
  hn : 0 < n
  positive : ∀ v ∈ Icc (-n) p, 0 < A + B * v + C * v ^ 2
  closed : (∫ v in (-n)..p, v / (A + B * v + C * v ^ 2)) = 0
  prod : (A + B * p + C * p ^ 2) * (A + B * (-n) + C * (-n) ^ 2) = 1

namespace Quadratic

variable (q : Quadratic)

def f (v : ℝ) := q.A + q.B * v + q.C * v ^ 2
def E := q.f q.p
def M := q.f (-q.n)
def polar := q.A + q.B * (q.p - q.n) / 2 - q.C * q.p * q.n
def Δ := q.A * q.C - q.B ^ 2 / 4
def x (v : ℝ) := (q.C * v + q.B / 2) / Real.sqrt q.Δ
def angle := Real.arctan (q.x q.p) - Real.arctan (q.x (-q.n))

theorem ord : -q.n < q.p := (neg_neg_of_pos q.hn).trans q.hp
theorem E_pos : 0 < q.E := q.positive _ ⟨q.ord.le, le_rfl⟩
theorem A_pos : 0 < q.A := by simpa using q.positive 0 ⟨(neg_neg_of_pos q.hn).le, q.hp.le⟩
theorem C_pos (h : 0 < q.Δ) : 0 < q.C := by
  apply pos_of_mul_pos_right _ q.A_pos.le
  unfold Δ at h
  linarith only [h, sq_nonneg q.B]

theorem det : 1 - q.polar ^ 2 = (q.p + q.n) ^ 2 * q.Δ := by
  unfold polar Δ
  linear_combination -q.prod

/-- Test positivity at the weighted midpoint of the two velocities. -/
theorem polar_lower : -1 < q.polar := by
  have hE := q.E_pos
  let v := (q.p - q.E * q.n) / (1 + q.E)
  have hv : v ∈ Icc (-q.n) q.p := by
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      linarith only [q.ord]
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith only [mul_lt_mul_of_pos_left q.ord hE]
  have he : (1 + q.E) ^ 2 * q.f v = q.E + 2 * q.E * q.polar + q.E ^ 2 * q.M := by
    unfold v polar f
    field_simp
    unfold E M f
    ring
  have h := mul_pos (pow_pos (add_pos zero_lt_one hE) 2) (show 0 < q.f v from q.positive v hv)
  rw [he, show q.E ^ 2 * q.M = q.E * (q.E * q.M) by ring, show q.E * q.M = 1 from q.prod] at h
  by_contra! hn
  linarith only [h, mul_le_mul_of_nonneg_left hn hE.le]

theorem delta_pos (h : q.polar < 1) : 0 < q.Δ := by
  apply pos_of_mul_pos_right _ (sq_nonneg (q.p + q.n))
  rw [← q.det]
  nlinarith only [h, q.polar_lower]

theorem angle_bounds (hd : 0 < q.Δ) : 0 < q.angle ∧ q.angle < Real.pi := by
  unfold angle
  constructor
  · apply sub_pos.mpr
    apply Real.arctan_strictMono
    exact div_lt_div_of_pos_right (add_lt_add_left (mul_lt_mul_of_pos_left q.ord (q.C_pos hd)) _)
      (Real.sqrt_pos.mpr hd)
  · linarith only [Real.arctan_lt_pi_div_two (q.x q.p), Real.neg_pi_div_two_lt_arctan (q.x (-q.n))]

theorem x_sq (hd : 0 < q.Δ) (v : ℝ) : 1 + q.x v ^ 2 = q.C * q.f v / q.Δ := by
  unfold x
  rw [div_pow, Real.sq_sqrt hd.le]
  field_simp
  unfold Δ f
  ring

theorem trig (hd : 0 < q.Δ) :
    Real.cos q.angle = q.polar ∧ Real.sin q.angle = Real.sqrt q.Δ * (q.p + q.n) := by
  let X := q.x q.p
  let Y := q.x (-q.n)
  let A := Real.sqrt (1 + X ^ 2)
  let B := Real.sqrt (1 + Y ^ 2)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hC := q.C_pos hd
  have hr := Real.sqrt_pos.mpr hd
  have hs : A * B = q.C / q.Δ := by
    have he : (A * B) ^ 2 = (q.C / q.Δ) ^ 2 := by
      unfold A B X Y
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), q.x_sq hd, q.x_sq hd]
      field_simp
      exact q.prod
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp he
  have h₁ : 1 + X * Y = q.C / q.Δ * q.polar := by
    unfold X Y x
    rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hd.le]
    field_simp
    unfold Δ polar
    ring
  have h₂ : X - Y = q.C / q.Δ * (Real.sqrt q.Δ * (q.p + q.n)) := by
    unfold X Y x
    field_simp
    rw [Real.sq_sqrt hd.le]
    ring
  rw [← hs] at h₁ h₂
  constructor
  · rw [angle, Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan]
    change 1 / A * (1 / B) + X / A * (Y / B) = q.polar
    field_simp
    linarith only [h₁]
  · rw [angle, Real.sin_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan]
    change X / A * (1 / B) - 1 / A * (Y / B) = _
    field_simp
    linarith only [h₂]

theorem x_deriv (v : ℝ) : HasDerivAt q.x (q.C / Real.sqrt q.Δ) v := by
  simpa only [mul_one] using! ((((hasDerivAt_id' v).const_mul q.C).add_const (q.B / 2)).div_const
    (Real.sqrt q.Δ))

theorem f_deriv (v : ℝ) : HasDerivAt q.f (q.B + 2 * q.C * v) v := by
  have h := hasDerivAt_id' v
  apply (((h.const_mul q.B).const_add q.A).add ((h.pow 2).const_mul q.C)).congr_deriv
  dsimp
  ring

/-- Integration of the logarithmic derivative. The term involving
the first moment vanishes by the return closure equation. -/
theorem phase (hd : 0 < q.Δ) :
    (Real.log q.E - Real.log q.M) * Real.sqrt q.Δ = q.B * q.angle := by
  let p := fun v => Real.sqrt q.Δ * Real.log (q.f v) - q.B * Real.arctan (q.x v)
  have hC := q.C_pos hd
  have hr := Real.sqrt_pos.mpr hd
  have h (v : ℝ) (hv : v ∈ uIcc (-q.n) q.p) :
      HasDerivAt p ((2 * q.C * Real.sqrt q.Δ) * (v / q.f v)) v := by
    rw [uIcc_of_le q.ord.le] at hv
    have hf : 0 < q.f v := q.positive v hv
    apply ((((q.f_deriv v).log hf.ne').const_mul (Real.sqrt q.Δ)).sub
      ((q.x_deriv v).arctan.const_mul q.B)).congr_deriv
    rw [q.x_sq hd]
    field_simp
    rw [Real.sq_sqrt hd.le]
    ring
  have hi : IntervalIntegrable (fun v => v / q.f v) volume (-q.n) q.p :=
    (continuousOn_id.div (show ContinuousOn q.f (Icc (-q.n) q.p) from
      fun v _ => (q.f_deriv v).continuousAt.continuousWithinAt)
      (fun v hv => (q.positive v hv).ne')).intervalIntegrable_of_Icc q.ord.le
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt h (hi.const_mul (2 * q.C * Real.sqrt q.Δ))
  rw [intervalIntegral.integral_const_mul, show (∫ v in (-q.n)..q.p, v / q.f v) = 0 from q.closed,
    mul_zero] at he
  unfold p at he
  unfold E M angle
  linarith only [he]

end Quadratic
end FourCycles.Cubic.Closure
