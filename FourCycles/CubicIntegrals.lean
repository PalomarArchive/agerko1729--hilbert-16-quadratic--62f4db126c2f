module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Positive closure integrals for the cubic comparison surface

This module proves (4.16). We use the reciprocal variable
`x = 1 / U`, so infinity becomes the ordinary endpoint zero.
The denominator `q` below is `x^6 K`. We write `f,n` for the
integrands of `F/b,N/b` and use the *positive* parameter b on either
surface, since reflection changes the signs of b and N together.
-/

noncomputable section

namespace FourCycles.Cubic.Closure

open Set Filter MeasureTheory
open scoped Topology

structure Weights where
  a : ℝ
  b : ℝ
  r : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  r_pos : 0 < r
  bound : b * r < a

namespace Weights
variable (p : Weights)

def h (x : ℝ) := 1 - x ^ 2
def s (x : ℝ) := h x + p.a * x ^ 2
def δ (x : ℝ) := h x - p.r * x ^ 2
def q (x : ℝ) := p.s x ^ 2 - p.b ^ 2 * x ^ 2 * p.δ x ^ 2
def u (x : ℝ) := p.s x ^ 2 + p.b ^ 2 * x ^ 2 * p.δ x ^ 2

def f (x : ℝ) := p.δ x * x ^ 2 / p.q x
def n (x : ℝ) := 2 * x ^ 2 * h x * p.s x * p.δ x / p.q x ^ 2
def i₁ (x : ℝ) := h x * x ^ 2 * p.u x / p.q x ^ 2
def i₂ (x : ℝ) := h x ^ 2 * p.u x / p.q x ^ 2

private def v₀ (x : ℝ) := 2 * x ^ 2 * p.δ x ^ 2 *
  (p.a * p.s x + p.r * p.b ^ 2 * x ^ 2 * p.δ x) / (p.q x ^ 2 * (p.a + p.r))
private def v₁ (x : ℝ) := 4 * h x * x ^ 4 *
  (p.a * p.s x * (p.r + 1) + p.b ^ 2 * p.r * p.δ x) / p.q x ^ 2
private def v₂ (x : ℝ) := 4 * h x * x ^ 2 *
  (p.a * p.s x * (3 * p.r * h x + (5 * p.r + 2) * x ^ 2) +
    p.b ^ 2 * p.r * p.δ x * (3 * p.r + 2) * x ^ 2) / p.q x ^ 2

/-- Positive reciprocal denominator on the tails, with q(0)=1. -/
def Admissible : Prop := ∀ x ∈ Icc 0 1, 0 < p.q x

/-- The closure condition (4.15) in reciprocal coordinates. -/
def Closed : Prop := (∫ x in (0 : ℝ)..1, p.f x) = 0

def I₁ : ℝ := ∫ x in (0 : ℝ)..1, p.i₁ x
def I₂ : ℝ := ∫ x in (0 : ℝ)..1, p.i₂ x
def N : ℝ := p.b * ∫ x in (0 : ℝ)..1, p.n x

private theorem regular (ha : p.Admissible) :
    ContinuousOn p.f (Icc 0 1) ∧ ContinuousOn p.n (Icc 0 1) ∧
    ContinuousOn p.i₁ (Icc 0 1) ∧ ContinuousOn p.i₂ (Icc 0 1) ∧
    ContinuousOn p.v₀ (Icc 0 1) ∧ ContinuousOn p.v₁ (Icc 0 1) ∧
    ContinuousOn p.v₂ (Icc 0 1) := by
  have hd : Continuous p.δ := by unfold δ h; fun_prop
  have hs : Continuous p.s := by unfold s h; fun_prop
  have hi : Continuous h := by unfold h; fun_prop
  have hu : Continuous p.u := by unfold u; fun_prop
  have hq : Continuous p.q := by unfold q; fun_prop
  have hne : ∀ x ∈ Icc 0 1, p.q x ≠ 0 := fun x hx => (ha x hx).ne'
  have hne2 : ∀ x ∈ Icc 0 1, p.q x ^ 2 ≠ 0 := fun x hx => pow_ne_zero _ (hne x hx)
  have hne3 : ∀ x ∈ Icc 0 1, p.q x ^ 2 * (p.a + p.r) ≠ 0 := fun x hx =>
    mul_ne_zero (hne2 x hx) (add_pos p.a_pos p.r_pos).ne'
  unfold f n i₁ i₂ v₀ v₁ v₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop (disch := assumption)

private theorem correction₀ {x : ℝ} (hq : p.q x ≠ 0) :
    p.n x - 2 * p.r / (p.a + p.r) * p.f x = p.v₀ x := by
  have hn := (add_pos p.a_pos p.r_pos).ne'
  unfold n f v₀
  field_simp
  unfold q δ s
  ring

private theorem q_deriv (x : ℝ) :
    HasDerivAt p.q (4 * x * (p.a - 1) * p.s x -
      2 * p.b ^ 2 * x * p.δ x ^ 2 + 4 * p.b ^ 2 * x ^ 3 * (1 + p.r) * p.δ x) x := by
  have hx := (hasDerivAt_id' x).pow 2
  have hh := hx.const_sub 1
  have hd := hh.sub (hx.const_mul p.r)
  have hs := hh.add (hx.const_mul p.a)
  apply ((hs.pow 2).sub ((hx.const_mul (p.b ^ 2)).mul (hd.pow 2))).congr_deriv
  unfold s δ h
  dsimp
  ring

private def φ₁ (x : ℝ) := x ^ 3 * h x / p.q x
private def φ₂ (x : ℝ) := x * h x ^ 2 / p.q x

private theorem correction₁ {x : ℝ} (hq : p.q x ≠ 0) :
    HasDerivAt (fun y => p.r * p.φ₁ y)
      ((2 + 3 * p.r) * p.i₁ x - 2 * p.n x + 2 * p.f x - p.v₁ x) x := by
  have hx := hasDerivAt_id' x
  have hd := (((hx.pow 3).mul ((hx.pow 2).const_sub 1)).div (p.q_deriv x) hq).const_mul p.r
  apply hd.congr_deriv
  dsimp
  unfold i₁ n f v₁
  field_simp
  unfold q u δ s h
  ring

private theorem correction₂ {x : ℝ} (hq : p.q x ≠ 0) :
    HasDerivAt (fun y => (2 + 3 * p.r) * p.φ₂ y)
      ((2 + 3 * p.r) * p.i₂ x - 4 * p.a * p.n x - p.v₂ x) x := by
  have hx := hasDerivAt_id' x
  have hd := ((hx.mul (((hx.pow 2).const_sub 1).pow 2)).div (p.q_deriv x) hq).const_mul
    (2 + 3 * p.r)
  apply hd.congr_deriv
  dsimp
  unfold i₂ n v₂
  field_simp
  unfold q u δ s h
  ring

private theorem lower_bounds {x : ℝ} (hx : x ∈ Ioc 0 1) :
    0 < p.a * p.s x + p.b ^ 2 * p.r * p.δ x ∧
    0 < p.a * p.s x + p.r * p.b ^ 2 * x ^ 2 * p.δ x := by
  have ha := p.a_pos
  have hb := p.b_pos
  have hr := p.r_pos
  have hx0 := hx.1
  have hh : 0 ≤ h x := by unfold h; nlinarith only [hx.1, hx.2]
  have hd : 0 < p.a ^ 2 - (p.b * p.r) ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ (mul_pos hb hr).le ha.le).mpr p.bound)
  constructor
  · unfold s δ
    linarith only [mul_pos hd (pow_pos hx0 2), mul_nonneg ha.le hh,
      mul_nonneg (show 0 ≤ p.b ^ 2 * p.r by positivity) hh]
  · have he : p.a * p.s x + p.r * p.b ^ 2 * x ^ 2 * p.δ x =
        p.a * h x + x ^ 2 * (p.a ^ 2 - (p.b * p.r) ^ 2) +
          x ^ 2 * h x * (p.b ^ 2 * p.r * (1 + p.r)) := by
      unfold s δ h
      ring
    rw [he]
    positivity

private theorem signs {x : ℝ} (hx : x ∈ Ioc 0 1) (hq : 0 < p.q x) :
    0 ≤ p.v₀ x ∧ (p.δ x ≠ 0 → 0 < p.v₀ x) ∧
    0 ≤ p.v₁ x ∧ 0 ≤ p.v₂ x ∧ (x < 1 → 0 < p.v₁ x ∧ 0 < p.v₂ x) := by
  have ha := p.a_pos
  have hr := p.r_pos
  have hx0 := hx.1
  have hh : 0 ≤ h x := by unfold h; nlinarith only [hx.1, hx.2]
  have hs : 0 < p.s x := by unfold s; positivity
  obtain ⟨h₁, h₀⟩ := p.lower_bounds hx
  have hu : 0 < p.a * p.s x * (p.r + 1) + p.b ^ 2 * p.r * p.δ x := by
    linarith only [h₁, mul_pos (mul_pos ha hs) hr]
  have hv : 0 < p.a * p.s x * (3 * p.r * h x + (5 * p.r + 2) * x ^ 2) +
      p.b ^ 2 * p.r * p.δ x * (3 * p.r + 2) * x ^ 2 := by
    have hz : 0 < (3 * p.r + 2) * x ^ 2 := by positivity
    have hz' : 0 < p.a * p.s x * (3 * p.r * h x + 2 * p.r * x ^ 2) := by positivity
    linarith only [mul_pos h₁ hz, hz']
  unfold v₀ v₁ v₂
  refine ⟨by positivity, fun hn => by positivity, by positivity, by positivity, ?_⟩
  intro hl
  have hh' : 0 < h x := by unfold h; nlinarith only [hx0, hl]
  exact ⟨by positivity, by positivity⟩

private theorem integrals_pos (ha : p.Admissible) :
    0 < (∫ x in (0 : ℝ)..1, p.v₀ x) ∧ 0 < (∫ x in (0 : ℝ)..1, p.v₁ x) ∧
      0 < (∫ x in (0 : ℝ)..1, p.v₂ x) := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂⟩ := p.regular ha
  have ht (x : ℝ) (hx : x ∈ Ioc 0 1) := p.signs hx (ha x ⟨hx.1.le, hx.2⟩)
  have hne : p.δ 1 ≠ 0 := by simp [δ, h, p.r_pos.ne']
  have hs := (ht (1 / 2) (by norm_num)).2.2.2.2 (by norm_num)
  exact ⟨intervalIntegral.integral_pos zero_lt_one h₀ (fun x hx => (ht x hx).1)
    ⟨1, by norm_num, (ht 1 (by norm_num)).2.1 hne⟩,
    intervalIntegral.integral_pos zero_lt_one h₁ (fun x hx => (ht x hx).2.2.1)
      ⟨1 / 2, by norm_num, hs.1⟩,
    intervalIntegral.integral_pos zero_lt_one h₂ (fun x hx => (ht x hx).2.2.2.1)
      ⟨1 / 2, by norm_num, hs.2⟩⟩

private theorem gain {g f₁ f₂ f₃ v : ℝ → ℝ} {a b c : ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 1)) (hf₂ : ContinuousOn f₂ (Icc 0 1))
    (hf₃ : ContinuousOn f₃ (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hpos : 0 < (∫ x in (0 : ℝ)..1, v x)) (hf : (∫ x in (0 : ℝ)..1, f₃ x) = 0)
    (he : g 1 = g 0)
    (hd : ∀ x ∈ Icc 0 1, HasDerivAt g (a * f₁ x - b * f₂ x + c * f₃ x - v x) x) :
    b * (∫ x in (0 : ℝ)..1, f₂ x) < a * (∫ x in (0 : ℝ)..1, f₁ x) := by
  have h₁ := (hf₁.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul a
  have h₂ := (hf₂.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul b
  have h₃ := (hf₃.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul c
  have h₄ := hv.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (by rwa [uIcc_of_le zero_le_one] at hx))
    (((h₁.sub h₂).add h₃).sub h₄)
  rw [intervalIntegral.integral_sub ((h₁.sub h₂).add h₃) h₄,
    intervalIntegral.integral_add (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hf, he] at hh
  linarith only [hh, hpos]

/-- Both inequalities (4.16), together with the positivity of N. -/
theorem integral_inequalities (ha : p.Admissible) (hc : p.Closed) :
    0 < p.N ∧ 4 * p.a * p.N < (2 + 3 * p.r) * p.b * p.I₂ ∧
      2 * p.N < (2 + 3 * p.r) * p.b * p.I₁ := by
  obtain ⟨hf, hn, hi₁, hi₂, hv₀, hv₁, hv₂⟩ := p.regular ha
  obtain ⟨hp₀, hp₁, hp₂⟩ := p.integrals_pos ha
  have h₀ := gain (g := fun _ => 0) (a := 1) (b := 0) (c := -(2 * p.r / (p.a + p.r)))
    hn hn hf hv₀ hp₀ hc rfl (by
      intro x hx
      apply (hasDerivAt_const x 0).congr_deriv
      have h := p.correction₀ (ha x hx).ne'
      linarith only [h])
  have h₁ := gain (g := fun y => p.r * p.φ₁ y) (a := 2 + 3 * p.r) (b := 2) (c := 2)
    hi₁ hn hf hv₁ hp₁ hc (by simp [φ₁, h]) (fun x hx => p.correction₁ (ha x hx).ne')
  have h₂ := gain (g := fun y => (2 + 3 * p.r) * p.φ₂ y) (a := 2 + 3 * p.r)
    (b := 4 * p.a) (c := 0) hi₂ hn hf hv₂ hp₂ hc (by simp [φ₂, h]) (by
      intro x hx
      simpa only [zero_mul, add_zero] using p.correction₂ (ha x hx).ne')
  unfold N I₁ I₂
  refine ⟨?_, ?_, ?_⟩
  · exact mul_pos p.b_pos (by simpa using h₀)
  · linarith only [mul_lt_mul_of_pos_left h₂ p.b_pos]
  · linarith only [mul_lt_mul_of_pos_left h₁ p.b_pos]

/-- The original reciprocal-tail denominator on U ≥ 1. -/
def tailK (U : ℝ) := U ^ 2 * (U ^ 2 - 1 + p.a) ^ 2 - p.b ^ 2 * (U ^ 2 - 1 - p.r) ^ 2

theorem tailK_eq {U : ℝ} (hU : U ≠ 0) : p.tailK U = U ^ 6 * p.q U⁻¹ := by
  unfold tailK q s δ h
  field_simp

theorem admissible_iff : p.Admissible ↔ ∀ U : ℝ, 1 ≤ U → 0 < p.tailK U := by
  constructor
  · intro ha U hU
    have hp : 0 < U := by linarith
    rw [tailK_eq p hp.ne']
    exact mul_pos (pow_pos hp _) (ha _ ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ hU⟩)
  · intro ha x hx
    rcases hx.1.eq_or_lt with rfl | hp
    · norm_num [q, s, δ, h]
    · have hi := ha x⁻¹ ((one_le_inv₀ hp).mpr hx.2)
      rw [tailK_eq p (inv_ne_zero hp.ne'), inv_inv] at hi
      exact (mul_pos_iff_of_pos_left (by positivity)).mp hi

/-- Conversion with the absolute Jacobian included. -/
theorem tail_integrands (ha : p.Admissible) {U : ℝ} (hU : 1 ≤ U) :
    let Y := U ^ 2 - 1
    let X := U ^ 2 * (Y + p.a) ^ 2
    let Z := p.b ^ 2 * (Y - p.r) ^ 2
    let K := p.tailK U
    p.f U⁻¹ / U ^ 2 = (Y - p.r) / K ∧
      p.n U⁻¹ / U ^ 2 = 2 * U ^ 2 * Y * (Y + p.a) * (Y - p.r) / K ^ 2 ∧
      p.i₁ U⁻¹ / U ^ 2 = Y * (X + Z) / K ^ 2 ∧
      p.i₂ U⁻¹ / U ^ 2 = Y ^ 2 * (X + Z) / K ^ 2 := by
  have hp : 0 < U := by linarith
  have hq := ha _ ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ hU⟩
  dsimp only
  rw [p.tailK_eq hp.ne']
  unfold f n i₁ i₂ u s δ h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The bracket in the expression for −Γ_s in (4.18). -/
def secondRatio : ℝ := p.b * (2 + 3 * p.r) * p.I₂ / p.N - 4 * p.a

/-- The bracket in the expression for Γ_T in (4.18). -/
def firstRatio : ℝ := 2 + p.b * (2 + 3 * p.r) * p.I₁ / p.N

theorem ratios (ha : p.Admissible) (hc : p.Closed) : 0 < p.secondRatio ∧ 4 < p.firstRatio := by
  obtain ⟨hn, h₂, h₁⟩ := p.integral_inequalities ha hc
  constructor
  · unfold secondRatio
    rw [sub_pos, lt_div_iff₀ hn]
    linarith only [h₂]
  · unfold firstRatio
    have h : 2 < p.b * (2 + 3 * p.r) * p.I₁ / p.N :=
      (lt_div_iff₀ hn).mpr (by linarith only [h₁])
    linarith only [h]

end Weights

/-- Data for the partial derivative with respect to z, from (4.18)
and the elementary derivative of the terminal kinetic energy. -/
structure Regular (z value : ℝ) where
  weights : Weights
  admissible : weights.Admissible
  closed : weights.Closed
  z_pos : 0 < z
  z_lt_one : z < 1
  a₀ : ℝ
  a₁ : ℝ
  d : ℝ
  p : ℝ
  n : ℝ
  a₀_pos : 0 < a₀
  a₁_pos : 0 < a₁
  d_pos : 0 < d
  p_pos : 0 < p
  n_pos : 0 < n
  derivative : value = (1 - z ^ 2) / (8 * z ^ 2) *
    (2 * (p + n) * a₀ * d ^ 4 * a₁ / (p * n)) * weights.secondRatio

theorem Regular.pos {z value : ℝ} (p : Regular z value) : 0 < value := by
  obtain ⟨w, hq, hc, hz, hz1, a₀, a₁, d, u, n, h₀, h₁, hd, hu, hn, he⟩ := p
  have hr := (w.ratios hq hc).1
  have hs : 0 < 1 - z ^ 2 := by nlinarith only [hz, hz1]
  rw [he]
  positivity

/-- Formula (4.18) for Γ_T and the pole identity immediately below it.
The coefficient b equals 3z here. -/
structure Pole (z G T E P : ℝ) where
  weights : Weights
  admissible : weights.Admissible
  closed : weights.Closed
  at_pole : weights.b = 3 * z
  z_pos : 0 < z
  z_lt_one : z < 1
  a₀ : ℝ
  d : ℝ
  a₀_pos : 0 < a₀
  d_pos : 0 < d
  derivative : P = a₀ * d ^ 2 * weights.firstRatio
  value : (4 * a₀ * d ^ 2 - 2 * G / T - z * E) / a₀ =
    z * (weights.a * (z ^ 2 + 4 * z + 7) + 3 * weights.r * z * (z ^ 2 + 4 * z - 1)) /
      ((1 - z) ^ 2 * (1 + z) ^ 3)

theorem Pole.lower {z G T E P : ℝ} (p : Pole z G T E P) :
    max 0 (2 * G / T + z * E) < P := by
  obtain ⟨w, hq, hc, hb, hz, hz1, a, d, ha, hd, he, hv⟩ := p
  have hh := (w.ratios hq hc).2
  have hw := w.a_pos
  have hr := w.r_pos
  have hs := sub_pos.mpr hz1
  have hbound := w.bound
  rw [hb] at hbound
  have hp : 0 < w.a * (z ^ 2 + 4 * z + 7) + 3 * w.r * z * (z ^ 2 + 4 * z - 1) := by
    have h₁ : 0 < w.a * (z ^ 2 + 4 * z + 6) := by positivity
    have h₂ : 0 < 3 * w.r * z * (z ^ 2 + 4 * z) := by positivity
    linarith only [h₁, h₂, hbound]
  have hv' : 0 < (4 * a * d ^ 2 - 2 * G / T - z * E) / a := by rw [hv]; positivity
  have hlt := (div_pos_iff_of_pos_right ha).mp hv'
  have he' : 4 * a * d ^ 2 < P := by
    rw [he]
    linarith only [mul_lt_mul_of_pos_left hh (mul_pos ha (pow_pos hd 2))]
  exact max_lt (lt_trans (by positivity) he') (lt_trans (by linarith only [hlt]) he')

/-- Substitution x = 1/U on finite truncations. -/
theorem reciprocal_substitution {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    {R : ℝ} (hR : 1 ≤ R) :
    (∫ U in (1 : ℝ)..R, F U⁻¹ / U ^ 2) = ∫ x in R⁻¹..1, F x := by
  let g := fun U : ℝ => U⁻¹
  let d := fun U : ℝ => -(U ^ 2)⁻¹
  have hz (U : ℝ) (hU : U ∈ uIcc 1 R) : 0 < U := by
    rw [uIcc_of_le hR] at hU
    exact zero_lt_one.trans_le hU.1
  have hd (U : ℝ) (hU : U ∈ uIcc 1 R) : HasDerivAt g (d U) U := by
    exact hasDerivAt_inv (hz U hU).ne'
  have hc : ContinuousOn d (uIcc 1 R) :=
    (((continuousOn_id.pow 2).inv₀ (fun U hU => pow_ne_zero 2 (hz U hU).ne'))).neg
  have hh := intervalIntegral.integral_comp_mul_deriv' hd hc
    (hF.mono (show g '' uIcc 1 R ⊆ Icc 0 1 by
      rintro _ ⟨x, hx, rfl⟩
      rw [uIcc_of_le hR] at hx
      exact ⟨(inv_pos.mpr (zero_lt_one.trans_le hx.1)).le, inv_le_one_of_one_le₀ hx.1⟩))
  simp only [g, d, inv_one, Function.comp_apply, mul_neg, ← div_eq_mul_inv,
    intervalIntegral.integral_neg] at hh
  rw [intervalIntegral.integral_symm R⁻¹ 1] at hh
  linarith only [hh]

/-- The compact integral equals the ordinary improper limit at infinity. -/
theorem reciprocal_limit {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) :
    Tendsto (fun R : ℝ => ∫ U in (1 : ℝ)..R, F U⁻¹ / U ^ 2) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, F x)) := by
  have hI : IntegrableOn F (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hF.integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval_left hI
  rw [uIcc_of_le zero_le_one] at hc
  have hi : Tendsto (fun U : ℝ => U⁻¹) atTop (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
    exact ⟨(inv_pos.mpr (zero_lt_one.trans_le hU)).le, inv_le_one_of_one_le₀ hU⟩
  apply ((hc 0 (by norm_num)).tendsto.comp hi).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact (reciprocal_substitution hF hR).symm

namespace Weights

private theorem convert_limit {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ U : ℝ, 1 ≤ U → f U⁻¹ / U ^ 2 = g U) :
    Tendsto (fun R => ∫ U in (1 : ℝ)..R, g U) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  apply (reciprocal_limit hf).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hR] at hx
  exact h x hx.1

/-- All four compact integrals agree with the original improper
limits. The closure integral is divided by b. -/
theorem tail_limits (p : Weights) (ha : p.Admissible) :
    let Y := fun U : ℝ => U ^ 2 - 1
    let X := fun U : ℝ => U ^ 2 * (Y U + p.a) ^ 2
    let Z := fun U : ℝ => p.b ^ 2 * (Y U - p.r) ^ 2
    let K := p.tailK
    Tendsto (fun R => ∫ U in (1 : ℝ)..R, (Y U - p.r) / K U) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, p.f x)) ∧
    Tendsto (fun R => ∫ U in (1 : ℝ)..R, 2 * U ^ 2 * Y U * (Y U + p.a) * (Y U - p.r) /
      K U ^ 2) atTop (𝓝 (p.N / p.b)) ∧
    Tendsto (fun R => ∫ U in (1 : ℝ)..R, Y U * (X U + Z U) / K U ^ 2) atTop (𝓝 p.I₁) ∧
    Tendsto (fun R => ∫ U in (1 : ℝ)..R, Y U ^ 2 * (X U + Z U) / K U ^ 2) atTop (𝓝 p.I₂) := by
  obtain ⟨hf, hn, hi₁, hi₂, _⟩ := p.regular ha
  dsimp only
  rw [N, mul_div_cancel_left₀ _ p.b_pos.ne']
  exact ⟨convert_limit hf (fun U hU => (p.tail_integrands ha hU).1),
    convert_limit hn (fun U hU => (p.tail_integrands ha hU).2.1),
    convert_limit hi₁ (fun U hU => (p.tail_integrands ha hU).2.2.1),
    convert_limit hi₂ (fun U hU => (p.tail_integrands ha hU).2.2.2)⟩

end Weights
end FourCycles.Cubic.Closure
