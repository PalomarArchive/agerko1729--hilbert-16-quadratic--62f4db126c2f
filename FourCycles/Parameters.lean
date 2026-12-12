module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Section 5. Parameters of the reduced quadratic field

The five coefficients are those in (16.3) and (5.1). The nullcline formulas
use real division. Their geometric interpretation requires `y ≠ 0` and
`1 + 2q ≠ 0`. All bounds below are uniform in `A,e,j` at fixed `q,C`.
-/

namespace FourCycles

/-- Coefficients after the reduction (16.3). -/
structure Params where
  q : ℝ
  C : ℝ
  A : ℝ
  e : ℝ
  j : ℝ

namespace Params
noncomputable section

variable (P : Params)

/-- The x-coordinate at a horizontal tangency. -/
def xNull (y : ℝ) : ℝ := -P.A / ((1 + 2 * P.q) * y)

/-- Horizontal speed along the y-nullcline. -/
def R (y : ℝ) : ℝ :=
  P.q * P.xNull y ^ 2 + (1 - P.A + y) * P.xNull y + P.C * y ^ 2 + P.e * y + P.j

def k : ℝ := 1 - P.q
def p : ℝ := P.A / (1 + P.A)
def θ : ℝ := P.C + P.q * (1 + P.q) / (P.k * (1 + 2 * P.q) ^ 2)
def α : ℝ := -P.R P.A / (1 + P.A)
def β : ℝ := P.R (-1) / (1 + P.A)
def ξ : ℝ := (1 - 2 * P.q) * (1 + P.q) / (P.k * (1 + 2 * P.q) ^ 2)

def pStar : ℝ := 2 * (1 + P.k) / 5
def f (z : ℝ) : ℝ := (1 - z) * (P.k - z) / P.k

/-- Angular conditions (5.2). -/
def angular : Prop := 0 < P.q ∧ P.q < 1 / 3 ∧ P.C ≠ 0 ∧ 0 < P.θ

/-- Coefficient inequalities (5.3). -/
def strict : Prop :=
  0 < P.α ∧ P.θ < P.β ∧ P.pStar < P.p ∧ P.f P.p < P.θ / P.β

/-- Hypotheses on the five coefficients for Theorem 5.16. -/
def admissible : Prop := 0 < P.A ∧ P.angular ∧ P.strict

/-- Additional exclusion in Theorem 16.1. -/
def nonexceptional : Prop := P.C ≠ P.q / (1 - 2 * P.q) ^ 2

def t : ℝ := (1 + 2 * P.q)⁻¹
def γ : ℝ := P.q * (1 + P.q) * P.t ^ 2
def h (y : ℝ) : ℝ := (y - P.A) * (1 + y) / y

theorem t_mul (hq : 1 + 2 * P.q ≠ 0) : P.t * (1 + 2 * P.q) = 1 :=
  inv_mul_cancel₀ hq

theorem xNull_eq (y : ℝ) : P.xNull y = -P.A * P.t / y := by
  simp only [xNull, div_eq_mul_inv, mul_inv_rev, t]
  ring

/-- The rational identities of Lemma 5.4 need only the indicated
nonvanishing conditions. -/
theorem R_expand {y : ℝ} (hy : y ≠ 0) :
    P.R y = P.C * y ^ 2 + P.e * y + P.j - P.A * P.t +
      (P.A - 1) * P.A * P.t / y + P.q * P.A ^ 2 * P.t ^ 2 / y ^ 2 := by
  rw [R, P.xNull_eq]
  field_simp
  ring

theorem divergence (x : ℝ) {y : ℝ} (hy : y ≠ 0) (hq : 1 + 2 * P.q ≠ 0) :
    (2 * P.q * x + (1 - P.A + y)) + x =
      (1 + 2 * P.q) * (x * y + P.A * P.t) / y + P.h y := by
  unfold h t
  field_simp
  ring

theorem R_at_A (hA : P.A ≠ 0) (hq : 1 + 2 * P.q ≠ 0) :
    P.R P.A = P.C * P.A ^ 2 + P.e * P.A + P.j - (1 + P.q) * P.t ^ 2 := by
  unfold R xNull t
  field_simp [hq, mul_comm P.q 2]
  ring

theorem R_at_neg_one (hq : 1 + 2 * P.q ≠ 0) :
    P.R (-1) = P.C - P.e + P.j - P.A ^ 2 * (1 + P.q) * P.t ^ 2 := by
  unfold R xNull t
  field_simp [hq, mul_comm P.q 2]
  ring

/-- Interpolation at the two damping zeros. -/
theorem interpolate_e (hA : 0 < P.A) (hq : 1 + 2 * P.q ≠ 0) :
    P.e = (P.C + (1 + P.q) * P.t ^ 2) * (1 - P.A) - P.β - P.α := by
  rw [α, β, P.R_at_A hA.ne' hq, P.R_at_neg_one hq]
  field_simp
  ring

theorem interpolate_j (hA : 0 < P.A) (hq : 1 + 2 * P.q ≠ 0) :
    P.j = (1 + P.A) * P.β - P.q * (P.A * P.t) ^ 2 +
      P.A ^ 2 * P.t - P.C + P.e := by
  rw [β, P.R_at_neg_one hq]
  field_simp
  linear_combination P.A ^ 2 * P.t * P.t_mul hq

theorem theta_add_xi (hk : P.k ≠ 0) :
    P.θ + P.ξ = P.C + (1 + P.q) * P.t ^ 2 := by
  simp only [θ, ξ, div_eq_mul_inv, mul_inv_rev, t, inv_pow]
  field_simp
  unfold k
  ring

theorem k_gt (hq : P.q < 1 / 3) : 2 / 3 < P.k := by
  unfold k
  linarith

theorem xi_pos (ha : P.angular) : 0 < P.ξ := by
  rcases ha with ⟨hq, hq', _, _⟩
  have hk : 0 < P.k := by linarith [P.k_gt hq']
  have hq'' : 0 < 1 - 2 * P.q := by linarith
  unfold ξ
  positivity

theorem gamma_lt_quarter (hq : 1 + 2 * P.q ≠ 0) : P.γ < 1 / 4 := by
  have hid : P.γ = (1 - P.t ^ 2) / 4 := by
    unfold γ
    linear_combination ((P.t * (1 + 2 * P.q) + 1) / 4) * P.t_mul hq
  have ht : P.t ≠ 0 := inv_ne_zero hq
  rw [hid]
  linarith [sq_pos_of_ne_zero ht]

theorem p_gt (ha : P.admissible) : 2 / 3 < P.p := by
  have hp := ha.2.2.2.2.1
  unfold pStar at hp
  linarith [P.k_gt ha.2.1.2.1]

theorem A_gt (ha : P.admissible) : 2 < P.A := by
  have hA : 0 < 1 + P.A := by linarith [ha.1]
  have hp := (lt_div_iff₀ hA).mp (P.p_gt ha)
  linarith

/-- Equation (5.24). Positivity of its terms bounds the coefficients
from a lower bound on e. -/
theorem neg_e (ha : P.admissible) :
    -P.e = (P.θ + P.ξ) * (P.A - 1) + P.β + P.α := by
  have hk : 0 < P.k := by linarith [P.k_gt ha.2.1.2.1]
  have hq : 0 < 1 + 2 * P.q := by linarith [ha.2.1.1]
  rw [P.theta_add_xi hk.ne', P.interpolate_e ha.1 hq.ne']
  ring

theorem e_neg (ha : P.admissible) : P.e < 0 := by
  have hx := P.xi_pos ha.2.1
  have ht := ha.2.1.2.2.2
  have hb := ht.trans ha.2.2.2.1
  have hA : 0 < P.A - 1 := by linarith [P.A_gt ha]
  have hα := ha.2.2.1
  apply neg_pos.mp
  rw [P.neg_e ha]
  positivity

/-- An explicit upper bound on A from a lower bound on e. -/
def boundA (e₀ : ℝ) : ℝ := 1 + (-e₀) / (P.θ + P.ξ)

/-- An explicit upper bound on |j|. -/
def boundJ (e₀ : ℝ) : ℝ :=
  (1 + P.boundA e₀) * (-e₀) + (P.boundA e₀) ^ 2 * ((1 + P.q) * P.t ^ 2) - e₀ + |P.C|

theorem bounds (ha : P.admissible) {e₀ : ℝ} (he : e₀ ≤ P.e) :
    P.A ≤ P.boundA e₀ ∧ |P.e| ≤ -e₀ ∧ |P.j| ≤ P.boundJ e₀ ∧
      P.α ≤ -e₀ ∧ P.β ≤ -e₀ := by
  have hq := ha.2.1.1
  have hA := ha.1
  have hα := ha.2.2.1
  have hβ := ha.2.1.2.2.2.trans ha.2.2.2.1
  have ht := add_pos ha.2.1.2.2.2 (P.xi_pos ha.2.1)
  have hm : 0 < (P.θ + P.ξ) * (P.A - 1) :=
    mul_pos ht (by linarith [P.A_gt ha])
  have hne := P.neg_e ha
  have hα' : P.α ≤ -e₀ := by linarith
  have hβ' : P.β ≤ -e₀ := by linarith
  have hA' : P.A ≤ P.boundA e₀ := by
    have h1 : P.A - 1 ≤ (-e₀) / (P.θ + P.ξ) := by
      apply (le_div_iff₀ ht).mpr
      rw [mul_comm]
      linarith
    unfold boundA
    linarith
  have hU := hA.trans_le hA'
  have hE := P.e_neg ha
  have he' : |P.e| ≤ -e₀ := by rw [abs_of_neg hE]; linarith
  refine ⟨hA', he', ?_, hα', hβ'⟩
  have hj : P.j = (1 + P.A) * P.β + P.A ^ 2 * ((1 + P.q) * P.t ^ 2) + P.e - P.C := by
    rw [β, P.R_at_neg_one (by linarith)]
    field_simp
    ring
  have hb₁ : (1 + P.A) * P.β ≤ (1 + P.boundA e₀) * (-e₀) :=
    mul_le_mul (by linarith) hβ' hβ.le (by linarith)
  have hb₂ : P.A ^ 2 * ((1 + P.q) * P.t ^ 2) ≤
      P.boundA e₀ ^ 2 * ((1 + P.q) * P.t ^ 2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hA' 2) (by positivity)
  have h1 : 0 ≤ (1 + P.A) * P.β := by positivity
  have h2 : 0 ≤ P.A ^ 2 * ((1 + P.q) * P.t ^ 2) := by positivity
  unfold boundJ
  rw [abs_le]
  constructor <;> linarith [le_abs_self P.C, neg_le_abs P.C]

/-- At fixed quadratic coefficients, every nonempty superlevel set of e in
the strict coefficient domain is bounded. No orbit compactness is assumed. -/
theorem coefficient_bound (q C e₀ : ℝ) :
    ∃ B : ℝ, ∀ p : Params, p.admissible → p.q = q → p.C = C → e₀ ≤ p.e →
      |p.A| ≤ B ∧ |p.e| ≤ B ∧ |p.j| ≤ B := by
  let u : Params := ⟨q, C, 0, 0, 0⟩
  refine ⟨max (u.boundA e₀) (max (-e₀) (u.boundJ e₀)), ?_⟩
  intro p hp hq hC he
  subst q
  subst C
  obtain ⟨hA, he', hj, _⟩ := p.bounds hp he
  rw [abs_of_pos hp.1]
  exact ⟨hA.trans (le_max_left _ _), he'.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hj.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Restored coefficient direction of Lemma 5.13. The q and C
components vanish. -/
def direction : Params :=
  ⟨0, 0, -(P.k * P.A - 1 - P.q) / (1 + P.A),
    (1 - 2 * P.q) * P.C - P.e / (1 + P.A), -2 * P.j / (1 + P.A)⟩

theorem direction_e (ha : P.admissible) :
    P.direction.e = 2 * (P.p - P.q) * P.θ + (2 * P.p - 1 - P.q) * P.ξ +
      (P.β + P.α) / (1 + P.A) := by
  have hA := ha.1
  have hi : (1 - 2 * P.q) * (P.θ - P.C) = P.q * P.ξ := by
    simp only [θ, ξ, div_eq_mul_inv]
    ring
  simp only [direction, p]
  field_simp
  linear_combination P.neg_e ha - (1 + P.A) * hi

/-- The direction used to unfold the limiting return strictly increases e. -/
theorem direction_e_pos (ha : P.admissible) : 0 < P.direction.e := by
  have hp := P.p_gt ha
  have hq := ha.2.1.2.1
  have hA := ha.1
  have hξ := P.xi_pos ha.2.1
  have hθ := ha.2.1.2.2.2
  have hα := ha.2.2.1
  have hβ := hθ.trans ha.2.2.2.1
  have h1 : 0 < P.p - P.q := by linarith
  have h2 : 0 < 2 * P.p - 1 - P.q := by linarith
  rw [P.direction_e ha]
  positivity

end
end Params
end FourCycles
