module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Mechanical excursion response data

The scalar quantities in Lemma 3.5 and §§4.1 and 13. The variable `t`
is the elapsed time from a given height to the turn and back. The two
energy derivatives `u, v` of this duration hold that height fixed.
-/

noncomputable section

namespace FourCycles.Response

/-- Speed asymmetry for positive speed magnitudes on the two legs. -/
def z (p n : ℝ) : ℝ := (p - n) / (p + n)

/-- Normalization for a launch-energy derivative. -/
def Q (t p n : ℝ) : ℝ := Real.exp (-t / 2) / (p ^ 2 - n ^ 2)

/-- Normalized first duration variation. -/
def T (Q u : ℝ) : ℝ := u / Q

/-- Normalized second duration variation. -/
def G (Q u v : ℝ) : ℝ := (v + u ^ 2 / 2) / Q ^ 2

/-- Inhomogeneous term in the first response equation, with a minus sign. -/
def B (t z : ℝ) : ℝ :=
  2 * z * (Real.exp (t / 2) * (1 - z) / (1 + z) ^ 2 +
    Real.exp (-t / 2) * (1 + z) / (1 - z) ^ 2)

/-- Inhomogeneous term in the second response equation. -/
def C (t z : ℝ) : ℝ :=
  24 * z ^ 2 * (Real.exp t * (1 - z) / (1 + z) ^ 4 +
    Real.exp (-t) * (1 + z) / (1 - z) ^ 4)

theorem Q_pos {t p n : ℝ} (hn : 0 < n) (hp : n < p) : 0 < Q t p n :=
  div_pos (Real.exp_pos _) (by nlinarith)

theorem z_bounds {p n : ℝ} (hn : 0 < n) (hp : n < p) : 0 < z p n ∧ z p n < 1 := by
  have h : 0 < p + n := by linarith
  exact ⟨div_pos (sub_pos.mpr hp) h, (div_lt_one h).mpr (by linarith)⟩

theorem G_sub {q u v w : ℝ} (hq : q ≠ 0) :
    q ^ 2 * (G q u v - G q u w) = v - w := by
  unfold G
  field_simp
  ring

end FourCycles.Response
