module

public import FourCycles.Trapping
public import Mathlib.Tactic.IntervalCases
public import FourCycles.BarrierStable
public import FourCycles.BarrierStrict
public import FourCycles.BarrierMiddle
public import FourCycles.BarrierLast

@[expose] public section

/-!
# Four auxiliary rational examples

This file records the alternating outward signs and the coefficient tests in
the original chart. The field and the radii are exact. The Lyapunov functions
use rational polynomial approximations with the residual
bounded rigorously in `Barriers`.
-/

namespace FourCycles.Barriers
noncomputable section

def Mark.geometry (M : Mark) : Prop :=
  0 < M.q ∧ M.q < 1 ∧ M.C < 0 ∧ 0 < 1 + 4*(1-M.q)*M.C ∧
    M.params.β = M.β ∧ M.params.θ = M.θ ∧
    0 < M.params.α * (M.A-M.m) ∧ M.ν * M.params.α < 0 ∧
    M.params.α < M.A*(M.β-M.θ) ∧
    (M.x,M.m) ∈ M.params.field.good

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem stable_geometry : Mark.stable.geometry ∧
    Mark.stable.θ < 0 ∧ 0 < Mark.stable.params.α := by
  norm_num [Mark.geometry, Field.good, Field.eval, Field.det, Field.trace, Poly.eval, Poly.dx,
    Poly.dy, Params.field, Params.α, Params.β, Params.θ, Params.R, Params.xNull, Params.k, Mark.params,
    Mark.x, Mark.ν, Mark.a, Mark.j, Mark.e, Mark.R₀, Mark.g, Mark.C, Mark.m, Mark.A,
    Mark.f, Mark.ε, Mark.stable, Prod.ext_iff]

theorem strict_geometry : Mark.strict.geometry ∧
    Mark.strict.θ < 0 ∧ Mark.strict.params.α < 0 ∧ Mark.strict.β = 0 ∧ Mark.strict.A = 1 := by
  norm_num [Mark.geometry, Field.good, Field.eval, Field.det, Field.trace, Poly.eval, Poly.dx,
    Poly.dy, Params.field, Params.α, Params.β, Params.θ, Params.R, Params.xNull, Params.k, Mark.params,
    Mark.x, Mark.ν, Mark.a, Mark.j, Mark.e, Mark.R₀, Mark.g, Mark.C, Mark.m, Mark.A,
    Mark.f, Mark.ε, Mark.strict, Prod.ext_iff]

theorem middle_geometry : Mark.middle.geometry ∧
    Mark.middle.θ < 0 ∧ Mark.middle.params.α < 0 ∧ 0 < Mark.middle.β + Mark.middle.params.α ∧
    Mark.middle.A < 1 := by
  norm_num [Mark.geometry, Field.good, Field.eval, Field.det, Field.trace, Poly.eval, Poly.dx,
    Poly.dy, Params.field, Params.α, Params.β, Params.θ, Params.R, Params.xNull, Params.k, Mark.params,
    Mark.x, Mark.ν, Mark.a, Mark.j, Mark.e, Mark.R₀, Mark.g, Mark.C, Mark.m, Mark.A,
    Mark.f, Mark.ε, Mark.middle, Prod.ext_iff]

theorem last_geometry : Mark.last.geometry ∧
    Mark.last.params.admissible ∧ Mark.last.params.k / Mark.last.q = 4 := by
  norm_num [Mark.geometry, Field.good, Field.eval, Field.det, Field.trace, Poly.eval, Poly.dx,
    Poly.dy, Params.field, Params.admissible, Params.angular, Params.strict, Params.f, Params.pStar,
    Params.p, Params.α, Params.β, Params.θ, Params.R, Params.xNull, Params.k, Mark.params,
    Mark.x, Mark.ν, Mark.a, Mark.j, Mark.e, Mark.R₀, Mark.g, Mark.C, Mark.m, Mark.A,
    Mark.f, Mark.ε, Mark.last, Prod.ext_iff]

/-- Zero-based level numbering. -/
def level (h i : ℕ) : ℝ := 1/10^(14*(2*h+1-2*i))

def Comparison (M : Mark) (A : Data) (h : ℕ) (s : ℝ) : Prop :=
  M.geometry ∧ M.Realizes A.toJet ∧ A.Good ∧
    ∀ i ≤ h, A.Outward (s*(-1)^i) (level h i)

/-- The four auxiliary rational examples. The integer is the number of annuli.
The last argument gives the sign on the innermost oval. -/
theorem starred :
    Comparison Mark.stable stable 2 (-1) ∧
    Comparison Mark.strict strict 1 1 ∧
    Comparison Mark.middle middle 3 1 ∧
    Comparison Mark.last last 3 (-1) := by
  refine ⟨⟨stable_geometry.1,stable_exact,stable_good,?_⟩,
    ⟨strict_geometry.1,strict_exact,strict_good,?_⟩,
    ⟨middle_geometry.1,middle_exact,middle_good,?_⟩,
    ⟨last_geometry.1,last_exact,last_good,?_⟩⟩
  · intro j hj
    interval_cases j
    · simpa [level] using stable_oval1
    · simpa [level] using stable_oval2
    · simpa [level] using stable_oval3
  · intro j hj
    interval_cases j
    · simpa [level] using strict_oval1
    · simpa [level] using strict_oval2
  · intro j hj
    interval_cases j
    · simpa [level] using middle_oval1
    · simpa [level] using middle_oval2
    · simpa [level] using middle_oval3
    · simpa [level, show (-1:ℝ)^3 = -1 by norm_num] using middle_oval4
  · intro j hj
    interval_cases j
    · simpa [level] using last_oval1
    · simpa [level] using last_oval2
    · simpa [level] using last_oval3
    · simpa [level, show (-1:ℝ)^3 = -1 by norm_num] using last_oval4

theorem level_pos (h i : ℕ) : 0 < level h i := by unfold level; positivity

theorem level_bound {h i : ℕ} (hi : i ≤ h) : level h i ≤ Data.R/2 := by
  have he : (10:ℝ)^14 ≤ 10^(14*(2*h+1-2*i)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show Data.R/2 = 1/10^14 by unfold Data.R; ring]
  exact one_div_le_one_div_of_le (by positivity) he

theorem level_order {h i : ℕ} (hi : i < h) : level h i < level h (i+1) := by
  unfold level
  apply one_div_lt_one_div_of_lt (by positivity)
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

open Set

/-- Every trajectory segment in the appropriate time orientation remains
strictly between the two levels after its initial time. -/
theorem Comparison.trapped {M : Mark} {A : Data} {h : ℕ} {s : ℝ}
    (H : Comparison M A h s) {i : ℕ} (hi : i < h)
    {a b : ℝ} {z : ℝ → Plane}
    (hz : ∀ t ∈ Icc a b, HasDerivAt z ((s*(-1)^i) • M.params.field.eval (z t)) t)
    (hr : A.radius (M.u (z a)) (M.w (z a)) < Data.R)
    (hp : A.P (M.u (z a)) (M.w (z a)) ∈ Icc ((level h i)^2) ((level h (i+1))^2)) :
    ∀ t ∈ Ioc a b, A.radius (M.u (z t)) (M.w (z t)) < Data.R ∧
      A.P (M.u (z t)) (M.w (z t)) ∈ Ioo ((level h i)^2) ((level h (i+1))^2) := by
  have ho := H.2.2.2 (i+1) hi
  rw [pow_succ, mul_neg_one, mul_neg] at ho
  exact M.trapped H.2.1 H.2.2.1 (level_pos h i) (level_order hi) (level_bound hi)
    (H.2.2.2 i hi.le) ho hz hr hp

end
end FourCycles.Barriers
