module

public import FourCycles.ParabolicImpulse
public import FourCycles.QuarterFlight

@[expose] public section

/-!
# The small-slope contact sign

The model comparison here includes existence of the
common fit and the Green estimate on the full positive
duration range.
-/

namespace FourCycles.Quarter

noncomputable section

/-- The regular convex quadratic family satisfies the
required comparison inequalities. -/
theorem models_comparison : Models.Comparison := Parabolic.Dirichlet.comparison

variable {Mi Me ti te : ℝ → ℝ} {E a b : ℝ}
  {c : Perko.Chart} {s₁ s₂ : Response.Side c}
  (d : s₁.Data Mi ti E a) (w : s₂.Data Me te E b)
  {I : d.v.Folding} {O : w.v.Folding}

/-- A common quadratic fit and the third-order sign under
the small turn-slope and folded force hypotheses. -/
theorem comparison (f : Forces I O)
    (hl : deriv I.W (I.H d.v.h) ≤ 1/4) (h₀ : Mi E = Me E)
    (h₁ : deriv (Mi-Me) E = 0) (h₂ : iteratedDeriv 2 (Mi-Me) E = 0) :
    Nonempty (QuarterFit ti te E) ∧ 0 < iteratedDeriv 3 (Mi-Me) E :=
  at_contact d w models_comparison f hl h₀ h₁ h₂

end
end FourCycles.Quarter
