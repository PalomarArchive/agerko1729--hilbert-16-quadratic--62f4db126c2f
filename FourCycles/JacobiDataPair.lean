module

public import FourCycles.JacobiStage

@[expose] public section

/-!
# The two projected stages at one energy

The exterior traversal sets the common duration and its
first derivative. The upper bound is required only on
the upper oblique chart.
-/

namespace FourCycles.Jacobi

noncomputable section

structure DataPair (Mi Me ti te : ℝ → ℝ) (E : ℝ) where
  p : DoubleParams
  a : Angular
  B : ℝ
  regular : a.Regular
  i : Stage p a (-1) B Mi ti E (te E) (deriv te E)
  e : Stage p a 1 a.cap Me te E (te E) (deriv te E)
  restoring : e.Restoring
  upper : a.σ = -1 → 3*a.P/22 < a.m ∧ a.v < (a.H-1)/(2*a.H)

end
end FourCycles.Jacobi
