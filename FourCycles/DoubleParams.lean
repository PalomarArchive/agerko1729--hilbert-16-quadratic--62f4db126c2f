module

public import FourCycles.Mechanical
public import FourCycles.Normal

@[expose] public section

/-! # Normalization with two positive damping roots (§6) -/

namespace FourCycles

/-- After rescaling the lower root to 1, the upper one is K. -/
structure DoubleParams where
  q : ℝ
  C : ℝ
  K : ℝ
  e : ℝ
  j : ℝ

namespace DoubleParams
noncomputable section

def chart (p : DoubleParams) : Perko.Chart :=
  ⟨p.q, -1, p.C, 1+p.K, p.e, p.j, p.K/(1+2*p.q)⟩

def field (p : DoubleParams) : Field := p.chart.field

def L (p : DoubleParams) : ℝ :=
  (1-p.q)*p.C + p.q*(1+p.q)/(1+2*p.q)^2

end
end DoubleParams
end FourCycles
