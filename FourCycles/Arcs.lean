module

public import FourCycles.Indefinite
public import FourCycles.Projection

@[expose] public section

/-!
# The two monotone arcs of a trajectory in a saddle chart

The parameters `a,b,c` are times in the original chart. The two
excursions in height begin on the intermediate section `y = A`.
-/

namespace FourCycles.Saddle

open Set

structure TwoArcs (p : Params) (L : Loop p.field) where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : a < b
  bc : b < c
  closed : L.z c = L.z a
  periodic : Function.Periodic L.z (c - a)
  rising : ∀ s ∈ Ioo a b, 0 < (p.field.eval (L.z s)).2
  falling : ∀ s ∈ Ioo b c, (p.field.eval (L.z s)).2 < 0
  turn_a : (p.field.eval (L.z a)).2 = 0
  turn_b : (p.field.eval (L.z b)).2 = 0
  straddle : (L.z a).2 < p.A ∧ p.A < (L.z b).2
  pos : ∀ t, 0 < (L.z t).2
  bottom : 0 < p.R (L.z a).2
  top : p.R (L.z b).2 < 0
  restoring : 0 < p.α → ∀ y ∈ Ioc p.A (L.z b).2, p.R y < 0
  restoring_left : p.α ≤ 0 → ∀ y ∈ Ico (L.z a).2 p.A, 0 < p.R y

end FourCycles.Saddle
