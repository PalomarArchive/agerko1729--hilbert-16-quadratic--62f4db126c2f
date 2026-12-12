module

public import FourCycles.Distribution
public import FourCycles.PhysicalRetention
public import FourCycles.RegularNests

@[expose] public section

/-! # Proposition 11.14 for the physical quadratic ODE -/

namespace FourCycles

theorem OrderedMarks.excursions {p : Params} {a b : Plane}
    (h : OrderedMarks p a b) (hs : p.saddleRange) :
    Saddle.RegularNest p a ∧ Saddle.RegularNest p.flipped (p.flipPoint b) :=
  ⟨Saddle.regular_nest hs h.pos, Saddle.regular_nest (p.flipped_range hs)
    (div_pos (neg_pos.mpr h.neg) hs.1)⟩

theorem indefinite_excursions : IndefiniteExcursions :=
  fun p _ _ hi h => h.excursions (p.saddleRange_of_cases hi)

theorem positive_excursions : PositiveExcursions := by
  intro p a b hq hk hA _ h
  obtain ⟨up,down⟩ := h.excursions (p.saddleRange_of_positive hA hq hk)
  exact PositiveChart.of_regular hA up down

/-- If two nests are occupied, at least one consists of a single limit
cycle. If H is not positive definite, both are singletons. -/
theorem two_nest_distribution (F : Field) : Distribution F :=
  distribution_of_excursions indefinite_excursions positive_excursions
    Retention.pair Retention.persistence F

end FourCycles
