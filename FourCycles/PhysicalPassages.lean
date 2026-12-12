module

public import FourCycles.ChartEnergy
public import FourCycles.Sign

@[expose] public section

/-!
# Passage data of the single-orbit test

The section return in each comparison is the given first return,
including when its section differs from both energy sections.
-/

namespace FourCycles.Return

open Set

noncomputable section

variable {F : Field} {l : EnergyLine F} {P : ℝ → ℝ} {r E H B T : ℝ}

/-- Forget the trajectories but retain their coordinate and maps. -/
def EnergyPair.passages (s : EnergyPair l P r E H B T) : Passages P r where
  χ := s.χ
  MI := s.i.M
  MO := s.o.M
  smoothI := by rw [s.initial]; exact s.i.smooth_map.of_le le_top
  smoothO := by rw [s.initial]; exact s.o.smooth_map.of_le le_top
  coordinate := s.smooth
  regular := s.regular
  increasing := by rw [s.initial]; exact EnergyArc.increasing s.o s.start s.finish
  identity := s.identity

theorem EnergyPair.compared (s : EnergyPair l P r E H B T)
    (h : DirectComparison s.i.M s.o.M E) : DirectPair P r :=
  ⟨s.passages, by change DirectComparison s.i.M s.o.M (s.χ r); rwa [s.initial]⟩

theorem EnergyPair.direct (s : EnergyPair l P r E H B T)
    (h : ProfileComparison s.i.M s.o.M E) : DirectPair P r :=
  s.compared h.direct

/-- Only the force and comparison data still have to be supplied for
a residual test on physical flights. -/
def EnergyPair.residual (s : EnergyPair l P r E H B T) (W : ℝ → ℝ) (h : ℝ)
    (hd : DifferentiableAt ℝ W h)
    (hf : deriv W h ≤ 1/4 → Nonempty (QuarterFit (EnergyArc.loss s.i) (EnergyArc.loss s.o) E))
    (hj : 1/4 < deriv W h → Nonempty (Jacobi.FlightComparison (iteratedDeriv 3 (s.o.M - s.i.M) E))) :
    ResidualPair P r where
  toPassages := s.passages
  Wi := W
  hi := h
  force := hd
  ti := EnergyArc.loss s.i
  te := EnergyArc.loss s.o
  smoothTi := by
    simp only [EnergyPair.passages, s.initial]
    exact (EnergyArc.smooth_loss s.i s.start s.finish).of_le le_top
  smoothTe := by
    simp only [EnergyPair.passages, s.initial]
    exact (EnergyArc.smooth_loss s.o s.start s.finish).of_le le_top
  durationI := by
    simp only [EnergyPair.passages, s.initial]
    exact EnergyArc.multiplier s.i s.start s.finish
  durationE := by
    simp only [EnergyPair.passages, s.initial]
    exact EnergyArc.multiplier s.o s.start s.finish
  fit := by simpa only [EnergyPair.passages, s.initial] using hf
  jacobi := by simpa only [EnergyPair.passages, s.initial] using hj

end
end FourCycles.Return
