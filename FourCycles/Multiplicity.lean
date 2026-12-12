module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-!
# One-sided splitting of return-map zeros

Lemma 5.14. A contact is counted by the number of consecutive
vanishing derivatives, including the function value. Four such zeros
can be selected in five ways, corresponding to the partitions of four.
-/

open Filter Set
open scoped Topology

namespace FourCycles.Restoration

noncomputable section

/-- Variables are section coordinate, first parameter and second parameter. -/
abbrev Family := ℝ × (ℝ × ℝ) → ℝ

/-- Section displacement at fixed parameters. -/
abbrev slice (D : Family) (p : ℝ × ℝ) (r : ℝ) := D (r, p)

def ZeroAt (f : ℝ → ℝ) (L R x : ℝ) : Prop :=
  x ∈ Ioo L R ∧ f x = 0

def Neutral (f : ℝ → ℝ) (L R x : ℝ) : Prop :=
  ZeroAt f L R x ∧ deriv f x = 0

def Triple (f : ℝ → ℝ) (L R x : ℝ) : Prop :=
  Neutral f L R x ∧ iteratedDeriv 2 f x = 0

/-- Total multiplicity at least four in the open interval. -/
def FourCountingMultiplicity (f : ℝ → ℝ) (L R : ℝ) : Prop :=
  (∃ x y z w, x < y ∧ y < z ∧ z < w ∧ ZeroAt f L R x ∧ ZeroAt f L R y ∧
    ZeroAt f L R z ∧ ZeroAt f L R w) ∨
  (∃ x y z, x < y ∧ y < z ∧ ZeroAt f L R x ∧ ZeroAt f L R y ∧
    ZeroAt f L R z ∧ (deriv f x = 0 ∨ deriv f y = 0 ∨ deriv f z = 0)) ∨
  (∃ x y, x < y ∧ Neutral f L R x ∧ Neutral f L R y) ∨
  (∃ x y, x ≠ y ∧ Triple f L R x ∧ ZeroAt f L R y) ∨
  (∃ x, Triple f L R x ∧ iteratedDeriv 3 f x = 0)

def FourSimple (f : ℝ → ℝ) (L R : ℝ) : Prop :=
  ∃ x y z w : ℝ, x < y ∧ y < z ∧ z < w ∧
    ∀ r ∈ ({x, y, z, w} : Set ℝ), r ∈ Ioo L R ∧ f r = 0 ∧ deriv f r ≠ 0

/-- A downward cubic or vanishing jet through order three. -/
def Adverse (f : ℝ → ℝ) (L R : ℝ) : Prop :=
  ∃ r ∈ Ioo L R, f r = 0 ∧ deriv f r = 0 ∧ iteratedDeriv 2 f r = 0 ∧
    iteratedDeriv 3 f r ≤ 0

def Da (D : Family) (r : ℝ) := fderiv ℝ D (r, 0) (0, 1, 0)
def Db (D : Family) (r : ℝ) := fderiv ℝ D (r, 0) (0, 0, 1)
def ratio (D : Family) (r : ℝ) := Da D r / Db D r

/-- The variation and multiplicity hypotheses of Lemma 5.14.
Joint regularity of order three suffices. -/
structure SplittingData (D : Family) (L R : ℝ) : Prop where
  smooth : ∀ r ∈ Icc L R, ContDiffAt ℝ 3 D (r, 0)
  left : slice D 0 L < 0
  right : slice D 0 R ≠ 0
  multiple : FourCountingMultiplicity (slice D 0) L R
  pos : ∀ r, Neutral (slice D 0) L R r → 0 < Db D r
  order : ∀ x y, Neutral (slice D 0) L R x → Neutral (slice D 0) L R y →
    x < y → ratio D y < ratio D x
  falling : ∀ x, Triple (slice D 0) L R x → 0 < iteratedDeriv 3 (slice D 0) x →
    deriv (ratio D) x < 0

end
end FourCycles.Restoration
