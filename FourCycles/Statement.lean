module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The planar quadratic bound in the language of mathlib

This file only imports mathlib. `Claim` combines the upper bound
and attainment in Theorem 1.1. It uses no special coordinates,
coefficients, return maps or hypotheses from the proof.
-/

namespace QuadraticODE

open Set

abbrev Point := ℝ × ℝ
abbrev Polynomial := MvPolynomial (Fin 2) ℝ

/-- All vector fields with both components of total degree at most two. -/
def quadratic (v : Point → Point) : Prop :=
  ∃ P Q : Polynomial, P.totalDegree ≤ 2 ∧ Q.totalDegree ≤ 2 ∧
    ∀ z, v z = (MvPolynomial.eval ![z.1,z.2] P, MvPolynomial.eval ![z.1,z.2] Q)

/-- The image of a nonconstant solution with a strictly positive period. -/
def closedOrbit (v : Point → Point) (Γ : Set Point) : Prop :=
  ∃ z : ℝ → Point, (∀ t, HasDerivAt z (v (z t)) t) ∧ (∃ s t, z s ≠ z t) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) ∧ range z = Γ

/-- Some open neighbourhood meets no other periodic orbit. -/
def cycles (v : Point → Point) : Set (Set Point) :=
  {Γ | closedOrbit v Γ ∧ ∃ U : Set Point, IsOpen U ∧ Γ ⊆ U ∧
    ∀ Γ', closedOrbit v Γ' → (Γ' ∩ U).Nonempty → Γ' = Γ}

/-- The cycles with equilibrium `a` in the bounded component. -/
def nest (v : Point → Point) (a : Point) : Set (Set Point) :=
  {Γ | Γ ∈ cycles v ∧ v a = 0 ∧ a ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ a)}

/-- There are just two occupied nests. They partition the four cycles. -/
def distribution (v : Point → Point) : Prop :=
  ∃ a b, a ≠ b ∧ {z | (nest v z).Nonempty} = {a,b} ∧ Disjoint (nest v a) (nest v b) ∧
    cycles v = nest v a ∪ nest v b ∧ (nest v a).encard = 3 ∧ (nest v b).encard = 1

/-- Extended cardinality counts an infinite family as infinity. -/
def upper (v : Point → Point) : Prop :=
  (∀ a, (nest v a).encard ≤ 3) ∧ (cycles v).encard ≤ 4 ∧
    ((cycles v).encard = 4 → distribution v)

/-- The upper bound, equality configuration and existence of equality. -/
def Claim : Prop :=
  (∀ v, quadratic v → upper v) ∧ ∃ v, quadratic v ∧ (cycles v).encard = 4

/-- The supremum over all degree-at-most-two fields, possibly infinite. -/
noncomputable def H2 : ℕ∞ := ⨆ v : {v // quadratic v}, (cycles v.val).encard

end QuadraticODE
