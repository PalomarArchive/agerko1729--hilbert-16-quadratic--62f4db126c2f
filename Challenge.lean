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
# Limit cycles of planar quadratic fields

The count is taken over distinct isolated periodic orbits of a single field.
The extended cardinality `Set.encard` assigns infinity to an infinite set.
The three statements below give the bounds and their attainment, the value
of the supremum, and the stronger bound under a sign condition.
-/

namespace QuadraticODE

open Set

/-- A point in the real plane, in Cartesian coordinates. -/
abbrev Point := ℝ × ℝ

/-- A real polynomial in two variables. -/
abbrev Polynomial := MvPolynomial (Fin 2) ℝ

/-- All vector fields with both components of total degree at most two. -/
def quadratic (v : Point → Point) : Prop :=
  ∃ P Q : Polynomial, P.totalDegree ≤ 2 ∧ Q.totalDegree ≤ 2 ∧
    ∀ z, v z = (MvPolynomial.eval ![z.1,z.2] P, MvPolynomial.eval ![z.1,z.2] Q)

/-- The image of a nonconstant solution with a strictly positive period. -/
def closedOrbit (v : Point → Point) (Γ : Set Point) : Prop :=
  ∃ z : ℝ → Point, (∀ t, HasDerivAt z (v (z t)) t) ∧ (∃ s t, z s ≠ z t) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) ∧ range z = Γ

/-- The limit cycles of v. Each is a periodic orbit with an open neighbourhood
that meets no other periodic orbit. We count distinct orbit images. -/
def cycles (v : Point → Point) : Set (Set Point) :=
  {Γ | closedOrbit v Γ ∧ ∃ U : Set Point, IsOpen U ∧ Γ ⊆ U ∧
    ∀ Γ', closedOrbit v Γ' → (Γ' ∩ U).Nonempty → Γ' = Γ}

/-- The limit cycles enclosing a. This requires a to be an equilibrium in
a bounded connected component of the complement of the orbit. -/
def nest (v : Point → Point) (a : Point) : Set (Set Point) :=
  {Γ | Γ ∈ cycles v ∧ v a = 0 ∧ a ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ a)}

/-- Exactly two equilibria have nonempty nests. These nests partition the
limit cycles into groups of three and one. -/
def distribution (v : Point → Point) : Prop :=
  ∃ a b, a ≠ b ∧ {z | (nest v z).Nonempty} = {a,b} ∧ Disjoint (nest v a) (nest v b) ∧
    cycles v = nest v a ∪ nest v b ∧ (nest v a).encard = 3 ∧ (nest v b).encard = 1

/-- At most three cycles enclose any one equilibrium, and at most four occur
in the plane. In the case of four the distribution is three and one. -/
def upper (v : Point → Point) : Prop :=
  (∀ a, (nest v a).encard ≤ 3) ∧ (cycles v).encard ≤ 4 ∧
    ((cycles v).encard = 4 → distribution v)

/-- The bounds and equality case for every quadratic field, with existence
of a quadratic field having exactly four limit cycles. -/
def Claim : Prop :=
  (∀ v, quadratic v → upper v) ∧ ∃ v, quadratic v ∧ (cycles v).encard = 4

/-- The supremum over all degree-at-most-two fields, possibly infinite. -/
noncomputable def H2 : ℕ∞ := ⨆ v : {v // quadratic v}, (cycles v.val).encard

namespace Palomar

/-- Every quadratic field satisfies the bounds and the distribution rule.
Some quadratic field has exactly four limit cycles. -/
theorem bound : Claim := by
  sorry

/-- The supremum over all planar fields of degree at most two equals four. -/
theorem hilbert_number_eq_four : H2 = 4 := by
  sorry

/-- Vector field with six coefficients per component, in the order
x^2, xy, y^2, x, y, 1. -/
def velocity (a b c d e f g h i j k l : ℝ) (z : Point) : Point :=
  (a*z.1^2 + b*z.1*z.2 + c*z.2^2 + d*z.1 + e*z.2 + f,
   g*z.1^2 + h*z.1*z.2 + i*z.2^2 + j*z.1 + k*z.2 + l)

/-- Determinant of the Jacobian of the homogeneous quadratic part of
`velocity`, evaluated at z. -/
def determinant (a b c g h i : ℝ) (z : Point) : ℝ :=
  (2*a*z.1 + b*z.2)*(h*z.1 + 2*i*z.2) -
  (b*z.1 + 2*c*z.2)*(2*g*z.1 + h*z.2)

/-- If the determinant is nonpositive at some nonzero point, the field has
at most three limit cycles in the whole plane. -/
theorem corollary_1_2 (a b c d e f g h i j k l : ℝ)
    (z : Point) (hne : z ≠ 0) (hs : determinant a b c g h i z ≤ 0) :
    (cycles (velocity a b c d e f g h i j k l)).encard ≤ 3 := by
  sorry

end Palomar
end QuadraticODE
