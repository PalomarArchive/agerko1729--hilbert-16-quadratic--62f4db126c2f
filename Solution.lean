module

public import FourCycles

@[expose] public section

/-!
# Limit cycles of planar quadratic fields

The first two results use the polynomial formulation in
`FourCycles.Conclusion`. For the third we evaluate the quadratic
Jacobian determinant in the coefficient representation.
-/

namespace QuadraticODE

namespace Palomar

/-- Every quadratic field satisfies the bounds and the distribution rule.
Some quadratic field has exactly four limit cycles. -/
theorem bound : Claim := by
  exact QuadraticODE.bound

/-- The supremum over all planar fields of degree at most two equals four. -/
theorem hilbert_number_eq_four : H2 = 4 := by
  exact QuadraticODE.hilbert_number_eq_four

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
  let F : FourCycles.Field := ⟨⟨a,b,c,d,e,f⟩, ⟨g,h,i,j,k,l⟩⟩
  have heq : F.H z = determinant a b c g h i z := by
    simp [FourCycles.Field.H, FourCycles.Field.quad, FourCycles.Field.det,
          FourCycles.Poly.quad, FourCycles.Poly.dx, FourCycles.Poly.dy, F, determinant]
  apply QuadraticODE.corollary_1_2 F
  intro pos
  have hp := pos z hne
  rw [heq] at hp
  exact (not_lt.mpr hs) hp

end Palomar
end QuadraticODE
