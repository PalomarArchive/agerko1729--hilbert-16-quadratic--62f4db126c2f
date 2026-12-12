module

public import FourCycles.Conclusion

@[expose] public section

/-!
# The planar bounds with twelve explicit real coefficients

The functions in the statements use the point, orbit and nest definitions
of `QuadraticODE`. The coefficient structure occurs only in the proofs.
This file is an optional consequence of the library, not an input to it.
-/

namespace QuadraticODE.Coefficients

def velocity (a b c d e f g h i j k l : ℝ) (z : Point) : Point :=
  (a*z.1^2 + b*z.1*z.2 + c*z.2^2 + d*z.1 + e*z.2 + f,
   g*z.1^2 + h*z.1*z.2 + i*z.2^2 + j*z.1 + k*z.2 + l)

def determinant (a b c g h i : ℝ) (z : Point) : ℝ :=
  (2*a*z.1 + b*z.2)*(h*z.1 + 2*i*z.2) -
  (b*z.1 + 2*c*z.2)*(2*g*z.1 + h*z.2)

theorem upper_bound (a b c d e f g h i j k l : ℝ) :
    let v := velocity a b c d e f g h i j k l
    (∀ z, (nest v z).encard ≤ 3) ∧ (cycles v).encard ≤ 4 ∧
    ((cycles v).encard = 4 → distribution v) := by
  let F : FourCycles.Field := ⟨⟨a,b,c,d,e,f⟩, ⟨g,h,i,j,k,l⟩⟩
  exact (upper_eq F).mpr (FourCycles.theorem_1_1 F)

theorem three_cycles (a b c d e f g h i j k l : ℝ)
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

theorem four_attained :
    ∃ a b c d e f g h i j k l : ℝ, (cycles (velocity a b c d e f g h i j k l)).encard = 4 := by
  obtain ⟨v, hv, heq⟩ := bound.2
  obtain ⟨F, rfl⟩ := (FourCycles.Field.representable_iff _).mpr hv
  exact ⟨F.X.xx, F.X.xy, F.X.yy, F.X.x, F.X.y, F.X.c,
         F.Y.xx, F.Y.xy, F.Y.yy, F.Y.x, F.Y.y, F.Y.c, heq⟩

end QuadraticODE.Coefficients

#print axioms QuadraticODE.Coefficients.upper_bound
#print axioms QuadraticODE.Coefficients.three_cycles
#print axioms QuadraticODE.Coefficients.four_attained
