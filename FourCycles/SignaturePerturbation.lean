module

public import FourCycles.Discriminant
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Perturbing a singular binary form (Proposition 11.14)

At any nonzero v we can vary the four entries of DQ(v) independently.
At a rank-one matrix we use the negative gradient of the determinant.
At the zero matrix we use diag(1,-1).
-/

namespace FourCycles
open Set Filter
open scoped Topology

def Poly.addQuad (p u : Poly) (t : ℝ) : Poly :=
  { p with xx := p.xx + t * u.xx, xy := p.xy + t * u.xy, yy := p.yy + t * u.yy }

def Field.addQuad (F U : Field) (t : ℝ) : Field :=
  ⟨F.X.addQuad U.X t, F.Y.addQuad U.Y t⟩

@[simp] theorem Field.addQuad_zero (F U : Field) : F.addQuad U 0 = F := by
  simp [Field.addQuad, Poly.addQuad]

/-- Prescribe the gradient of a homogeneous quadratic at v. -/
theorem Poly.gradient_onto {v : Plane} (hv : v ≠ 0) (a b : ℝ) :
    ∃ p : Poly, p.quad.dx v = a ∧ p.quad.dy v = b := by
  rcases eq_or_ne v.1 0 with hz | hx
  · have hy : v.2 ≠ 0 := fun hy => hv (Prod.ext hz hy)
    refine ⟨⟨0, a / v.2, b / (2*v.2), 0, 0, 0⟩, ?_, ?_⟩
    · dsimp [Poly.dx, Poly.quad]; field_simp; ring
    · simp only [Poly.dy, Poly.quad, hz, mul_zero]; field_simp; ring
  · refine ⟨⟨(a*v.1 - b*v.2)/(2*v.1^2), b/v.1, 0, 0, 0, 0⟩, ?_, ?_⟩
    · dsimp [Poly.dx, Poly.quad]; field_simp; ring
    · dsimp [Poly.dy, Poly.quad]; field_simp; ring

theorem Field.H_move (F U : Field) (t : ℝ) (v : Plane) :
    (F.addQuad U t).H v =
      (F.X.quad.dx v + t * U.X.quad.dx v) * (F.Y.quad.dy v + t * U.Y.quad.dy v) -
      (F.X.quad.dy v + t * U.X.quad.dy v) * (F.Y.quad.dx v + t * U.Y.quad.dx v) := by
  simp only [Field.addQuad, Poly.addQuad, Field.H, Field.det, Field.quad, Poly.dx, Poly.dy,
    Poly.quad]
  ring

theorem det_perturbation (a b c d : ℝ) (h : a*d - b*c = 0) :
    ∃ u v w z : ℝ, ∀ t : ℝ, 0 < t → (a+t*u)*(d+t*z) - (b+t*v)*(c+t*w) < 0 := by
  rcases eq_or_ne (a^2+b^2+c^2+d^2) 0 with hz | hn
  · have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    refine ⟨1, 0, 0, -1, ?_⟩
    intro t ht
    simp only [ha, hb, hc, hd, mul_zero, mul_one, mul_neg, zero_add, sub_zero]
    exact neg_neg_of_pos (mul_pos ht ht)
  · refine ⟨-d, c, b, -a, ?_⟩
    intro t ht
    have hpos : 0 < a^2+b^2+c^2+d^2 := lt_of_le_of_ne (by positivity) hn.symm
    calc
      _ = (1+t^2)*(a*d-b*c) - t*(a^2+b^2+c^2+d^2) := by ring
      _ < 0 := by rw [h, mul_zero, zero_sub]; exact neg_neg_of_pos (mul_pos ht hpos)

theorem Field.make_negative (F : Field) {v : Plane} (hv : v ≠ 0) (hz : F.H v = 0) :
    ∃ U : Field, ∀ t : ℝ, 0 < t → (F.addQuad U t).H v < 0 := by
  obtain ⟨a,b,c,d,ht⟩ := det_perturbation _ _ _ _ hz
  obtain ⟨X, h₁, h₂⟩ := Poly.gradient_onto hv a b
  obtain ⟨Y, h₃, h₄⟩ := Poly.gradient_onto hv c d
  refine ⟨⟨X,Y⟩, ?_⟩
  intro t h
  rw [Field.H_move, h₁, h₂, h₃, h₄]
  exact ht t h

/-- The negative sign at v survives genericization. -/
theorem Field.negative_near (F : Field) (v : Plane) (h : F.H v < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (F.toSquares t).H v < 0 := by
  have hc : ContinuousAt (fun t => (F.toSquares t).H v) 0 := by
    dsimp only [Field.H, Field.toSquares, Field.det, Field.quad, Poly.quad, Poly.dx, Poly.dy]
    fun_prop
  exact hc.eventually_lt_const (by simpa using h)

end FourCycles
