module

public import FourCycles.Field
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Coverage of all real planar fields of degree at most two (`intro:main`)

The two components of an arbitrary field in mathlib's multivariate
polynomial model are represented by the six coefficients in `Poly`.
Conversely each choice of the twelve real coefficients defines two
multivariate polynomials of total degree at most two.
-/

namespace FourCycles
noncomputable section

abbrev BinaryPolynomial := MvPolynomial (Fin 2) ℝ

namespace Poly

def term (i j : ℕ) (c : ℝ) : Poly :=
  ⟨if i=2 then c else 0, if i=1 ∧ j=1 then c else 0, if j=2 then c else 0,
   if i=1 ∧ j=0 then c else 0, if i=0 ∧ j=1 then c else 0, if i=0 ∧ j=0 then c else 0⟩

private theorem eval_term {i j : ℕ} (h : i+j ≤ 2) (c : ℝ) (z : Plane) :
    (term i j c).eval z = c*(z.1^i*z.2^j) := by
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | simp [eval,term,mul_assoc]

def ofPolynomial (p : BinaryPolynomial) : Poly :=
  let t := fun i : Fin 2 →₀ ℕ => term (i 0) (i 1) (p.coeff i)
  ⟨∑ i ∈ p.support, (t i).xx, ∑ i ∈ p.support, (t i).xy, ∑ i ∈ p.support, (t i).yy,
   ∑ i ∈ p.support, (t i).x, ∑ i ∈ p.support, (t i).y, ∑ i ∈ p.support, (t i).c⟩

theorem ofPolynomial_eval (p : BinaryPolynomial) (hp : p.totalDegree ≤ 2) (z : Plane) :
    (ofPolynomial p).eval z = MvPolynomial.eval ![z.1,z.2] p := by
  rw [MvPolynomial.eval_eq']
  simp only [eval,ofPolynomial,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := (MvPolynomial.le_totalDegree hi).trans hp
  have hdeg : i 0 + i 1 ≤ 2 := by
    simpa [Finsupp.sum_fintype,Fin.sum_univ_two] using hh
  rw [Fin.prod_univ_two]
  exact eval_term hdeg (p.coeff i) z

def polynomial (p : Poly) : BinaryPolynomial :=
  let X := MvPolynomial.X 0
  let Y := MvPolynomial.X 1
  MvPolynomial.C p.xx * X^2 + MvPolynomial.C p.xy * (X*Y) + MvPolynomial.C p.yy * Y^2 +
    MvPolynomial.C p.x * X + MvPolynomial.C p.y * Y + MvPolynomial.C p.c

theorem polynomial_eval (p : Poly) (z : Plane) :
    MvPolynomial.eval ![z.1,z.2] p.polynomial = p.eval z := by
  simp [polynomial,eval,mul_assoc]

private theorem sum_le {p q : BinaryPolynomial} (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
    (p+q).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

private theorem scale_le (x : ℝ) {p : BinaryPolynomial} (hp : p.totalDegree ≤ 2) :
    (MvPolynomial.C x*p).totalDegree ≤ 2 := by
  exact (MvPolynomial.totalDegree_mul (MvPolynomial.C x) p).trans (by simpa using hp)

theorem polynomial_degree (p : Poly) : p.polynomial.totalDegree ≤ 2 := by
  have hv : (MvPolynomial.X 0 * MvPolynomial.X 1 : BinaryPolynomial).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  unfold polynomial
  repeat' first | apply sum_le | apply scale_le | exact hv | solve | simp

end Poly

/-- All fields quantified over in Theorem 1.1 and the auxiliary Perko bound. -/
theorem Field.representable_iff (v : Plane → Plane) :
    (∃ F : Field, F.eval = v) ↔ ∃ P Q : BinaryPolynomial, P.totalDegree ≤ 2 ∧ Q.totalDegree ≤ 2 ∧
      ∀ z, v z = (MvPolynomial.eval ![z.1,z.2] P,MvPolynomial.eval ![z.1,z.2] Q) := by
  constructor
  · rintro ⟨F,rfl⟩
    refine ⟨F.X.polynomial,F.Y.polynomial,F.X.polynomial_degree,F.Y.polynomial_degree,?_⟩
    intro z
    rw [Poly.polynomial_eval,Poly.polynomial_eval]
    rfl
  rintro ⟨P,Q,hP,hQ,h⟩
  refine ⟨⟨Poly.ofPolynomial P,Poly.ofPolynomial Q⟩,funext fun z => ?_⟩
  rw [h]
  exact Prod.ext (Poly.ofPolynomial_eval P hP z) (Poly.ofPolynomial_eval Q hQ z)

end

end FourCycles
