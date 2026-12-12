module

public import FourCycles.PackedPolynomial

@[expose] public section

/-!
# Coefficient certificates for the exterior profiles (§14)

These are the five strict polynomial tests used in (14.12),
cleared before the position substitutions. In particular the
tangent test subtracts the monomial `t^3 r^2` to witness
strictness on the full open domain.
-/

namespace FourCycles.Jacobi.Profiles

open Packing

inductive Side where
  | lower | upper
  deriving DecidableEq

inductive Form where
  | cubic | first | third
  deriving DecidableEq

/-- The two denominator variables `R` and `X` scale the section
and the cut respectively. -/
structure Data (α : Type) where
  D : α
  H : α
  P : α
  R : α
  J : α
  M : α
  X : α
  x : α
  C : α
  k : α

structure Triple (α : Type) where
  Q : α
  dQ : α
  ddQ : α
  e : α

structure Values (α : Type) where
  Q : α
  A : α
  L : α
  E : α
  F : α
  T : α

namespace Packed

abbrev P := Poly 3

def chart (side : Side) (t s r : P) : Data P :=
  match side with
  | .lower =>
    let H := t+1
    let P := 2*t+5
    let R := 5*(1+s)
    let J := 2*t*s
    let M := J+R
    ⟨t,H,P,R,J,M,(P*R+2*J)*(1+r),2*M*r,H*P,2⟩
  | .upper =>
    let a := t+2
    let H := a+1
    let P := 2*a-1
    let R := 5*(a+4)*(1+s)
    let M := P*(5+(a+4)*s)
    ⟨a+2,H,P,R,M+R,M,(H*R+M)*(1+r),M*r,H*a,1⟩

def triple (d : Data P) (i : Form) : Triple P :=
  let X := d.X
  let x := d.x
  match i with
  | .cubic => ⟨(2*d.D*d.R-5*d.J)*X+3*d.J*x,3*d.J,0,0⟩
  | .first => ⟨X+x,1,0,2⟩
  | .third =>
    let q₀ := 3*d.k*d.M^2
    let q₁ := -d.k*d.M*(2*(d.H*d.R+d.M+d.J)+d.M)
    let q₂ := d.C*d.R^2+d.k*d.J*(d.H*d.R+d.M)
    ⟨q₀*X^3+q₁*x*X^2+q₂*x^2*(X+x),q₁*X^2+q₂*x*(2*X+3*x),q₂*(2*X+6*x),4⟩

def values (d : Data P) (h : Triple P) : Values P :=
  let X := d.X
  let x := d.x
  let n := d.M*X-d.J*x
  let u := X-x
  let e := d.H*d.R-2*d.J
  let Y := (d.P*d.R-2*d.M)*X-e*x
  let Z := d.P^2*X^3*d.R^2
  let G := (25-d.P^2)*X^3*d.R^2+100*u^2*e*((d.D*d.R-2*d.J)*X+d.J*x)
  let b := x*n
  let db := n-d.J*x
  let g := (X+2*x)*n+d.D*d.R*X*x
  let dg := 2*n-(X+2*x)*d.J+d.D*d.R*X
  let V := g+(2*x+h.e*u)*n
  let dV := dg+(2-h.e)*n-(2*x+h.e*u)*d.J
  let A := V*h.Q-u*b*h.dQ
  let dA := dV*h.Q+V*h.dQ+b*h.dQ-u*db*h.dQ-u*b*h.ddQ
  let B := b*h.Q
  let L := (5*g*h.Q-A)*A-5*u*(B*dA-(db*h.Q+b*h.dQ)*A)
  let T := (3*G*h.Q+20*A*Y)*L-12*h.Q*Z*A^2
  ⟨h.Q,A,L,10*X*n*h.Q-A,2*L-A^2,T⟩


set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

def row (s : Side) (i : Form) : Values P :=
  let d := chart s (.var 0) (.var 1) (.var 2)
  values d (triple d i)

theorem Q (s : Side) (i : Form) : Poly.Test 48 ((row s i).Q-Poly.var 0) := by
  cases s <;> cases i <;> decide +kernel

theorem A (s : Side) (i : Form) : Poly.Test 80 ((row s i).A-Poly.var 0) := by
  cases s <;> cases i <;> decide +kernel

theorem E (s : Side) (i : Form) : Poly.Test 80 ((row s i).E-Poly.var 0) := by
  cases s <;> cases i <;> decide +kernel

theorem F (s : Side) (i : Form) : Poly.Test 165 ((row s i).F-Poly.var 0^2) := by
  cases s <;> cases i <;> decide +kernel

theorem T (s : Side) (i : Form) : Poly.Test 258 ((row s i).T-Poly.var 0^3*Poly.var 2^2) := by
  cases s <;> cases i <;> decide +kernel

end Packed

end FourCycles.Jacobi.Profiles
