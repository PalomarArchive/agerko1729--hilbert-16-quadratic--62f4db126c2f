module

public import FourCycles.PackedPolynomial
public import Mathlib.Tactic

@[expose] public section

/-! # Cleared column inequalities for the first large-ratio test (§9)

Each test is homogenized in the five pairs of numerator and
denominator variables before interval substitutions. Positivity is
checked by the kernel via Kronecker substitution. Subtraction of
the cube of the third variable supplies strict witnesses even on
the closed parameter faces.
-/

namespace FourCycles.One.Stable.Cert
open FourCycles.Packing
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

structure Data (α : Type) where
  M : α
  D : α
  A : α
  B : α
  T : α
  Z : α
  C : α
  E : α
  U : α
  V : α

abbrev P := Poly 3

def Data.real (d : Data P) (x : Fin 3 → ℝ) : Data ℝ :=
  ⟨Poly.eval x d.M,Poly.eval x d.D,Poly.eval x d.A,Poly.eval x d.B,Poly.eval x d.T,
    Poly.eval x d.Z,Poly.eval x d.C,Poly.eval x d.E,Poly.eval x d.U,Poly.eval x d.V⟩

inductive Row where
  | lowLeft | lowZero | lowOne | midLeft | midRight | highLeft | highRight
  deriving DecidableEq

def data (d : Row) : Data P :=
  let s := Poly.var 0
  let u := Poly.var 1
  let v := Poly.var 2
  match d with
  | .lowLeft | .lowZero | .lowOne =>
    let M := 3*s
    let D := 2*(1+s)
    let B := M+3*D
    let A := 4*M+2*D+B*u
    let T := if d = .lowLeft then (4*M+2*D)*v else A+B*v
    let Z := if d = .lowLeft then B*(1+v) else B
    let X := if d = .lowLeft then M*A^2*Z^2+(2*D-M)*B^2*T^2 else if d = .lowOne then 1 else 0
    let Y := if d = .lowLeft then 2*D*A^2*Z^2 else 1
    let C := 10*M*Y+D*X
    let E := 5*D*Y
    let U := 4*X*(2*M+D)^3*(6*(M+3*D)^2*(3*M+4*D)-25*D*(M+D)*(10*M+D))
    let V := 3125*Y*D^2*(2*D-M)*(D+M)^3
    ⟨M,D,A,B,T,Z,C,E,U,V⟩
  | .midLeft | .midRight =>
    let M := 3+4*s
    let D := 2*(1+s)
    let B := (M+3*D)*(1+u)
    let A := 4*M+2*D+2*(M+3*D)*u
    let T := if d = .midLeft then A*v else A+B*v
    let Z := if d = .midLeft then B*(1+v) else B
    ⟨M,D,A,B,T,Z,6*(M+3*D)^2*(3*M+4*D),125*(M+D)*D^2,0,1⟩
  | .highLeft | .highRight =>
    let A := 2+u
    let M := 15*(A-1)+2*(9*A-8)*s
    let D := 10*(A-1)*(1+s)
    let T := if d = .highLeft then 2*v else A+v
    let Z := if d = .highLeft then 1+v else 1
    ⟨M,D,A,1,T,Z,M+2*D,D,0,1⟩

def multF : Row → P
  | .highLeft => (1+9*Poly.var 2)^100*(1+Poly.var 1)^16
  | _ => 1

def multB : Row → P
  | .lowLeft => (1+9*Poly.var 2)^2
  | .lowZero | .lowOne => (3+Poly.var 2)^3
  | .midRight => (10+Poly.var 2)^25
  | .highLeft => (1+9*Poly.var 2)^25
  | _ => 1

def n (d : Data P) := (d.M+2*d.D)*d.D*d.B*d.T^2+d.M*(d.M+2*d.D)*(d.A-d.B)*d.T*d.Z+d.A*d.M*d.D*d.Z^2

def rawF (d : Data P) :=
  let h := d.M*d.A+2*d.M*d.B+d.D*d.B
  let g := d.D*d.A-d.M*d.B
  let f := d.Z*n d*((3*g+h)*d.T-2*h*d.Z)*d.E+
    d.C*d.D^2*(d.B*d.T-d.A*d.Z)*(d.Z+d.T)^2*(d.T*g-h*d.Z)
  d.V*d.T^2*f-d.U*d.E*d.D^2*g*(d.B*d.T-d.A*d.Z)*(d.Z+d.T)^5

def rawB (d : Data P) :=
  let g := d.D*d.A-d.M*d.B
  let k := (d.D*d.T-d.M*d.Z)^2*(d.T-2*d.Z)*d.B+g*((3*d.D+d.M)*d.T-2*d.M*d.Z)*d.Z^2
  d.E*n d*k-d.C*d.D^3*(d.B*d.T-d.A*d.Z)^2*(d.Z+d.T)^2*(d.D*d.T-d.M*d.Z)

def rawP (d : Data P) :=
  let l := d.D*d.B^2*d.T^3+2*d.A*d.B*(d.M+d.D)*d.T^2*d.Z+
    d.A*(d.A*d.M+d.B*d.M+3*d.B*d.D)*d.T*d.Z^2+2*d.A^2*d.M*d.Z^3
  (d.B*d.T-d.A*d.Z)^2*rawB d+d.A*(d.Z+d.T)^2*d.D*
    (d.E*n d*l-d.C*d.D^2*(d.B*d.T-d.A*d.Z)^2*(d.Z+d.T)^2*(d.D*d.B*d.T+d.M*d.A*d.Z))

set_option maxHeartbeats 10000000 in
theorem checkedF (d : Row) :
    Poly.Test 450 (multF d*rawF (data d)-Poly.var 2^3) := by
  cases d <;> decide +kernel

set_option maxHeartbeats 10000000 in
theorem checkedB (d : Row) :
    Poly.Test 195 (multB d*rawB (data d)-Poly.var 2^3) := by
  cases d <;> decide +kernel

set_option maxHeartbeats 10000000 in
theorem checkedP (d : Row) :
    Poly.Test 125 (rawP (data d)-Poly.var 2^3) := by
  cases d <;> decide +kernel

end FourCycles.One.Stable.Cert
