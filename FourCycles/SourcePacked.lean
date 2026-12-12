module

public import FourCycles.PackedPolynomial
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact polynomial tests for the low positive sources (§11.3)

Each argument is represented by its numerator and denominator.
A single polynomial evaluates both on real inputs and on packed
indeterminates. The strict witnesses survive at the closed face A = 1.
-/
namespace FourCycles.Saddle.SourceChecks
open FourCycles.Packing
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

inductive Row where
  | basic | centre | pole
  deriving DecidableEq

inductive Side where
  | smallL | smallR | midL | midR
  deriving DecidableEq

structure Inputs (R : Type) where
  Q : R
  B : R
  a : R
  b : R
  v : R
  w : R

structure Residues (R : Type) where
  t : R
  c : R
  r : R

namespace Inputs
variable {R : Type} [Add R] [Mul R] [Sub R] [Neg R] [Pow R ℕ]
    [OfNat R 0] [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 6]
    [OfNat R 8] [OfNat R 12] [OfNat R 17] [OfNat R 48]

def make (side : Side) (h i j : R) : Inputs R :=
  let B := 3*(1+h)
  let a := B-h+(B+h)*i
  let b := (B-h)*(1+i)
  match side with
  | .smallL => ⟨1,B,1,1+i,j,(1+i)*(1+j)⟩
  | .smallR => ⟨1,B,1,1+i,(3*B-2)*(1+j),2⟩
  | .midL => ⟨h,B,a,b,a*j,b*(1+j)⟩
  | .midR => ⟨h,B,a,b,2+j,1⟩

variable (d : Inputs R) (e : Residues R)
def k := d.B-d.Q
def s := d.B-2*d.Q
def n := d.B+d.Q
def L := d.w+d.v
def M := d.b*d.v-d.a*d.w
def D := d.L*d.M

def params (side : Side) : Row → Residues R
  | .basic => ⟨1,0,0⟩
  | .centre => if side = .smallR then ⟨0,1,0⟩ else
    ⟨d.k*(d.a+d.b)^2,d.b*(d.k*d.b-d.Q*d.a),0⟩
  | .pole => ⟨0,0,1⟩

def J := e.t*d.w*(d.k*d.w-d.Q*d.v)*d.M^2-d.k*e.c*d.D^2+
  e.r*(d.b*d.w)*(d.k*d.a*d.w+d.Q*d.b*d.v)*d.L^2
def Jd := e.t*d.w^2*(d.Q*d.L-2*d.B*d.w)*d.M^3-
  e.r*(d.b*d.w)^2*(d.Q*d.M+2*d.B*d.a*d.w)*d.L^3
def H := d.w^2*((d.b-d.a)*d.v-2*d.a*d.w)*d.J e+d.v*d.Jd e
def G := d.v^2*d.b*d.Q*d.n+(d.a-d.b)*d.v*d.w*d.k*d.n+d.a*d.w^2*d.k*d.Q
def f := e.t*d.w*d.M-e.c*d.D-e.r*d.b*d.w*d.L
def E := d.k*d.s*(d.a*(e.t-e.c)+d.b*e.r)*d.w^2+
  2*d.Q*d.k*(d.b*(e.t-e.r)+e.c*(d.a-d.b))*d.v*d.w-d.Q*d.s*e.c*d.v^2*d.b
def P := 2*d.G*d.f e+d.E e*d.D

def leftA := d.s*(d.a*(e.t-e.c)+d.b*e.r)*(d.H e)^2+2*(d.J e)^3*d.D
def leftB := -(d.P e)*(d.H e)^2-4*d.B*d.D^2*d.w^2*(d.J e)^3
def rightA := -(6*d.J e*d.D*d.w+
  (2*d.Q*(e.t-e.r)*d.b*d.v+d.s*d.w*(d.a*e.t+d.b*e.r))*d.D^2*d.w^2)*12*d.b*d.Q*d.v^2-
  (48*d.b*d.Q*d.v^2+(6*d.Q*(d.b-d.a)+(d.B+2*d.Q)*d.b)*(12*d.v+17*d.w)*d.w)*d.H e
def rightB := -(12*d.B*d.b*d.G^2*d.J e*d.w*d.Q*d.n*d.D^2*d.v^2)-
  8*d.B*d.b*d.G^3*d.H e*d.v^2-d.b*d.w*d.Q^3*d.n^3*d.D^4*d.v^2*d.P e-
  3*d.B*e.c*d.G^2*d.w*d.Q^2*d.n*d.D^5

end Inputs
def packed (side : Side) : Inputs (Poly 3) := Inputs.make side (.var 0) (.var 1) (.var 2)

theorem smallL_J (e : Row) :
    Poly.Test 95 (((packed .smallL).J ((packed .smallL).params .smallL e))-1) := by
  cases e <;> decide +kernel

theorem smallL_H (e : Row) :
    Poly.Test 95 (-((packed .smallL).H ((packed .smallL).params .smallL e))-1) := by
  cases e <;> decide +kernel

theorem smallL_leftA (e : Row) :
    Poly.Test 95 (((packed .smallL).leftA ((packed .smallL).params .smallL e))-Poly.var 2^2) := by
  cases e <;> decide +kernel

theorem midL_J (e : Row) :
    Poly.Test 190 (((packed .midL).J ((packed .midL).params .midL e))-1) := by
  cases e <;> decide +kernel

theorem midL_H (e : Row) :
    Poly.Test 190 (-((packed .midL).H ((packed .midL).params .midL e))-1) := by
  cases e <;> decide +kernel

theorem midL_leftB (e : Row) :
    Poly.Test 190 (((packed .midL).leftB ((packed .midL).params .midL e))-Poly.var 2^2) := by
  cases e <;> decide +kernel

theorem smallR_rightA (e : Row) :
    Poly.Test 95 (((packed .smallR).rightA ((packed .smallR).params .smallR e))-1) := by
  cases e <;> decide +kernel

theorem midR_rightB (e : Row) :
    Poly.Test 146 (((packed .midR).rightB ((packed .midR).params .midR e))-Poly.var 0^3) := by
  cases e <;> decide +kernel

end FourCycles.Saddle.SourceChecks
