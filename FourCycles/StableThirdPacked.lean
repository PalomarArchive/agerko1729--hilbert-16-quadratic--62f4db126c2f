module

public import FourCycles.StablePacked

@[expose] public section

/-! # Polynomial tests at exponent one third (§9)

The mixed row uses the weaker deficit correction x/2 - 5x/(2y).
For the right weight it suffices to subdivide at s = 1/2.
-/

namespace FourCycles.One.Stable.Third
open FourCycles.Packing Poly
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

inductive Row
  | large | low | high | near | direct | mixed
  deriving DecidableEq

structure Triple (α : Type) where
  a : α
  z : α
  r : α
  d : α
  s : α
  f : α

structure Basis (α : Type) where
  L : α
  M : α
  D : α
  H : α
  U : α
  V : α

def triple (row : Row) (u v w : Poly 3) : Triple (Poly 3) :=
  let r := if row = .large then 3+5*v else 3*v
  let d := 5*(1+v)
  let s := match row with
    | .high => 1+2*w
    | .direct => 2*r^2+w*d^2
    | .mixed => 2*r^2*w
    | _ => w
  let f := match row with
    | .low | .high => 2*(1+w)
    | .direct | .mixed => (1+w)*d^2
    | _ => 1+w
  let a := match row with
    | .large => 2*u
    | .near => 2*s^3*(1+3*u)
    | .mixed => 2*s^3+2*u*f^3
    | _ => 2*s^3+6*u*f^3
  let z := match row with
    | .large => 1+u
    | .mixed => (1+u)*f^3
    | _ => 3*(1+u)*f^3
  ⟨a,z,r,d,s,f⟩

def basis (t : Triple (Poly 3)) : Basis (Poly 3) :=
  let a := t.a
  let z := t.z
  let r := t.r
  let d := t.d
  let s := t.s
  let f := t.f
  ⟨(d^3-r^3)*(d^3*z+a*r^3),
   (f^3-s^3)*(a*f^3+z*s^3),
   (2*d^3*z-a*r^3)*(d^3-r^3)+r^3*(d^3*z+a*r^3),
   3*s^3*(a*f^3+z*s^3)+a*f^3*(f^3-s^3),
   3*((3*z-6*a)*r^4*d^2+2*a*r^6-4*(z-a)*r^3*d^3+z*d^6),
   3*((3*z-6*a)*s^2*f^4+2*a*f^6-4*(z-a)*s^3*f^3+z*s^6)⟩

def row (i : Row) (t : Triple (Poly 3)) (b : Basis (Poly 3)) : Poly 3 :=
  match i with
  | .large => 28*b.L^2-6*b.D*b.U
  | .low | .high => 6*b.V*b.H-28*b.M^2
  | .direct | .near => t.s^2*t.f^4*b.H*b.L^2-t.r^4*t.d^2*b.D*b.M^2
  | .mixed => 2*t.d^3*t.z*t.f^3*(b.V*b.H*b.L^2-b.U*b.M^2*b.D)+
    b.U*b.M^2*b.L*t.r^3*(t.a*t.f^3-5*t.s^3*t.z)

def entry (i : Row) :=
  let t := triple i (var 0) (var 1) (var 2)
  row i t (basis t)

theorem checked (i : Row) : Test 320 (entry i) := by cases i <;> decide +kernel

noncomputable section

def tripleR (row : Row) (u v w : ℝ) : Triple ℝ :=
  let r := if row = .large then 3+5*v else 3*v
  let d := 5*(1+v)
  let s := match row with
    | .high => 1+2*w
    | .direct => 2*r^2+w*d^2
    | .mixed => 2*r^2*w
    | _ => w
  let f := match row with
    | .low | .high => 2*(1+w)
    | .direct | .mixed => (1+w)*d^2
    | _ => 1+w
  let a := match row with
    | .large => 2*u
    | .near => 2*s^3*(1+3*u)
    | .mixed => 2*s^3+2*u*f^3
    | _ => 2*s^3+6*u*f^3
  let z := match row with
    | .large => 1+u
    | .mixed => (1+u)*f^3
    | _ => 3*(1+u)*f^3
  ⟨a,z,r,d,s,f⟩

def basisR (t : Triple ℝ) : Basis ℝ :=
  let a := t.a
  let z := t.z
  let r := t.r
  let d := t.d
  let s := t.s
  let f := t.f
  ⟨(d^3-r^3)*(d^3*z+a*r^3),
   (f^3-s^3)*(a*f^3+z*s^3),
   (2*d^3*z-a*r^3)*(d^3-r^3)+r^3*(d^3*z+a*r^3),
   3*s^3*(a*f^3+z*s^3)+a*f^3*(f^3-s^3),
   3*((3*z-6*a)*r^4*d^2+2*a*r^6-4*(z-a)*r^3*d^3+z*d^6),
   3*((3*z-6*a)*s^2*f^4+2*a*f^6-4*(z-a)*s^3*f^3+z*s^6)⟩

def rowR (i : Row) (t : Triple ℝ) (b : Basis ℝ) : ℝ :=
  match i with
  | .large => 28*b.L^2-6*b.D*b.U
  | .low | .high => 6*b.V*b.H-28*b.M^2
  | .direct | .near => t.s^2*t.f^4*b.H*b.L^2-t.r^4*t.d^2*b.D*b.M^2
  | .mixed => 2*t.d^3*t.z*t.f^3*(b.V*b.H*b.L^2-b.U*b.M^2*b.D)+
    b.U*b.M^2*b.L*t.r^3*(t.a*t.f^3-5*t.s^3*t.z)

def Triple.real (x : Fin 3 → ℝ) (t : Triple (Poly 3)) : Triple ℝ :=
  ⟨eval x t.a,eval x t.z,eval x t.r,eval x t.d,eval x t.s,eval x t.f⟩

def Basis.real (x : Fin 3 → ℝ) (b : Basis (Poly 3)) : Basis ℝ :=
  ⟨eval x b.L,eval x b.M,eval x b.D,eval x b.H,eval x b.U,eval x b.V⟩

theorem nonneg (i : Row) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ rowR i (tripleR i u v w) (basisR (tripleR i u v w)) := by
  let x := ![u,v,w]
  have he := sound (checked i) (x := x) (by intro j;fin_cases j <;> simp [x,hu,hv,hw])
  have hv' : (triple i (var 0) (var 1) (var 2)).real x = tripleR i u v w := by
    delta triple tripleR
    cases i <;> simp [Triple.real,x]
  have hb (t : Triple (Poly 3)) : (basis t).real x = basisR (t.real x) := by
    simp [basis,basisR,Triple.real,Basis.real]
  have hr (t : Triple (Poly 3)) (b : Basis (Poly 3)) :
      eval x (row i t b) = rowR i (t.real x) (b.real x) := by
    cases i <;> simp [row,rowR,Triple.real,Basis.real]
  simpa only [entry,hr,hb,hv'] using he

end
end FourCycles.One.Stable.Third
