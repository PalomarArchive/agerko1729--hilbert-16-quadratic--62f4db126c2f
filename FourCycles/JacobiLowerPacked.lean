module

public import FourCycles.PackedPolynomial

@[expose] public section

/-!
# Certificates on the rising branch below the reference, lower chart

In Lemma 14.5 the signs of the product coefficients suffice once
both factors on the left are controlled. We retain six tests per
range, because the signs of the two individual curvature
coefficients are then unnecessary. The first range uses the
equivalent substitution b/a=(1+v)/(3+5v+x), t=3(1+v)/(3+3v+x+y).
-/

namespace FourCycles.Jacobi.Inner

open Packing

inductive Region where
  | small | middle | large

structure Chart (α : Type) where
  z : α
  v : α
  b : α
  a : α
  D : α
  J : α
  R : α
  d : α
  W : α
  A : α
  B : α
  L : α

structure Values (α : Type) where
  K : α
  Y : α
  N : α
  c₀ : α
  c₁ : α
  c₂ : α

namespace Packed

abbrev P := Poly 4

def chart (r : Region) (z x y v : P) : Chart P :=
  let n := 1+z
  let V := 1+v
  match r with
  | .small =>
    let b := V
    let a := 3*V+2*v+x
    let t := 3*V
    let T := t+x+y
    ⟨z,v,b,a,2*a*T,2*z*T*(a-b),2*z*t*v,z*a*(T-t),T,5*n*a*(a-b)-z*b*(3*a-b),5*n*a*(3*a-b),0⟩
  | .middle =>
    let b := 4*V+3*(3*V+2*v)*x
    let a := 4*(3*V+2*v)*(1+x)
    let T := 1+y
    ⟨z,v,b,a,2*a*T*V,2*z*T*V*(a-b),2*z*b*v,z*a*V*y,3*T*V,15*n-4*z,60*n,0⟩
  | .large =>
    let b := 3+4*x
    let a := 4*(1+x)
    let T := 1+y
    ⟨z,v,b,a,2*a*T*V,2*z*T*V*(a-b),2*z*b*v,z*a*V*y,3*T*V,1,4,4*b-3*a⟩

def values (t : Chart P) : Values P :=
  let a := t.a
  let b := t.b
  let D := t.D
  let J := t.J
  let R := t.R
  let d := t.d
  let A := t.A
  let B := t.B
  let n := 1+t.z
  let h := n*D+J+d+R
  let e := h-2*J
  let p := 2*h+3*D
  let U := a-b
  let C := D*b*n
  let G := D*n*(b*(t.W+1-3*t.v)+2*t.v*a)
  let O := 4*C+(h-D)*b
  let H := O-D*n*a
  let Hp := -C*O-(O-4*C)*D*b*t.z+(D*n*a)^2
  let g := G+H
  let L := D*n*t.L
  let K := A*g*n*(a*n*D+b*d)*D-5*B*d*C*b*h
  let Y := n*(h*(b*U*(2*h-2*J+D)+b^2*e)-e*R*a^2)
  let N := B*C*((h-D)*(h+4*D)*h*U^2-25*d*e*a^2*h)+5*A*Y*D*g
  let M := 5*A*Y*D
  let F₀ := 5*B*(4*G^2-H*G-2*H^2-3*Hp-3*(2*G*C-2*C^2+L*(G-4*C)))+(B-3*A)*g^2
  let F₁ := 5*B*(8*g-9*H-6*C-3*L)+2*(B-3*A)*g
  let F₂ := 21*B-3*A
  let X := 3*p^2*(B+3*A)^2*C*h*U^2
  ⟨K,Y,N,4*N*F₀-X*g^2,4*(N*F₁+M*F₀)-2*X*g,4*(N*F₂+M*F₁)-X⟩

def row (r : Region) := values (chart r (.var 0) (.var 1) (.var 2) (.var 3))

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

theorem K (r : Region) : Poly.Test 66 ((row r).K-1) := by
  cases r <;> decide +kernel

theorem Y (r : Region) : Poly.Test 49 ((row r).Y-1) := by
  cases r <;> decide +kernel

theorem N (r : Region) : Poly.Test 85 ((row r).N-1) := by
  cases r <;> decide +kernel

theorem c₀ (r : Region) : Poly.Test 150 ((row r).c₀-Poly.var 0) := by
  cases r <;> decide +kernel

theorem c₁ (r : Region) : Poly.Test 136 ((row r).c₁-1) := by
  cases r <;> decide +kernel

theorem c₂ (r : Region) : Poly.Test 110 ((row r).c₂-1) := by
  cases r <;> decide +kernel

end Packed
end FourCycles.Jacobi.Inner
