module

public import FourCycles.PackedPolynomial

@[expose] public section

/-!
# Six upper charts for the Jacobi discriminant

These polynomial certificates replace the interval subdivision in
the proof of Lemma 14.6 for the endpoint criterion. They cover the
wider sector 3P/22 < m. The cut depends linearly on the displacement
from the section. The two extra gain estimates handle points close
to the common angular boundary.
-/

namespace FourCycles.Jacobi.Sector

open Packing

inductive Region where
  | capped | far | small | smallPlus | large | largePlus

structure Triple (α : Type) where
  m : α
  b : α
  e : α
  u : α

structure Data (α : Type) where
  n : α
  b : α
  e : α
  u : α
  r : α
  d : α
  t : α
  y : α
  h : α
  D : α
  p : α
  z : α
  v : α
  H : α
  Hp : α

structure Trial (α : Type) where
  B : α
  G : α
  T : α
  c : α
  C : α

structure Score (α : Type) where
  K : α
  J : α
  M : α
  W : α
  F₀ : α
  F₁ : α
  F₂ : α
  L : α
  R : α

structure Values (α : Type) where
  K : α
  J : α
  c₀ : α
  c₁ : α
  c₂ : α
  R : α

namespace Packed
abbrev P := Poly 3

def sectionTriple (i : Region) (x y z : P) : Triple P :=
  let n := 6*(1+x)
  let b := match i with
    | .capped => 2+6*x
    | .far => 4+6*x
    | .small | .smallPlus => 2+3*x
    | .large | .largePlus => 3+6*x
  let e := match i with
    | .capped => y*(14*b)
    | .far => 11*n+y*(14*n)
    | .small => (4*n-6*b)+y*(14*b)
    | .smallPlus => y*(4*n-6*b)
    | .large => 3*(n-b)+y*(14*b)
    | .largePlus => y*(3*(n-b))
  let b := 12*(1+y)*b
  let a := 3*(1+y)*n
  let u := match i with
    | .far => 75*a
    | _ => 10*e
  let m := 15*(1+z)
  ⟨m*2*a,m*b,m*e,u+z*(16*e+16*a)⟩

def data (s : Triple P) : Data P :=
  let n := 2*s.m
  let b := s.b
  let e := s.e
  let u := s.u
  let r := n-b
  let d := s.m+e-u
  let t := b+e-s.m
  let y := b+u
  let h := 3*s.m+b+e
  let D := h+r
  let p := 5*b+2*e
  let z := n+u
  let v := 3*u-2*e
  let H := (4*y+D)*u-y*z
  let Hp := -(4*y+D)*y*u^2-D*z*u^2+(y*z)^2
  ⟨n,b,e,u,r,d,t,y,h,D,p,z,v,H,Hp⟩

def trial (i : Region) (s : Data P) : Trial P :=
  let B := 3*s.n
  let G := (5*s.y+s.D)*s.u*s.v+2*s.e*s.z*s.y
  match i with
  | .capped => ⟨B,6*s.h*s.u*s.n,s.n,0,1⟩
  | .far => ⟨B,(4*s.y*s.u+s.H)*s.n,s.n,0,1⟩
  | .small => ⟨B,G,s.v,0,1⟩
  | .smallPlus => ⟨B,G,s.v,2*s.n-3*s.b-6*s.e,9⟩
  | .large => ⟨B+2*s.v,G,s.v,0,1⟩
  | .largePlus => ⟨B+2*s.v,G,s.v,s.r-4*s.e,8⟩

def gain (i : Region) (s : Data P) (t : Trial P) : P :=
  match i with
  | .smallPlus => 3*(s.h-s.r)*(s.h-3*s.r)*s.b*s.n^2*t.C-
    4*s.h^2*(s.b*(s.h-s.n)+s.u^2)*(s.t*t.C+t.c)
  | .largePlus => (3*(s.h-s.r)*(s.h-3*s.r)*s.n^2*4-4*s.h^2*(s.h-s.n)*(4*s.t+t.c))*s.n
  | _ => 0

def score (i : Region) (s : Data P) (t : Trial P) : Score P :=
  let K := s.n*t.G*(s.h*s.u+s.b*s.n)-5*t.B*s.h*s.u*t.T*s.u*s.d
  let W := t.C*t.B*s.p^2*s.n^2*s.h*s.u*t.T*s.u
  let J := t.C*t.B*s.h*s.u*t.T*s.u*(s.D*(s.h-4*s.r)*s.n^2-25*s.t*s.z^2*s.d)+
    5*t.C*s.n*t.G*s.u^2*s.h*((3*s.b+2*s.e)*s.n+s.t*s.u)+5*t.c*s.z^2*K
  let M := 5*t.C*s.n*t.G*s.u^2*s.h*s.n*(s.h-s.r)
  let F₂ := (7*t.B-s.n)*t.G^2
  let F₁ := 2*F₂-5*t.B*(2*s.y*s.u+3*s.H)*t.G*t.T
  let F₀ := F₁-F₂+5*t.B*t.T^2*(s.H^2+2*s.H*s.y*s.u+2*(s.y*s.u)^2-s.Hp)
  let L := (t.B+3*s.n)^2*W*t.G^2
  ⟨K,J,M,W,F₀,F₁,F₂,L,gain i s t⟩

def values (t : Trial P) (v : Score P) : Values P :=
  ⟨v.K,v.J,4*t.B*v.J*v.F₀-v.L,4*t.B*(v.J*v.F₁+v.M*v.F₀)-2*v.L,
    4*t.B*(v.J*v.F₂+v.M*v.F₁)-v.L,v.R⟩

def witness (i : Region) (y : P) : P :=
  match i with
  | .smallPlus | .largePlus | .capped => y^4
  | _ => 1

def row (i : Region) :=
  let s := data (sectionTriple i (.var 0) (.var 1) (.var 2))
  let t := trial i s
  values t (score i s t)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

theorem K (i : Region) : Poly.Test 120 ((row i).K-witness i (.var 1)) := by
  cases i <;> decide +kernel

theorem J (i : Region) : Poly.Test 169 ((row i).J-witness i (.var 1)) := by
  cases i <;> decide +kernel

theorem c₀ (i : Region) : Poly.Test 348 ((row i).c₀-witness i (.var 1)) := by
  cases i <;> decide +kernel

theorem c₁ (i : Region) : Poly.Test 348 ((row i).c₁-witness i (.var 1)) := by
  cases i <;> decide +kernel

theorem c₂ (i : Region) : Poly.Test 348 ((row i).c₂-witness i (.var 1)) := by
  cases i <;> decide +kernel

theorem R (i : Region) : Poly.Test 109 ((row i).R) := by
  cases i <;> decide +kernel

end Packed
end FourCycles.Jacobi.Sector
