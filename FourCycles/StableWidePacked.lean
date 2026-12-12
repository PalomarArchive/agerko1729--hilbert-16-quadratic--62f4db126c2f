module

public import FourCycles.StableRange

@[expose] public section

/-! # Work comparison certificates for widely separated abscissas

The same variable weight works on both sides of index two. Each
certificate is evaluated by the kernel via Kronecker substitution.
-/

namespace FourCycles.One.Stable.Wide
open FourCycles.Packing Poly
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def ln (M D a A l C e s S : Poly 5) :=
  let h := M+D
  let v := C-l
  let bn := (M+2*D)*(3*M+D)
  let bd := 2*(M-D)*(2*M+D)
  let U := M*A*C*S+h*((a-e)*C*S-l*A*S+s*A*C)
  let V := (2*A*C*S+(2*a-e)*C*S-2*l*A*S+s*A*C)*U+
    h*((a*(A+a)-e*(A+e))*(C*S)^2-l*(C-l)*(A*S)^2+s*(S-s)*(A*C)^2)
  let R := h*((A+e)*(S-s)*M*(M-D)+(e*S-s*A-2*e*s)*2*M*D+e*s*(M-D)*D)
  let Q := h*((a+A)*M*D*v+((a+A)*l-a*v)*M*(M+2*D)+a*l*D*(M+2*D))
  ((2*h*bd*(M+2*D)+4*h*D*bn)*S+100*bd*s*D*(M+2*D))*U*(A*C)^2*S*M*(M-D) -
    (bd*R*(M+2*D)*C+2*bn*Q*(M-D)*S)*V

def rn (M D a A l C e s S : Poly 5) :=
  let h := M+D
  let U := D*A*C*S+h*((a-e)*C*S-l*A*S-s*A*C)
  let V := (A*C*S+(2*a-e)*C*S-2*l*A*S-s*A*C)*U+
    h*((a*(A+a)-e*(A+e))*(C*S)^2-l*(C-l)*(A*S)^2+s*(S-s)*(A*C)^2)
  let R := h*(e*(S-s)*M*(M-D)+((A+e)*(S-s)-e*s)*2*M*D+(A+e)*s*(M-D)*D)
  R*V-(h*S+s*(M-D))*2*U*A^2*C*S*M*D

def upper (M D E t i b d : Poly 5) :=
  let l := 2*t
  let v := 5*(1+t)
  let C := l+v
  let a := D*l*i
  let A := (E*v-D*l)*(1+i)
  ln M D a A l C (a+b*A) (d*l) (1000*v*(1+d))

def lower (M D E t i b d : Poly 5) :=
  let a := t*(1+b)
  let A := 23*(1+t)*(1+b)
  let l := D*t*i
  let C := (E*(23+24*t)+D*t)*(1+i)
  rn M D a A l C (t*b) d (23*(1+d))

def entry (hi lh : Bool) (j t i b d : Poly 5) :=
  let M := if hi then 14+15*j else 10+9*j
  let D := if hi then 7*(1+j) else 5*(1+j)
  let E := if hi then M else 2*D
  if lh then (1+10*b)*upper M D E t i b d-b^2
  else lower M D E t i b d-d

theorem checked (hi lh : Bool) : Test 160 (entry hi lh (var 0) (var 1) (var 2) (var 3) (var 4)) := by
  cases hi <;> cases lh <;> decide +kernel

noncomputable section

def lnR (M D a A l C e s S : ℝ) :=
  let h := M+D
  let v := C-l
  let bn := (M+2*D)*(3*M+D)
  let bd := 2*(M-D)*(2*M+D)
  let U := M*A*C*S+h*((a-e)*C*S-l*A*S+s*A*C)
  let V := (2*A*C*S+(2*a-e)*C*S-2*l*A*S+s*A*C)*U+
    h*((a*(A+a)-e*(A+e))*(C*S)^2-l*(C-l)*(A*S)^2+s*(S-s)*(A*C)^2)
  let R := h*((A+e)*(S-s)*M*(M-D)+(e*S-s*A-2*e*s)*2*M*D+e*s*(M-D)*D)
  let Q := h*((a+A)*M*D*v+((a+A)*l-a*v)*M*(M+2*D)+a*l*D*(M+2*D))
  ((2*h*bd*(M+2*D)+4*h*D*bn)*S+100*bd*s*D*(M+2*D))*U*(A*C)^2*S*M*(M-D) -
    (bd*R*(M+2*D)*C+2*bn*Q*(M-D)*S)*V

def rnR (M D a A l C e s S : ℝ) :=
  let h := M+D
  let U := D*A*C*S+h*((a-e)*C*S-l*A*S-s*A*C)
  let V := (A*C*S+(2*a-e)*C*S-2*l*A*S-s*A*C)*U+
    h*((a*(A+a)-e*(A+e))*(C*S)^2-l*(C-l)*(A*S)^2+s*(S-s)*(A*C)^2)
  let R := h*(e*(S-s)*M*(M-D)+((A+e)*(S-s)-e*s)*2*M*D+(A+e)*s*(M-D)*D)
  R*V-(h*S+s*(M-D))*2*U*A^2*C*S*M*D

def upperR (M D E t i b d : ℝ) :=
  let l := 2*t
  let v := 5*(1+t)
  let C := l+v
  let a := D*l*i
  let A := (E*v-D*l)*(1+i)
  lnR M D a A l C (a+b*A) (d*l) (1000*v*(1+d))

def lowerR (M D E t i b d : ℝ) :=
  let a := t*(1+b)
  let A := 23*(1+t)*(1+b)
  let l := D*t*i
  let C := (E*(23+24*t)+D*t)*(1+i)
  rnR M D a A l C (t*b) d (23*(1+d))

def entryR (hi lh : Bool) (j t i b d : ℝ) :=
  let M := if hi then 14+15*j else 10+9*j
  let D := if hi then 7*(1+j) else 5*(1+j)
  let E := if hi then M else 2*D
  if lh then (1+10*b)*upperR M D E t i b d-b^2
  else lowerR M D E t i b d-d

theorem positive (hi lh : Bool) {j t i b d : ℝ}
    (hj : 0 ≤ j) (ht : 0 ≤ t) (hi' : 0 ≤ i) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    0 ≤ entryR hi lh j t i b d := by
  let x := ![j,t,i,b,d]
  have hv := sound (checked hi lh) (x := x)
    (by intro k;fin_cases k <;> simp [x,hj,ht,hi',hb,hd])
  cases hi <;> cases lh <;>
    simpa [entry,upper,lower,ln,rn,entryR,upperR,lowerR,lnR,rnR,x] using hv

end
end FourCycles.One.Stable.Wide
