module

public import FourCycles.LeftBatch

@[expose] public section

/-!
# Kernel-checked right-wing curvature inequalities (§7.2)

The two tests are the endpoint and the middle Bernstein
coefficient in the interpolation parameter. The arithmetic
circuit clears separate denominators for m, A, B, C, and x.
-/

namespace FourCycles.Source.Right
open Packing
noncomputable section

structure Jet where
  Z : ℝ
  Z₁ : ℝ
  J : ℝ
  J₁ : ℝ

def jet (M N a u b w c d X V : ℝ) : Jet :=
  let F := (b*d+c*w+3*w*d)*u-a*w*d
  let G := 2*a*w*d+(b*c+b*d+c*w)*u
  let H := a*b*c+3*a*b*d+3*a*c*w+b*c*u
  let Z := F*X^3-2*G*V*X^2+H*V^2*X-2*a*b*c*V^3
  let Z₁ := 3*F*X^2-4*G*V*X+H*V^2
  let f := N*u^2
  let g := 2*a*u*(M+N)
  let h := a*(a*M+(M+3*N)*u)
  let J := f*X^3+g*V*X^2+h*V^2*X+2*a^2*M*V^3
  let J₁ := 3*f*X^2+2*g*V*X+h*V^2
  ⟨Z,Z₁,J,J₁⟩

structure Cluster where
  Y : ℝ
  H : ℝ
  P : ℝ
  Q : ℝ

def cluster (M N a u b w c d X V : ℝ) (j : Jet) : Cluster :=
  let Z := j.Z
  let Z₁ := j.Z₁
  let J := j.J
  let J₁ := j.J₁
  let L := u*X-a*V
  let W := X+V
  let Y := w*d*L*W^3-u*X^2*(w*X-b*V)*(d*X-c*V)
  let H₁ := X^2*(N*u*X+M*a*V)
  let P := (3*M+4*N)*L*W*Z+(M+N)*X*L*W*Z₁-(M+N)*X*(3*u*W+5*L)*Z
  let Q := (3*M+4*N)*L*W*J+(M+N)*X*L*W*J₁-(M+N)*X*(5*u*W+3*L)*J
  ⟨Y,H₁,P,Q⟩

def sign (mixed : Bool) (M N a u b w c d X V : ℝ) :=
  let j := jet M N a u b w c d X V
  let k := cluster M N a u b w c d X V j
  if mixed then k.Y*(k.P*j.J-j.Z*k.Q)+(k.Y*j.J-j.Z*k.H*u*V)*k.P
  else 5*(M+N)*u*V*X^2*j.Z^2+3*k.Y*k.P

def poly (mixed : Bool) (M N a u b w c d X V : Poly n) :=
  let F := (b*d+c*w+3*w*d)*u-a*w*d
  let G := 2*a*w*d+(b*c+b*d+c*w)*u
  let H := a*b*c+3*a*b*d+3*a*c*w+b*c*u
  let Z := F*X^3-2*G*V*X^2+H*V^2*X-2*a*b*c*V^3
  let Z₁ := 3*F*X^2-4*G*V*X+H*V^2
  let f := N*u^2
  let g := 2*a*u*(M+N)
  let h := a*(a*M+(M+3*N)*u)
  let J := f*X^3+g*V*X^2+h*V^2*X+2*a^2*M*V^3
  let J₁ := 3*f*X^2+2*g*V*X+h*V^2
  let L := u*X-a*V
  let W := X+V
  let Y := w*d*L*W^3-u*X^2*(w*X-b*V)*(d*X-c*V)
  let H₁ := X^2*(N*u*X+M*a*V)
  let P := (3*M+4*N)*L*W*Z+(M+N)*X*L*W*Z₁-(M+N)*X*(3*u*W+5*L)*Z
  let Q := (3*M+4*N)*L*W*J+(M+N)*X*L*W*J₁-(M+N)*X*(5*u*W+3*L)*J
  if mixed then Y*(P*J-Z*Q)+(Y*J-Z*H₁*u*V)*P else 5*(M+N)*u*V*X^2*Z^2+3*Y*P

theorem poly_eval (mixed : Bool) (M N a u b w c d X V : Poly n) (x : Fin n → ℝ) :
    Poly.eval x (poly mixed M N a u b w c d X V) =
      sign mixed (Poly.eval x M) (Poly.eval x N) (Poly.eval x a) (Poly.eval x u)
        (Poly.eval x b) (Poly.eval x w) (Poly.eval x c) (Poly.eval x d)
        (Poly.eval x X) (Poly.eval x V) := by
  simp only [poly,sign,cluster,jet,eval_ite,Poly.eval_add,Poly.eval_sub,Poly.eval_mul,
    Poly.eval_pow,Poly.eval_ofNat]

def mapped (small mixed : Bool) (t s h v : ℝ) :=
  let M := 2*t
  let N := 1+t
  let w := N*(3*N+M)*(1+s)
  let b := if small then M*(3*N+M)+2*N*(N+2*M)*s else 2*N*(N+2*M)+(N+2*M)*(3*N+M)*s
  let u := w*(1+h)
  let a := if small then b else 2*N*(1+s)*(N+2*M)
  let c := M*b+(N+2*M)*w
  let d := N*b-M*w
  let V := if small then 3*d+c else w
  let X := if small then 2*c+v*V else b+v*w
  sign mixed M N a u b w c d X V

def grid (small mixed : Bool) : Poly 4 :=
  let t := Poly.var 0
  let s := Poly.var 1
  let h := Poly.var 2
  let v := Poly.var 3
  let M := 2*t
  let N := 1+t
  let w := N*(3*N+M)*(1+s)
  let b := if small then M*(3*N+M)+2*N*(N+2*M)*s else 2*N*(N+2*M)+(N+2*M)*(3*N+M)*s
  let u := w*(1+h)
  let a := if small then b else 2*N*(1+s)*(N+2*M)
  let c := M*b+(N+2*M)*w
  let d := N*b-M*w
  let V := if small then 3*d+c else w
  let X := if small then 2*c+v*V else b+v*w
  poly mixed M N a u b w c d X V - (if small then 1 else h^2)

theorem grid_eval (small mixed : Bool) (x : Fin 4 → ℝ) :
    Poly.eval x (grid small mixed)=mapped small mixed (x 0) (x 1) (x 2) (x 3)-
      (if small then 1 else (x 2)^2) := by
  simp only [grid,mapped,eval_ite,poly_eval,Poly.eval_add,Poly.eval_sub,Poly.eval_mul,
    Poly.eval_pow,Poly.eval_ofNat,Poly.eval_one,Poly.eval_var]

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem check : ∀ i j : Bool, Poly.Test 223 (grid i j) := by decide +kernel

theorem mapped_pos (small mixed : Bool) {t s h v : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hh : 0 < h) (hv : 0 ≤ v) : 0 < mapped small mixed t s h v := by
  have he := Poly.sound (check small mixed) (vector_nonneg ht hs hh.le hv)
  rw [grid_eval] at he
  change 0 ≤ mapped small mixed t s h v-(if small then 1 else h^2) at he
  exact lt_of_lt_of_le (by split_ifs <;> positivity) (sub_nonneg.mp he)

end
end FourCycles.Source.Right
