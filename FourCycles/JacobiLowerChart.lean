module

public import FourCycles.JacobiLowerPacked
public import FourCycles.JacobiAscending

@[expose] public section

/-!
# From packed signs to the lower scalar test below reference

The numerator and denominator variables are homogeneous up to
the final product comparison. This lets the strict product
inequality imply positivity of the shape factor.
-/

noncomputable section
namespace FourCycles.Jacobi.Inner
open Packing Set

def chart (r : Region) (z x y v : ℝ) : Chart ℝ :=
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

def values (t : Chart ℝ) : Values ℝ :=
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

namespace Packed
variable (x : Fin 4 → ℝ)

def realChart (t : Chart P) : Chart ℝ :=
  ⟨Packing.Poly.eval x t.z,Packing.Poly.eval x t.v,Packing.Poly.eval x t.b,Packing.Poly.eval x t.a,
    Packing.Poly.eval x t.D,Packing.Poly.eval x t.J,Packing.Poly.eval x t.R,Packing.Poly.eval x t.d,Packing.Poly.eval x t.W,
    Packing.Poly.eval x t.A,Packing.Poly.eval x t.B,Packing.Poly.eval x t.L⟩

def realValues (t : Values P) : Values ℝ :=
  ⟨Packing.Poly.eval x t.K,Packing.Poly.eval x t.Y,Packing.Poly.eval x t.N,Packing.Poly.eval x t.c₀,
    Packing.Poly.eval x t.c₁,Packing.Poly.eval x t.c₂⟩

theorem eval_chart (s : Region) (z u v w : P) :
    realChart x (chart s z u v w) = Inner.chart s (Packing.Poly.eval x z) (Packing.Poly.eval x u) (Packing.Poly.eval x v) (Packing.Poly.eval x w) := by
  cases s <;> simp [realChart,chart,Inner.chart]

set_option maxHeartbeats 1500000 in
theorem eval_values (d : Chart P) : realValues x (values d) = Inner.values (realChart x d) := by
  simp only [realValues,realChart,values,Inner.values,Packing.Poly.eval_neg,Packing.Poly.eval_one,
    Packing.Poly.eval_mul,Packing.Poly.eval_add,Packing.Poly.eval_sub,Packing.Poly.eval_pow,Packing.Poly.eval_ofNat]

theorem eval_row (s : Region) :
    realValues x (row s) = Inner.values (Inner.chart s (x 0) (x 1) (x 2) (x 3)) := by
  simp only [row,eval_values,eval_chart,Packing.Poly.eval_var]

end Packed

structure Tests (e : Values ℝ) : Prop where
  K : 0 < e.K
  Y : 0 < e.Y
  N : 0 < e.N
  c₀ : 0 < e.c₀
  c₁ : 0 < e.c₁
  c₂ : 0 < e.c₂

theorem positive (s : Region) {z x y v : ℝ} (hz : 0 < z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    Tests (values (chart s z x y v)) := by
  let u : Fin 4 → ℝ := ![z,x,y,v]
  have hu : ∀ i, 0 ≤ u i := by intro i; fin_cases i <;> simp [u,hz.le,hx,hy,hv]
  have he := Packed.eval_row u s
  change _ = values (chart s z x y v) at he
  rw [←he]
  have h₀ : 0 < u 0 := hz
  constructor
  · have h := Packing.Poly.sound (Packed.K s) hu
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_one] at h
    exact lt_of_lt_of_le zero_lt_one (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.Y s) hu
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_one] at h
    exact lt_of_lt_of_le zero_lt_one (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.N s) hu
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_one] at h
    exact lt_of_lt_of_le zero_lt_one (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.c₀ s) hu
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_var] at h
    exact lt_of_lt_of_le h₀ (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.c₁ s) hu
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_one] at h
    exact lt_of_lt_of_le zero_lt_one (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.c₂ s) hu
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_one] at h
    exact lt_of_lt_of_le zero_lt_one (sub_nonneg.mp h)

namespace Chart
variable (t : Chart ℝ)

def n := 1+t.z
def h := t.n*t.D+t.J+t.d+t.R
def e := t.h-2*t.J
def p := 2*t.h+3*t.D
def U := t.a-t.b
def C := t.D*t.b*t.n
def G := t.D*t.n*(t.b*(t.W+1-3*t.v)+2*t.v*t.a)
def O := 4*t.C+(t.h-t.D)*t.b
def H := t.O-t.D*t.n*t.a
def Hp := -t.C*t.O-(t.O-4*t.C)*t.D*t.b*t.z+(t.D*t.n*t.a)^2
def g := t.G+t.H
def ell := t.D*t.n*t.L
def K := t.A*t.g*t.n*(t.a*t.n*t.D+t.b*t.d)*t.D-5*t.B*t.d*t.C*t.b*t.h
def Y := t.n*(t.h*(t.b*t.U*(2*t.h-2*t.J+t.D)+t.b^2*t.e)-t.e*t.R*t.a^2)
def N := t.B*t.C*((t.h-t.D)*(t.h+4*t.D)*t.h*t.U^2-25*t.d*t.e*t.a^2*t.h)+5*t.A*t.Y*t.D*t.g
def M := 5*t.A*t.Y*t.D
def F₀ := 5*t.B*(4*t.G^2-t.H*t.G-2*t.H^2-3*t.Hp-3*(2*t.G*t.C-2*t.C^2+t.ell*(t.G-4*t.C)))+(t.B-3*t.A)*t.g^2
def F₁ := 5*t.B*(8*t.g-9*t.H-6*t.C-3*t.ell)+2*(t.B-3*t.A)*t.g
def F₂ := 21*t.B-3*t.A
def X := 3*t.p^2*(t.B+3*t.A)^2*t.C*t.h*t.U^2

def F (u : ℝ) := 5*t.B*(4*(u-t.H)^2-t.H*(u-t.H)-2*t.H^2-3*t.Hp-
  3*(2*(u-t.H)*t.C-2*t.C^2+t.ell*(u-t.H-4*t.C)))+(t.B-3*t.A)*u^2
def α := t.A/t.B
def scale := 25*t.B*t.C*t.h*t.U^2*t.p^2

structure Bounds : Prop where
  a : 0 < t.a
  b : 0 < t.b
  D : 0 < t.D
  U : 0 < t.U
  A : 0 < t.A
  lt : t.A < t.B
  z : 0 < t.z
  H : 0 < t.h
  signs : Tests (values t)

theorem cubic (x : ℝ) :
    4*(t.N+t.M*x)*t.F (t.g+x)-t.X*(t.g+x)^2 =
    (values t).c₀+(values t).c₁*x+(values t).c₂*x^2+4*t.M*t.F₂*x^3 := by
  have he : t.F (t.g+x) = t.F₀+t.F₁*x+t.F₂*x^2 := by
    unfold F F₀ F₁ F₂ g
    ring
  rw [he]
  change _ = (4*t.N*t.F₀-t.X*t.g^2)+(4*(t.N*t.F₁+t.M*t.F₀)-2*t.X*t.g)*x+
    (4*(t.N*t.F₂+t.M*t.F₁)-t.X)*x^2+4*t.M*t.F₂*x^3
  ring

namespace Bounds
variable {t} (r : t.Bounds)
include r

theorem B : 0 < t.B := r.A.trans r.lt
theorem α : t.α ∈ Ioo 0 1 := ⟨div_pos r.A r.B,(div_lt_one r.B).mpr r.lt⟩
theorem n : 0 < t.n := add_pos zero_lt_one r.z
theorem C : 0 < t.C := mul_pos (mul_pos r.D r.b) r.n
theorem p : 0 < t.p := add_pos (mul_pos (by norm_num) r.H) (mul_pos (by norm_num) r.D)
theorem Y : 0 < t.Y := r.signs.Y
theorem K : 0 < t.K := r.signs.K
theorem N : 0 < t.N := r.signs.N
theorem M : 0 < t.M := mul_pos (mul_pos (mul_pos (by norm_num) r.A) r.Y) r.D
theorem F₂ : 0 < t.F₂ := by unfold Chart.F₂; linarith only [r.lt,r.A]
theorem scale : 0 < t.scale :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) r.B) r.C) r.H) (sq_pos_of_pos r.U)) (sq_pos_of_pos r.p)

theorem X : 0 ≤ t.X := by
  have hc := r.C
  have hh := r.H
  unfold Chart.X
  positivity

theorem product {u : ℝ} (hu : t.g ≤ u) :
    t.X*u^2 < 4*(t.N+t.M*(u-t.g))*t.F u := by
  have hv := sub_nonneg.mpr hu
  have he := t.cubic (u-t.g)
  rw [add_sub_cancel] at he
  have h₀ := r.signs.c₀
  have h₁ := r.signs.c₁
  have h₂ := r.signs.c₂
  have hm := r.M
  have hf := r.F₂
  rw [←sub_pos,he]
  positivity

theorem complete {u cost shape : ℝ} (hp : 0 < u) (hu : t.g ≤ u)
    (hc : t.N+t.M*(u-t.g) < t.scale*cost)
    (hs : t.F u ≤ 3*t.B*u^2*shape) :
    0 < shape ∧ (1+3*t.α)^2/100 < cost*shape := by
  have hv := add_pos_of_pos_of_nonneg r.N (mul_nonneg r.M.le (sub_nonneg.mpr hu))
  have hh := r.product hu
  have hs' := pos_of_mul_pos_right ((mul_nonneg r.X (sq_nonneg u)).trans_lt hh)
    (mul_nonneg (by norm_num) hv.le)
  have hb := r.B
  have hr : 0 < 3*t.B*u^2 := by positivity
  refine ⟨pos_of_mul_pos_right (hs'.trans_le hs) hr.le,?_⟩
  have hz := mul_lt_mul hc hs hs' (hv.trans hc).le
  have he : t.X*u^2 = 4*t.scale*(3*t.B*u^2)*((1+3*t.α)^2/100) := by
    unfold Chart.X Chart.scale Chart.α
    field_simp
    ring
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) r.scale) hr).le
  rw [he] at hh
  linarith only [hh,hz]

end Bounds

end Chart

end FourCycles.Jacobi.Inner
