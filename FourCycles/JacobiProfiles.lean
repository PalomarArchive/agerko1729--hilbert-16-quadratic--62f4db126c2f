module

public import FourCycles.JacobiPacked
public import FourCycles.JacobiBump

@[expose] public section

/-!
# Exterior tangent and logarithmic derivative inequalities

Kernel-checked polynomial certificates from JacobiPacked are applied
to the two actual open parameter charts and all three exterior
profiles.
-/

noncomputable section
namespace FourCycles.Jacobi
namespace Profiles

open Packing Set Filter
open scoped Topology

def chart (side : Side) (t s r : ℝ) : Data ℝ :=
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

def triple (d : Data ℝ) (i : Form) : Triple ℝ :=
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

def values (d : Data ℝ) (h : Triple ℝ) : Values ℝ :=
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



namespace Packed

variable (x : Fin 3 → ℝ)

def realData (d : Data P) : Data ℝ :=
  ⟨Packing.Poly.eval x d.D,Packing.Poly.eval x d.H,Packing.Poly.eval x d.P,Packing.Poly.eval x d.R,Packing.Poly.eval x d.J,
    Packing.Poly.eval x d.M,Packing.Poly.eval x d.X,Packing.Poly.eval x d.x,Packing.Poly.eval x d.C,Packing.Poly.eval x d.k⟩

def realTriple (d : Triple P) : Triple ℝ :=
  ⟨Packing.Poly.eval x d.Q,Packing.Poly.eval x d.dQ,Packing.Poly.eval x d.ddQ,Packing.Poly.eval x d.e⟩

def realValues (d : Values P) : Values ℝ :=
  ⟨Packing.Poly.eval x d.Q,Packing.Poly.eval x d.A,Packing.Poly.eval x d.L,Packing.Poly.eval x d.E,Packing.Poly.eval x d.F,
    Packing.Poly.eval x d.T⟩

theorem eval_chart (s : Side) (u v w : P) :
    realData x (chart s u v w) = Profiles.chart s (Packing.Poly.eval x u) (Packing.Poly.eval x v) (Packing.Poly.eval x w) := by
  cases s <;> simp [realData,chart,Profiles.chart]

theorem eval_triple (d : Data P) (i : Form) :
    realTriple x (triple d i) = Profiles.triple (realData x d) i := by
  cases i <;> simp [realTriple,realData,triple,Profiles.triple]

set_option maxHeartbeats 1500000 in
theorem eval_values (d : Data P) (h : Triple P) :
    realValues x (values d h) = Profiles.values (realData x d) (realTriple x h) := by
  simp only [realValues,realData,realTriple,values,Profiles.values,
    Packing.Poly.eval_mul,Packing.Poly.eval_add,Packing.Poly.eval_sub,Packing.Poly.eval_pow,Packing.Poly.eval_ofNat]

theorem eval_row (s : Side) (i : Form) :
    let d := Profiles.chart s (x 0) (x 1) (x 2)
    realValues x (row s i) = Profiles.values d (Profiles.triple d i) := by
  simp only [row,eval_values,eval_triple,eval_chart,Packing.Poly.eval_var]

end Packed

structure Tests (e : Values ℝ) : Prop where
  Q : 0 < e.Q
  A : 0 < e.A
  E : 0 < e.E
  F : 0 < e.F
  T : 0 < e.T

theorem positive (s : Side) (i : Form) {t u r : ℝ} (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) :
    let d := chart s t u r
    Tests (values d (triple d i)) := by
  let x : Fin 3 → ℝ := ![t,u,r]
  have hx : ∀ i, 0 ≤ x i := by intro i; fin_cases i <;> simp [x,ht.le,hu.le,hr.le]
  have he := Packed.eval_row x s i
  change _ = values (chart s t u r) (triple (chart s t u r) i) at he
  dsimp only
  rw [← he]
  have h₀ : 0 < x 0 := ht
  have h₂ : 0 < x 2 := hr
  constructor
  · have h := Packing.Poly.sound (Packed.Q s i) hx
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_var] at h
    exact lt_of_lt_of_le (h₀) (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.A s i) hx
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_var] at h
    exact lt_of_lt_of_le (h₀) (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.E s i) hx
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_var] at h
    exact lt_of_lt_of_le (h₀) (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.F s i) hx
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_pow,Packing.Poly.eval_var] at h
    exact lt_of_lt_of_le (pow_pos h₀ 2) (sub_nonneg.mp h)
  · have h := Packing.Poly.sound (Packed.T s i) hx
    rw [Packing.Poly.eval_sub,Packing.Poly.eval_mul,Packing.Poly.eval_pow,Packing.Poly.eval_pow,Packing.Poly.eval_var,Packing.Poly.eval_var] at h
    exact lt_of_lt_of_le (mul_pos (pow_pos h₀ 3) (pow_pos h₂ 2)) (sub_nonneg.mp h)
end Profiles

namespace Profiles

namespace Data

variable (d : Data ℝ)

def w := d.x/d.X
def j := d.J/d.R
def m := d.M/d.R
def n := d.M*d.X-d.J*d.x
def U := d.X-d.x
def e := d.H*d.R-2*d.J
def Y := (d.P*d.R-2*d.M)*d.X-d.e*d.x
def Z := d.P^2*d.X^3*d.R^2
def G := (25-d.P^2)*d.X^3*d.R^2+100*d.U^2*d.e*((d.D*d.R-2*d.J)*d.X+d.J*d.x)
def ref := gamma d.P - (1-d.w)^2*(d.H-2*d.j)*(d.D-2*d.j+d.j*d.w)/d.P^2
def Y₀ := d.w*(d.m-d.j*d.w)*(d.P-2*d.m-(d.H-2*d.j)*d.w)/d.P^2

def b := d.x*d.n
def db := d.n-d.J*d.x
def g := (d.X+2*d.x)*d.n+d.D*d.R*d.X*d.x
def dg := 2*d.n-(d.X+2*d.x)*d.J+d.D*d.R*d.X
def V (h : Triple ℝ) := d.g+(2*d.x+h.e*d.U)*d.n
def dV (h : Triple ℝ) := d.dg+(2-h.e)*d.n-(2*d.x+h.e*d.U)*d.J
def A (h : Triple ℝ) := d.V h*h.Q-d.U*d.b*h.dQ
def dA (h : Triple ℝ) := d.dV h*h.Q+d.V h*h.dQ+d.b*h.dQ-d.U*d.db*h.dQ-d.U*d.b*h.ddQ
def B (h : Triple ℝ) := d.b*h.Q
def dB (h : Triple ℝ) := d.db*h.Q+d.b*h.dQ
def L (h : Triple ℝ) := (5*d.g*h.Q-d.A h)*d.A h-5*d.U*(d.B h*d.dA h-d.dB h*d.A h)
def rate (h : Triple ℝ) := d.A h/(5*d.B h)
def shape (h : Triple ℝ) := d.L h/(5*d.B h*d.A h)

structure Valid : Prop where
  P : 0 < d.P
  R : 0 < d.R
  x : 0 < d.x
  X : d.x < d.X
  N : 0 < d.n

variable {d} (hv : d.Valid)
include hv

theorem ref_eq : 6/25-d.ref = d.G/(100*d.Z) := by
  have hp := hv.P
  have hr := hv.R
  have hx := hv.x.trans hv.X
  unfold ref gamma G U e Z w j
  field_simp
  ring

theorem Y₀_eq : d.Y₀ = d.b*d.Y/d.Z := by
  have hp := hv.P
  have hr := hv.R
  have hx := hv.x.trans hv.X
  unfold Y₀ Y b n e Z w m j
  field_simp

/-- The five polynomial signs imply the strict logarithmic
rate and tangent tests of (14.12). -/
theorem tests {h : Triple ℝ} (he : Tests (values d h)) :
    0 < d.rate h ∧ d.w*d.rate h < 2 ∧ d.rate h < 2*d.shape h ∧
      0 < 3*(6/25-d.ref)*d.shape h+d.rate h*(d.Y₀*d.shape h-3/25) := by
  have hQ : 0 < h.Q := he.Q
  have hA : 0 < d.A h := he.A
  have hE : 0 < 10*d.X*d.n*h.Q-d.A h := he.E
  have hF : 0 < 2*d.L h-(d.A h)^2 := he.F
  have hT : 0 < (3*d.G*h.Q+20*d.A h*d.Y)*d.L h-12*h.Q*d.Z*(d.A h)^2 := he.T
  have hx := hv.x
  have hX := hx.trans hv.X
  have hn := hv.N
  have hp := hv.P
  have hr := hv.R
  have hZ : 0 < d.Z := by unfold Z; positivity
  have hb : 0 < d.b := mul_pos hx hn
  have hB : 0 < d.B h := mul_pos hb hQ
  refine ⟨div_pos hA (by positivity),?_,?_,?_⟩
  · unfold w rate B b
    field_simp
    linarith only [hE]
  · unfold rate shape
    field_simp
    linarith only [hF]
  · rw [ref_eq hv,Y₀_eq hv]
    unfold rate shape B
    field_simp
    linarith only [hT]

theorem profile {h : Triple ℝ} (he : Tests (values d h)) {l Y : ℝ}
    (hl : d.ref < 31/128) (ho : l < d.ref) (hy : 0 < Y)
    (hpert : d.Y₀-Y ≤ d.w*(d.ref-l)*(1+(25/6)^2*(d.ref-l))) :
    ProfileBounds l d.ref d.w Y d.Y₀ (d.rate h) (d.shape h) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tests hv he
  exact ⟨hl,ho,div_pos hv.x (hv.x.trans hv.X),hy,hpert,h₁,h₂,h₃,h₄⟩

end Data

end Profiles

namespace Profiles

open Set

variable {t u r : ℝ}

theorem valid (s : Side) (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) : (chart s t u r).Valid := by
  cases s <;> constructor <;> simp only [chart,Data.n]
  all_goals first | positivity | (rw [←sub_pos]; ring_nf; positivity)

/-- Inverse of the open-interval parametrization. -/
private theorem interval {x a b : ℝ} (h₁ : a < x) (h₂ : x < b) :
    ∃ u : ℝ, 0 < u ∧ (a+b*u)/(1+u) = x := by
  have hs := sub_pos.mpr h₂
  have hn := sub_pos.mpr h₁
  refine ⟨(x-a)/(b-x),div_pos hn hs,?_⟩
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

/-- Both charts are covered by the strictly positive parameters in
the coefficient certificate. -/
theorem lower {D j w : ℝ} (hD : 0 < D) (hj : j ∈ Ioo (0:ℝ) (2*D/5))
    (hw : w ∈ Ioo (0:ℝ) (2*(j+1)/(2*D+5+2*j))) :
    ∃ u r : ℝ, 0 < u ∧ 0 < r ∧ (chart .lower D u r).j = j ∧ (chart .lower D u r).w = w := by
  obtain ⟨u,hu,hi⟩ := interval hj.1 hj.2
  obtain ⟨r,hr,hk⟩ := interval hw.1 hw.2
  have he : (chart .lower D u r).j = j := by
    simp only [Data.j,chart]
    field_simp at hi ⊢
    linarith only [hi]
  refine ⟨u,r,hu,hr,he,?_⟩
  rw [←he] at hk
  simp only [Data.j,Data.w,chart] at hk ⊢
  field_simp at hk ⊢
  linear_combination hk

theorem upper {a b w : ℝ} (ha : 2 < a) (hb : b ∈ Ioo ((2*a-1)/(a+4)) ((2*a-1)/5))
    (hw : w ∈ Ioo (0:ℝ) (b/(a+1+b))) :
    ∃ u r : ℝ, 0 < u ∧ 0 < r ∧ (chart .upper (a-2) u r).m = b ∧ (chart .upper (a-2) u r).w = w := by
  have hp : 0 < a := by linarith
  have hn : 0 < 2*a-1 := by linarith
  have hk : 0 < b := (div_pos hn (by linarith)).trans hb.1
  obtain ⟨u,hu,hi⟩ := interval hb.1 hb.2
  obtain ⟨r,hr,hj⟩ := interval hw.1 hw.2
  have he : (chart .upper (a-2) u r).m = b := by
    simp only [Data.m,chart,sub_add_cancel]
    field_simp at hi ⊢
    linear_combination hi
  refine ⟨u,r,hu,hr,he,?_⟩
  rw [←he] at hj
  simp only [Data.m,Data.w,chart,sub_add_cancel] at hj ⊢
  field_simp at hj ⊢
  linear_combination hj

end Profiles

end FourCycles.Jacobi
