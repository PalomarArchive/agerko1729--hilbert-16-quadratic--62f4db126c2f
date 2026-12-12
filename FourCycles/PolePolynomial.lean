module

public import FourCycles.PoleOuter
public import FourCycles.PackedPolynomial

@[expose] public section

/-!
# Homogeneous curvature tests for the exterior poles

The three coordinates have a common denominator X.
The two derivative entries include additional powers of
the distance from the pole. This clears all denominators
before testing the curvature at a shifted reference level.
-/

namespace FourCycles.PoleBasis.Projected

open Set

inductive Form where
  | smooth | simple | triple
  deriving DecidableEq

structure Row (α : Type) where
  den : α
  f : α
  origin : α
  v : α
  u : α

structure Point (α : Type) where
  X : α
  A : α
  B : α
  Z : α

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Pow α ℕ] [∀ n : ℕ, OfNat α n]

def jet (i : Form) (x : Point α) : Row α :=
  let X := x.X
  let A := x.A
  let B := x.B
  let Z := x.Z
  let Y := X+Z
  let R := B-Z
  match i with
  | .smooth =>
    ⟨X^3,Y^2*(A-B-Z),B*X^2*(A-B),
      R*Y*(2*A-2*B-X-3*Z),2*R^2*(A-B-2*X-3*Z)⟩
  | .simple =>
    ⟨X*R,Y^2,X^2*R,Y*(2*B-Z+X),2*(X+B)^2⟩
  | .triple =>
    let h := (X+A)*(A-B)
    let w := h*R^2 + (X+B)*Z*((X+A+B)*Z-A*B)
    let v := (X+B)*(2*(X+A+B)*Z-A*B)-2*h*R
    let u := 2*h+2*(X+B)*(X+A+B)
    let g := Y^2*w
    let j := 2*Y*w+Y^2*v
    let k := 2*w+4*Y*v+Y^2*u
    ⟨X^3*R^3,g,X^2*h*R^3,R*j+3*g,R^2*k+6*R*j+12*g⟩

def polynomial (x : Point α) (y : Row α) (r s : α) :=
  let h := x.Z*(x.X+x.Z)
  let g := h+(x.B-x.Z)*(x.A+2*x.X+4*x.Z)
  3*(s*x.B*y.f-r*y.origin)*(h*y.u+g*y.v)-5*s*x.B*h*y.v^2

end

noncomputable section

variable {a b z X : ℝ}

def point (a b z X : ℝ) : Point ℝ := ⟨X,a*X,b*X,z*X⟩
def force (i : Form) (a b z : ℝ) := match i with
  | .smooth => D a b z | .simple => T b z | .triple => N a b z
def first (i : Form) (a b z : ℝ) := match i with
  | .smooth => D1 a b z | .simple => T1 b z | .triple => N1 a b z
def second (i : Form) (a b z : ℝ) := match i with
  | .smooth => D2 a b z | .simple => T2 b z | .triple => N2 a b z

def Test (i : Form) (a b z k : ℝ) :=
  Good (H a b z) (force i a b z-k*force i a b 0) (first i a b z) (second i a b z)

theorem values (i : Form) (hX : 0<X) (hz : 0<z) (he : z<b) :
    let y := jet i (point a b z X)
    0<y.den ∧ y.f=y.den*force i a b z ∧ y.origin=y.den*(b*X)*force i a b 0 ∧
      y.v=y.den*(b-z)*first i a b z ∧ y.u=y.den*(b-z)^2*second i a b z := by
  have hb := hz.trans he
  have hr := sub_pos.mpr he
  have hv := mul_pos hr hX
  have hi : b*X-z*X=(b-z)*X := by ring
  cases i <;> simp only [jet,point,force,first,second,hi]
  all_goals refine ⟨by positivity,?_,?_,?_,?_⟩
  all_goals simp only [D,D1,D2,T,T1,T2,N,N1,N2,G,G1,G2,w,w1,w2,Gs,Gss,sub_zero]
  all_goals field_simp <;> ring

theorem basis (i : Form) (hz : 0<z) (he : z<b) (ha : 5*b<2*a-1) :
    0<force i a b 0 ∧ 0<first i a b z ∧ 0<L (H a b z) (first i a b z) (second i a b z) := by
  have h := outer_basis hz he ha
  have hb := hz.trans he
  have hn : 0<a-b := by linarith only [hb,ha]
  have hp : 0<a := by linarith only [hb,ha]
  cases i
  · exact ⟨by simp only [force,D,sub_zero]; positivity,h.1.inc,h.1.Lpos⟩
  · exact ⟨by simp only [force,T,sub_zero]; positivity,h.2.1.inc,h.2.1.Lpos⟩
  · exact ⟨by simp only [force,N,G,w,sub_zero,mul_zero,zero_mul,add_zero]; positivity,
      h.2.2.inc,h.2.2.Lpos⟩

theorem Test.mono (i : Form) (hz : 0<z) (he : z<b) (ha : 5*b<2*a-1)
    {l k : ℝ} (h : Test i a b z k) (hl : l≤k) : Test i a b z l :=
  h.extend (sub_le_sub_left (mul_le_mul_of_nonneg_right hl (basis i hz he ha).1.le) _)

theorem certify (i : Form) (hz : 0<z) (he : z<b) (ha : 5*b<2*a-1)
    {r s : ℝ} (hX : 0<X) (hs : 0<s)
    (hp : 0<polynomial (point a b z X) (jet i (point a b z X)) r s) : Test i a b z (r/s) := by
  obtain ⟨hY,hf,ho,hv,hu⟩ := values (a := a) i hX hz he
  have hb := hz.trans he
  have ht := sub_pos.mpr he
  let c := (jet i (point a b z X)).den
  let n := s*(b*X)*c^2*X^2*z*(1+z)*(b-z)^2
  have hn : 0<n := by unfold n; positivity
  have hL := basis i hz he ha
  have hi : 0 < P (H a b z) (force i a b z-r/s*force i a b 0) (first i a b z) (second i a b z) := by
    apply pos_of_mul_pos_right _ hn.le
    refine hp.trans_eq ?_
    unfold polynomial
    rw [hf,ho,hv,hu]
    unfold n c point P L H
    field_simp
    ring
  refine ⟨?_,hL.2.1,hi⟩
  by_contra! hn
  unfold P at hi
  nlinarith only [hi,mul_nonpos_of_nonpos_of_nonneg hn hL.2.2.le,sq_nonneg (first i a b z)]

theorem mix (c : Mix) (hc : c.valid) {z k : ℝ} (ht : ∀ i, Test i c.a c.b z k) :
    Good (H c.a c.b z) (c.value z-k*c.value 0) (c.first z) (c.second z) := by
  have hd := (ht .smooth).scale hc.2.2.1
  have he := (ht .simple).scale hc.2.2.2.1
  have hf := (ht .triple).scale hc.2.2.2.2
  convert! (hd.add he).add hf using 1
  unfold Mix.value force
  ring

def Point.eval {n} (x : Point (Packing.Poly n)) (w : Fin n → ℝ) : Point ℝ :=
  ⟨x.X.eval w,x.A.eval w,x.B.eval w,x.Z.eval w⟩

def Row.eval {n} (y : Row (Packing.Poly n)) (w : Fin n → ℝ) : Row ℝ :=
  ⟨y.den.eval w,y.f.eval w,y.origin.eval w,y.v.eval w,y.u.eval w⟩

theorem eval_jet {n} (x : Point (Packing.Poly n)) (w : Fin n → ℝ) (i : Form) :
    (jet i x).eval w = jet i (x.eval w) := by
  cases i <;> simp [jet,Point.eval,Row.eval]

theorem eval_poly {n} (x : Point (Packing.Poly n)) (w : Fin n → ℝ) (i : Form) (r s : Packing.Poly n) :
    (polynomial x (jet i x) r s).eval w =
      polynomial (x.eval w) (jet i (x.eval w)) (r.eval w) (s.eval w) := by
  rw [←eval_jet]
  simp [polynomial,Point.eval,Row.eval]

end
end FourCycles.PoleBasis.Projected
