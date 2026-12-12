module

public import FourCycles.JacobiProfiles

@[expose] public section

/-!
# Height derivatives of the three exterior profiles

The variable `x = X w` increases with exterior height. To use
the coefficient certificate at a fixed cut we keep `X` and all
the other homogeneous parameters fixed and differentiate only
in `x`.
-/

noncomputable section
namespace FourCycles.Jacobi

open Set Filter
open scoped Topology BigOperators

namespace Profiles

def Form.order : Form → ℕ
  | .cubic => 0 | .first => 2 | .third => 4

namespace Data

variable (d : Data ℝ) (i : Form)

def atX (x : ℝ) := {d with x := x}

def h := triple d i

def q₀ := d.k*d.M^2
def q₁ := -d.k*d.M*(d.H*d.R+d.M+d.J)
def q₂ := d.C*d.R^2+d.k*d.J*(d.H*d.R+d.M)

/-- The three profiles up to positive constant factors. -/
def profileAt (x : ℝ) : ℝ := (d.X-x)^2 *
  match i with
  | .cubic => (d.D*d.R-2*d.J)*d.X+d.J*x
  | .first => 1/x
  | .third => (d.q₀*d.X^2+d.q₁*x*d.X+d.q₂*x^2)/x^3

def Euler := d.U^2*(d.h i).Q/d.x^i.order

def gauge := d.g/d.b

def rateAt (x : ℝ) := (d.atX x).rate ((d.atX x).h i)

def shapeAt (x : ℝ) := (d.atX x).shape ((d.atX x).h i)

def EulerAt (x : ℝ) := (d.atX x).Euler i

theorem order_cast : (d.h i).e = (i.order:ℝ) := by cases i <;> norm_num [h,triple,Form.order]

theorem h_derivative : HasDerivAt (fun t => ((d.atX t).h i).Q) (d.h i).dQ d.x := by
  have hx := hasDerivAt_id d.x
  cases i
  · convert! ((hx.const_mul (3*d.J)).const_add ((2*d.D*d.R-5*d.J)*d.X)) using 1
    simp only [h,triple,mul_one]
  · exact hx.const_add d.X
  · let a := 3*d.k*d.M^2
    let b := -d.k*d.M*(2*(d.H*d.R+d.M+d.J)+d.M)
    let c := d.C*d.R^2+d.k*d.J*(d.H*d.R+d.M)
    convert! ((((hx.const_mul b).mul_const (d.X^2)).const_add (a*d.X^3)).add
      (((hx.pow 2).const_mul c).mul (hx.const_add d.X))) using 1
    simp only [h,triple,Pi.pow_apply,id_eq,b,c]
    ring

theorem h_second : HasDerivAt (fun t => ((d.atX t).h i).dQ) (d.h i).ddQ d.x := by
  have hx := hasDerivAt_id d.x
  cases i
  · exact hasDerivAt_const d.x (3*d.J)
  · exact hasDerivAt_const d.x (1:ℝ)
  · let b := -d.k*d.M*(2*(d.H*d.R+d.M+d.J)+d.M)
    convert! (((hx.const_mul d.q₂).mul ((hx.const_mul 3).const_add (2*d.X))).const_add (b*d.X^2)) using 1
    simp only [h,triple,id_eq,q₂]
    ring

theorem profile_derivative (hv : d.Valid) :
    HasDerivAt (d.profileAt i) (-(d.Euler i)/d.U) d.x := by
  have hx := hasDerivAt_id d.x
  have h₀ := hv.x.ne'
  have hu := (sub_pos.mpr hv.X).ne'
  have h₂ := (hx.const_sub d.X).pow 2
  cases i
  · convert! h₂.mul ((hx.const_mul d.J).const_add ((d.D*d.R-2*d.J)*d.X)) using 1
    simp only [Euler,h,triple,Form.order,U,Pi.pow_apply,id_eq]
    field_simp
    ring
  · convert! h₂.mul ((hasDerivAt_const d.x (1:ℝ)).div hx h₀) using 1
    simp only [Euler,h,triple,Form.order,U,Pi.pow_apply,Pi.div_apply,id_eq]
    field_simp
    ring
  · have hq := (((hx.const_mul d.q₁).mul_const d.X).const_add (d.q₀*d.X^2)).add ((hx.pow 2).const_mul d.q₂)
    convert! h₂.mul (hq.div (hx.pow 3) (pow_ne_zero _ h₀)) using 1
    simp only [Euler,h,triple,Form.order,U,Pi.pow_apply,Pi.div_apply,Pi.add_apply,id_eq,q₀,q₁,q₂]
    field_simp
    ring

theorem b_deriv : HasDerivAt (fun t => (d.atX t).b) d.db d.x := by
  have hx := hasDerivAt_id d.x
  convert! hx.mul ((hx.const_mul d.J).const_sub (d.M*d.X)) using 1
  simp only [db,n,id_eq]
  ring

theorem V_deriv : HasDerivAt (fun t => (d.atX t).V ((d.atX t).h i)) (d.dV (d.h i)) d.x := by
  have hx := hasDerivAt_id d.x
  have hn := (hx.const_mul d.J).const_sub (d.M*d.X)
  have hg := (((hx.const_mul 2).const_add d.X).mul hn).add (hx.const_mul (d.D*d.R*d.X))
  have he := ((hx.const_mul 2).add ((hx.const_sub d.X).const_mul ((d.h i).e))).mul hn
  convert! hg.add he using 1
  · ext t
    simp only [V,g,U,n,order_cast,atX,Pi.mul_apply,Pi.add_apply,id_eq]
  · simp only [dV,dg,U,n,id_eq,Pi.add_apply]
    ring

theorem A_deriv : HasDerivAt (fun t => (d.atX t).A ((d.atX t).h i)) (d.dA (d.h i)) d.x := by
  have hx := (hasDerivAt_id d.x).const_sub d.X
  convert! ((d.V_deriv i).mul (d.h_derivative i)).sub ((hx.mul d.b_deriv).mul (d.h_second i)) using 1
  simp only [dA,U,atX,id_eq,Pi.mul_apply]
  ring

theorem B_deriv : HasDerivAt (fun t => (d.atX t).B ((d.atX t).h i)) (d.dB (d.h i)) d.x :=
  d.b_deriv.mul (d.h_derivative i)

theorem Euler_pos (hv : d.Valid) (he : Tests (values d (d.h i))) :
    0 < d.Euler i :=
  div_pos (mul_pos (pow_pos (sub_pos.mpr hv.X) _) he.Q) (pow_pos hv.x _)

theorem powers (hv : d.Valid) :
    HasDerivAt (fun t : ℝ => t^i.order) ((d.h i).e*d.x^i.order/d.x) d.x := by
  rw [order_cast]
  convert! (hasDerivAt_id d.x).pow i.order using 1
  have h := hv.x
  cases i <;> norm_num [Form.order,id_eq] <;> field_simp

theorem Euler_deriv (hv : d.Valid) (he : Tests (values d (d.h i))) :
    HasDerivAt (d.EulerAt i) ((d.gauge-5*d.rate (d.h i))*d.Euler i/d.U) d.x := by
  have hp := hv.x
  have hn := hv.N
  have hu : 0 < d.U := sub_pos.mpr hv.X
  have hq : 0 < (d.h i).Q := he.Q
  have h₂ := (((hasDerivAt_id d.x).const_sub d.X).pow 2).mul (d.h_derivative i)
  convert! h₂.div (d.powers i hv) (pow_ne_zero _ hp.ne') using 1
  change (d.gauge-5*d.rate (d.h i))*d.Euler i/d.U =
    (((2:ℝ)*d.U^(2-1)*(-1)*(d.h i).Q+d.U^2*(d.h i).dQ)*d.x^i.order -
      d.U^2*(d.h i).Q*((d.h i).e*d.x^i.order/d.x))/(d.x^i.order)^2
  unfold Euler gauge rate A V B b
  field_simp
  ring

theorem rate_deriv (hv : d.Valid) (he : Tests (values d (d.h i))) :
    HasDerivAt (d.rateAt i)
      (d.rate (d.h i)*(d.gauge-d.rate (d.h i)-d.shape (d.h i))/d.U) d.x := by
  have hq : 0 < (d.h i).Q := he.Q
  have ha : 0 < d.A (d.h i) := he.A
  have hb : 0 < d.b := mul_pos hv.x hv.N
  have hB : 0 < d.B (d.h i) := mul_pos hb hq
  have hu : 0 < d.U := sub_pos.mpr hv.X
  convert! (d.A_deriv i).div ((d.B_deriv i).const_mul 5) (show 5*d.B (d.h i) ≠ 0 by positivity) using 1
  change _ = (d.dA (d.h i)*(5*d.B (d.h i)) - d.A (d.h i)*(5*d.dB (d.h i)))/(5*d.B (d.h i))^2
  unfold rate gauge shape L B
  field_simp
  ring

end Data

/-- The positive reciprocal fifth root. -/
def root (b : ℝ) := Real.exp (-Real.log b/5)

theorem root_pos (b : ℝ) : 0 < root b := Real.exp_pos _

theorem root_pow {b : ℝ} (hb : 0 < b) : root b^5*b = 1 := by
  rw [root,←Real.exp_nat_mul,show (5:ℕ)*(-Real.log b/5) = -Real.log b by ring,
    Real.exp_neg, Real.exp_log hb,inv_mul_cancel₀ hb.ne']

theorem root_deriv {b : ℝ → ℝ} {x d : ℝ} (hb : 0 < b x)
    (h : HasDerivAt b (-5*b x*d) x) : HasDerivAt (fun u => root (b u)) (root (b x)*d) x := by
  convert! (((h.log hb.ne').neg.div_const 5).exp) using 1
  simp only [root,Pi.neg_apply]
  field_simp

/-- A sum of positive contributions to exterior force curvature. -/
structure Blend where
  β : Fin 3 → ℝ → ℝ
  c : Fin 3 → ℝ → ℝ

namespace Blend

variable (b : Blend)

def B (x : ℝ) := ∑ j, b.β j x

def K (x : ℝ) := ∑ j, b.β j x * b.c j x

def d (x : ℝ) := b.K x / b.B x

def M (x : ℝ) := root (b.B x)

def weight (x : ℝ) (j : Fin 3) := b.β j x / b.B x

variable {b} {x : ℝ}

theorem total (hx : 0 < b.B x) : ∑ j, b.weight x j = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self hx.ne'

theorem first (b : Blend) (x : ℝ) : b.d x = ∑ j, b.weight x j * b.c j x := by
  unfold d K weight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Bd (hx : 0 < b.B x) (h : ∀ j, HasDerivAt (b.β j) (-5*b.β j x*b.c j x) x) :
    HasDerivAt b.B (-5*b.B x*b.d x) x := by
  have he : -5*b.B x*b.d x = ∑ j, -5*b.β j x*b.c j x := by
    rw [d,mul_assoc,mul_div_cancel₀ _ hx.ne',K,Finset.mul_sum]
    simp only [mul_assoc]
  rw [he]
  exact HasDerivAt.fun_sum (fun i _ => h i)

theorem slope (hx : 0 < b.B x) (h : ∀ j, HasDerivAt (b.β j) (-5*b.β j x*b.c j x) x) :
    HasDerivAt b.M (b.M x*b.d x) x := root_deriv hx (Bd hx h)

theorem next (hx : 0 < b.B x) (h : ∀ j, HasDerivAt (b.β j) (-5*b.β j x*b.c j x) x)
    {a : Fin 3 → ℝ} (hd : ∀ j, HasDerivAt (b.c j) (-b.c j x^2-a j) x) :
    HasDerivAt b.d (5*(b.d x)^2 - ∑ j, b.weight x j * (6*b.c j x^2+a j)) x := by
  let f := fun j => b.weight x j * (6*b.c j x^2+a j)
  have hm (j : Fin 3) : HasDerivAt (fun y => b.β j y * b.c j y) (-b.B x*f j) x := by
    convert! (h j).mul (hd j) using 1
    unfold f weight
    field_simp
    ring
  have ht : HasDerivAt b.K (-b.B x*∑ j, f j) x := by
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i _ => hm i)
  convert! ht.div (Bd hx h) hx.ne' using 1
  change 5*(b.d x)^2 - ∑ j, f j = _
  unfold d
  field_simp
  ring

end Blend

def which : Fin 3 → Form := ![.cubic,.first,.third]

structure Path where
  params : Data ℝ
  x : ℝ → ℝ
  A : ℝ → ℝ
  k : Fin 3 → ℝ
  nonneg : ∀ j, 0 ≤ k j
  positive : ∃ j, 0 < k j

namespace Path

variable (p : Path)

def cut (y : ℝ) := p.params.atX (p.x y)
def rate (j : Fin 3) (y : ℝ) := p.params.rateAt (which j) (p.x y)
def shape (j : Fin 3) (y : ℝ) := p.params.shapeAt (which j) (p.x y)
def blend : Blend where
  β j y := p.k j*p.params.EulerAt (which j) (p.x y)/p.A y
  c j y := p.rate j y/p.A y

def loss (y : ℝ) := ∑ j, p.k j*p.params.profileAt (which j) (p.x y)

structure Regular (y : ℝ) : Prop where
  valid : (p.cut y).Valid
  tests : ∀ i, Tests (values (p.cut y) ((p.cut y).h i))
  density : 0 < p.A y
  dA : HasDerivAt p.A (p.cut y).gauge y
  dx : HasDerivAt p.x ((p.cut y).U/p.A y) y

namespace Regular

variable {p} {y : ℝ} (h : p.Regular y)
include h

theorem Euler (j : Fin 3) : 0 < p.params.EulerAt (which j) (p.x y) :=
  (p.cut y).Euler_pos _ h.valid (h.tests _)

theorem nonneg (j : Fin 3) : 0 ≤ p.blend.β j y :=
  div_nonneg (mul_nonneg (p.nonneg j) (h.Euler j).le) h.density.le

theorem B : 0 < p.blend.B y := by
  obtain ⟨j,hj⟩ := p.positive
  exact Finset.sum_pos' (fun j _ => h.nonneg j)
    ⟨j,Finset.mem_univ _,div_pos (mul_pos hj (h.Euler j)) h.density⟩

theorem loss : HasDerivAt p.loss (-p.blend.B y) y := by
  let d := p.cut y
  have hu : 0 < d.U := sub_pos.mpr h.valid.X
  have ha := h.density
  have hm (j : Fin 3) : HasDerivAt (fun z => p.k j*p.params.profileAt (which j) (p.x z))
      (-p.blend.β j y) y := by
    have h' := ((d.profile_derivative (which j) h.valid).comp y h.dx).const_mul (p.k j)
    apply h'.congr_deriv
    change p.k j * (-d.Euler (which j)/d.U*(d.U/p.A y)) = -(p.k j*d.Euler (which j)/p.A y)
    field_simp
  rw [Blend.B,←Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (fun i _ => hm i)

theorem β (j : Fin 3) :
    HasDerivAt (p.blend.β j) (-5*p.blend.β j y*p.blend.c j y) y := by
  let d := p.cut y
  have hu : 0 < d.U := sub_pos.mpr h.valid.X
  have ha := h.density
  have h' := ((d.Euler_deriv (which j) h.valid (h.tests _)).comp y h.dx).const_mul (p.k j)
  apply (h'.div h.dA ha.ne').congr_deriv
  change (p.k j*((d.gauge-5*p.rate j y)*d.Euler (which j)/d.U*(d.U/p.A y))*p.A y -
    p.k j*d.Euler (which j)*d.gauge)/p.A y^2 = -5*(p.k j*d.Euler (which j)/p.A y)*(p.rate j y/p.A y)
  field_simp
  ring

theorem c (j : Fin 3) :
    HasDerivAt (p.blend.c j) (-p.blend.c j y^2-p.rate j y*p.shape j y/p.A y^2) y := by
  let d := p.cut y
  have hu : 0 < d.U := sub_pos.mpr h.valid.X
  have ha := h.density
  have h' := (d.rate_deriv (which j) h.valid (h.tests _)).comp y h.dx
  apply (h'.div h.dA ha.ne').congr_deriv
  change (p.rate j y*(d.gauge-p.rate j y-p.shape j y)/d.U*(d.U/p.A y)*p.A y -
    p.rate j y*d.gauge)/p.A y^2 = -(p.rate j y/p.A y)^2-p.rate j y*p.shape j y/p.A y^2
  field_simp
  ring

theorem slope : HasDerivAt p.blend.M (p.blend.M y*p.blend.d y) y := Blend.slope h.B h.β

theorem next : HasDerivAt p.blend.d
    (5*(p.blend.d y)^2 - ∑ j, p.blend.weight y j *
      (6*(p.rate j y/p.A y)^2+p.rate j y*p.shape j y/p.A y^2)) y := Blend.next h.B h.β h.c

end Regular

end Path

variable {tE teEE σ x : ℝ} {e : SingularFlight tE teEE} (b : RootData e σ x)
  (p : Path)

/-- The differentiated mixture gives both derivative identities
required in the variance calculation. -/
def Path.exterior (h : p.Regular b.y) (hd : b.d =ᶠ[𝓝 b.y] p.blend.d)
    (hl : (p.cut b.y).ref < 31/128) (ho : b.l < (p.cut b.y).ref)
    (hy : 0 < b.W/p.A b.y)
    (hp : (p.cut b.y).Y₀-b.W/p.A b.y ≤ (p.cut b.y).w*((p.cut b.y).ref-b.l)*
       (1+(25/6)^2*((p.cut b.y).ref-b.l))) : b.ExteriorBounds where
  l₀ := (p.cut b.y).ref
  w := (p.cut b.y).w
  Y₀ := (p.cut b.y).Y₀
  A := p.A b.y
  weight := p.blend.weight b.y
  d := fun j => p.rate j b.y
  F := fun j => p.shape j b.y
  density := h.density
  nonneg := fun j => div_nonneg (h.nonneg j) h.B.le
  total := Blend.total h.B
  profiles := fun j => Data.profile h.valid (h.tests (which j)) hl ho hy hp
  first := hd.eq_of_nhds.trans (Blend.first _ _)
  next := by rw [hd.eq_of_nhds]; exact (h.next.congr_of_eventuallyEq hd).deriv

end Profiles

end FourCycles.Jacobi
