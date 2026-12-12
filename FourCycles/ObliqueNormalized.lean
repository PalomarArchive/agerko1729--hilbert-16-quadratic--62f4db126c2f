module

public import FourCycles.ObliqueBounds
public import FourCycles.DoubleRoots
public import FourCycles.DoubleProfiles
public import FourCycles.Horizontal

@[expose] public section

/-!
# The oblique charts as physical changes of variables (§12)

The first affine change preserves time. Rescaling the smaller
positive damping root to one can reverse its direction.
-/

noncomputable section
open Set

namespace FourCycles.Oblique

variable (p : Params) (r : ℝ)

def matrix : Perko.Mat := ⟨p.q, 1-p.k*r, -σ p r, σ p r*r⟩
def shift : Plane := (1-p.A+p.q*f p r, σ p r*f p r)

theorem matrix_lin (z : Plane) : (matrix p r).apply z = lin p r z := by
  apply Prod.ext <;> dsimp [matrix,Perko.Mat.apply,lin]
  ring

theorem matrix_det : (matrix p r).det = |c p r| := by
  rw [← σ_c]
  dsimp [matrix,Perko.Mat.det,c,Params.k]
  ring

theorem matrix_chart (z : Plane) : (matrix p r).apply z + shift p r = chart p r z := by
  rw [matrix_lin]
  apply Prod.ext <;> dsimp [shift,chart,lin] <;> ring

def raw : Perko.Chart :=
  let X := (shift p r).1
  let Y := (shift p r).2
  let C := p.q*(p.q*Q p r - 1)
  ⟨Q p r, mixed p r, C, offset p r,
    -p.q*σ p r*X - mixed p r*X - 2*C*Y,
    Q p r*X^2 + mixed p r*X*Y + C*Y^2 + p.q*f p r*X + p.q*σ p r*X*Y +
      p.q*p.j + (1-p.k*r)*p.A*p.t,
    G p r⟩

private theorem horizontal_lin (hc : c p r ≠ 0) (z : Plane) :
    (lin p r (p.field.eval z)).1 = (lin p r (p.field.quad.eval z)).1 -
      p.q*f p r*(lin p r z).1 - p.q*σ p r*(shift p r).1*(lin p r z).2 +
      p.q*p.j + (1-p.k*r)*p.A*p.t := by
  have he := f_mul p r hc
  have hs := σ_sq p r
  dsimp [lin,shift,Params.field,Field.eval,Field.quad,Poly.quad,Poly.eval,
    Params.k,Params.t,c,div_eq_mul_inv] at he ⊢
  linear_combination p.q*z.2*he + p.q*(1-p.A+p.q*f p r)*(r*z.2-z.1)*hs

theorem raw_velocity (hr : p.k*r^2-r=p.C) (hc : c p r ≠ 0) (z : Plane) :
    (raw p r).field.eval (chart p r z) = lin p r (p.field.eval z) := by
  apply Prod.ext
  · rw [horizontal_lin p r hc z, horizontal_quad p r hr hc z]
    rw [← matrix_chart, matrix_lin]
    dsimp only [Perko.Chart.field, Field.eval, Poly.eval, raw, Prod.fst_add,
      Prod.snd_add, offset, shift, mixed]
    ring
  · rw [vertical p r hr hc]
    simp [Perko.Chart.field,Field.eval,Poly.eval,raw]

def rawChange (hr : p.k*r^2-r=p.C) (hc : c p r ≠ 0) :
    Conjugacy p.field (raw p r).field :=
  Conjugacy.affine (matrix p r) (by rw [matrix_det]; exact abs_ne_zero.mpr hc) (shift p r)
    (fun z => by rw [matrix_chart, matrix_lin, raw_velocity p r hr hc])

theorem raw_apply (hr : p.k*r^2-r=p.C) (hc : c p r ≠ 0) (z : Plane) :
    (rawChange p r hr hc).map z = chart p r z := matrix_chart p r z

theorem raw_trace (hc : c p r ≠ 0) (z : Plane) :
    (raw p r).field.trace (chart p r z) = p.field.trace z := by
  rw [projected_trace p r hc]
  dsimp [Perko.Chart.field, Field.trace, raw, Poly.dx, Poly.dy]
  ring

namespace Upper

variable {cut : ℝ} (u : Upper cut)

def small := ordinate u.p u.r u.l
def big := ordinate u.p u.r u.v

theorem small_pos (hb : 0 < u.b) : 0 < u.small :=
  (div_pos_iff_of_pos_right u.diff_pos).mp hb

theorem mixed_ne : mixed u.p u.r ≠ 0 := by
  rw [u.mixed_eq]
  exact mul_ne_zero (neg_ne_zero.mpr (σ_ne _ _)) u.B_pos.ne'

theorem damping_poly (x : ℝ) :
    mixed u.p u.r * x^2 + offset u.p u.r*x - (1+2*Q u.p u.r)*G u.p u.r =
      mixed u.p u.r * (x-u.big)*(x-u.small) := by
  have he := u.fac (unchart u.p u.r (0,x))
  rw [damping_eq _ _ u.hr u.hc,chart_unchart _ _ u.hc] at he
  exact he

def roots (hb : 0 < u.b) : (raw u.p u.r).BothRoots where
  r := u.small
  s := u.big
  hr := u.small_pos hb
  hrs := sub_pos.mp u.diff_pos
  B_ne := u.mixed_ne
  sum := by
    change offset u.p u.r = -mixed u.p u.r * (u.small+u.big)
    linear_combination u.damping_poly 1 - u.damping_poly 0
  prod := by
    change (1+2*Q u.p u.r)*G u.p u.r = -mixed u.p u.r * u.small * u.big
    linear_combination -u.damping_poly 0

variable (hb : 0 < u.b)

def params : DoubleParams := (u.roots hb).params

def change : Conjugacy u.p.field (u.params hb).field :=
  (rawChange _ _ u.hr u.hc).trans (u.roots hb).change

theorem change_apply (z : Plane) :
    (u.change hb).map z = (u.roots hb).change.map (chart u.p u.r z) := by
  change (u.roots hb).change.map ((rawChange _ _ u.hr u.hc).map z) = _
  rw [raw_apply]

theorem change_scale : (u.change hb).scale = (-mixed u.p u.r * u.small)⁻¹ := by
  change (-mixed u.p u.r * u.small)⁻¹ * 1 = _
  rw [mul_one]

theorem change_ordinate (z : Plane) :
    ((u.change hb).map z).2 = (chart u.p u.r z).2 / u.small := by
  rw [change_apply,Perko.Chart.BothRoots.ordinate]
  rfl

theorem change_trace (z : Plane) :
    (u.params hb).field.trace ((u.change hb).map z) = (u.change hb).scale * u.p.field.trace z := by
  rw [change_apply,change_scale]
  change (u.roots hb).params.field.trace ((u.roots hb).change.map _) = _
  rw [Perko.Chart.BothRoots.trace,raw_trace _ _ u.hc]
  exact div_eq_inv_mul _ _

theorem change_smooth : ContDiff ℝ 3 (u.change hb).map :=
  ((u.roots hb).matrix.linear.contDiff.add contDiff_const).comp
    ((matrix u.p u.r).linear.contDiff.add contDiff_const)

theorem q_eq : (u.params hb).q = -u.a := by change Q u.p u.r = -(-Q u.p u.r); ring

theorem K_eq : (u.params hb).K = 1 + 1/u.b := by
  change u.big / u.small = 1 + 1 / (u.small / (u.big-u.small))
  have h := (u.small_pos hb).ne'
  field_simp
  ring

theorem regular : (u.params hb).regular := by
  rw [DoubleParams.regular, u.K_eq hb, u.q_eq hb]
  have h := one_div_pos.mpr hb
  have h' := u.a_gt
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem C_eq : (u.params hb).C = -u.p.q*(1+u.a*u.p.q)/u.B^2 := by
  change u.p.q*(u.p.q*Q u.p u.r-1)/(mixed u.p u.r)^2 = _
  rw [u.mixed_eq,mul_pow,neg_sq,σ_sq,one_mul]
  unfold a
  ring

theorem L_eq : (u.params hb).L = (u.a+u.p.q)*u.w / (u.P^2*u.B^2) := by
  rw [DoubleParams.L,q_eq,C_eq,show 1+2*(-u.a) = -u.P by unfold P; ring,neg_sq]
  have hp := u.P_pos.ne'
  have hB := u.B_pos.ne'
  field_simp
  unfold P B Oblique.B w Oblique.w
  ring

end Upper
end FourCycles.Oblique
