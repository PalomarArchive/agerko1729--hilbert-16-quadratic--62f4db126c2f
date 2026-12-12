module

public import FourCycles.NormalCoercivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-!
# A bounded primitive for the horizontal velocity

Its horizontal derivative is a positive multiple of the horizontal
velocity. Its vertical derivative is bounded by a constant multiple of
the derivative of arctan. Thus only two monotone arcs in height are
required to estimate the period.
-/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

def h (x : ℝ) := 1/(1+x^2)
def u (x : ℝ) := x/(1+x^2)

theorem h_deriv {x : ℝ → ℝ} {t v : ℝ} (hd : HasDerivAt x v t) :
    HasDerivAt (fun a => h (x a)) (-2*u (x t)*h (x t)*v) t := by
  convert! (hasDerivAt_const t (1:ℝ)).fun_div ((hd.fun_pow 2).const_add 1) (by positivity) using 1
  simp only [h,u,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem u_deriv {x : ℝ → ℝ} {t v : ℝ} (hd : HasDerivAt x v t) :
    HasDerivAt (fun a => u (x a)) ((2*h (x t)-1)*h (x t)*v) t := by
  convert! hd.fun_div ((hd.fun_pow 2).const_add 1) (by positivity) using 1
  simp only [h,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

def a (x : ℝ) := (Real.arctan x-u x)/2
def b (x : ℝ) := -h x/2
def c (x : ℝ) := (Real.arctan x+u x)/2

def H (p : Params) (x : ℝ) := p.q*a x + (1-p.A)*b x + (p.j-p.C)*c x
def U (p : Params) (x : ℝ) := b x + p.e*c x
def V (p : Params) (x : ℝ) := p.C*c x

def primitive (p : Params) (z : Plane) := H p z.1*h z.2 + U p z.1*u z.2 + V p z.1
def transverse (p : Params) (z : Plane) := -2*H p z.1*u z.2 + U p z.1*(2*h z.2-1)
def work (p : Params) (z : Plane) :=
  (p.field.eval z).1^2 / ((1+z.1^2)^2*(1+z.2^2)) + transverse p z*h z.2*(p.field.eval z).2

theorem primitive_deriv {p : Params} {z : ℝ → Plane} {t : ℝ}
    (hd : HasDerivAt z (p.field.eval (z t)) t) :
    HasDerivAt (fun s => primitive p (z s)) (work p (z t)) t := by
  let x (t : ℝ) := (z t).1
  let y (t : ℝ) := (z t).2
  let dx := (p.field.eval (z t)).1
  let dy := (p.field.eval (z t)).2
  have hx : HasDerivAt x dx t := hd.fst
  have hy : HasDerivAt y dy t := hd.snd
  have ha : HasDerivAt (fun s => a (x s)) ((x t)^2*(h (x t))^2*dx) t := by
    convert! (hx.arctan.fun_sub (u_deriv hx)).div_const 2 using 1
    unfold h
    field_simp
    ring
  have hb : HasDerivAt (fun s => b (x s)) (x t*(h (x t))^2*dx) t := by
    convert! (h_deriv hx).fun_neg.div_const 2 using 1
    unfold u h
    ring
  have hc : HasDerivAt (fun s => c (x s)) ((h (x t))^2*dx) t := by
    convert! (hx.arctan.fun_add (u_deriv hx)).div_const 2 using 1
    unfold h
    ring
  let X := p.q*(x t)^2+(1-p.A)*(x t)+(p.j-p.C)
  let Y := x t+p.e
  have hX : HasDerivAt (fun s => H p (x s)) (X*(h (x t))^2*dx) t := by
    convert! ((ha.const_mul p.q).fun_add (hb.const_mul (1-p.A))).fun_add (hc.const_mul (p.j-p.C)) using 1
    unfold X
    ring
  have hY : HasDerivAt (fun s => U p (x s)) (Y*(h (x t))^2*dx) t := by
    convert! hb.fun_add (hc.const_mul p.e) using 1
    unfold Y
    ring
  have hV := hc.const_mul p.C
  have hid : X*h (y t)+Y*u (y t)+p.C = dx*h (y t) := by
    unfold X Y dx
    rw [Params.field_eval]
    simp only [x,y,u,h]
    field_simp
    ring
  have he : (p.field.eval (z t)).1^2 / ((1+(z t).1^2)^2*(1+(z t).2^2)) =
      dx * (h (x t))^2 * (dx * h (y t)) := by
    unfold h x y dx
    field_simp
  convert! ((hX.fun_mul (h_deriv hy)).fun_add (hY.fun_mul (u_deriv hy))).fun_add hV using 1
  rw [work,he,← hid]
  unfold transverse x y dy
  ring

theorem hu_bound (x : ℝ) : 0 ≤ h x ∧ h x ≤ 1 ∧ |u x| ≤ 1 := by
  have hx : 0 < 1+x^2 := by positivity
  unfold h u
  refine ⟨by positivity,(div_le_iff₀ hx).mpr (by nlinarith),?_⟩
  rw [abs_div, abs_of_pos hx,div_le_iff₀ hx]
  nlinarith [sq_abs x,sq_nonneg (|x|-1)]

theorem abc_bound (x : ℝ) : |a x| ≤ 2 ∧ |b x| ≤ 2 ∧ |c x| ≤ 2 := by
  have h := Real.arctan_mem_Ioo x
  obtain ⟨h1,h2,h3⟩ := hu_bound x
  obtain ⟨h4,h5⟩ := abs_le.mp h3
  unfold a b c
  simp only [abs_le]
  repeat' constructor
  all_goals linarith [h.1,h.2,Real.pi_le_four]

theorem transverse_bound (p : Params) :
    ∃ B > (0:ℝ), ∀ᶠ v in 𝓝 p.affine, ∀ z, |transverse (slice p v) z| ≤ B := by
  let f (v : AffineCoeffs) := 4*(|p.q|+|1-v.1|+|v.2.2-p.C|) + 2*(1+|v.2.1|)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨B,hB,hb⟩ := eventual_bound (hf.continuousAt (x := p.affine))
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with v hv z
  have hmul {t a : ℝ} (ht : |t| ≤ a) (k : ℝ) : |k*t| ≤ |k| *a := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  obtain ⟨ha,hbb,hc⟩ := abc_bound z.1
  have hu := hu_bound z.2
  have h2 : |2*h z.2-1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2.1]⟩
  let pp := slice p v
  have hH : |H pp z.1| ≤ 2*(|pp.q|+|1-pp.A|+|pp.j-pp.C|) := by
    have := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hmul ha pp.q) (hmul hbb (1-pp.A))))
      (hmul hc (pp.j-pp.C)))
    unfold H
    linarith only [this]
  have hU : |U pp z.1| ≤ 2*(1+|pp.e|) := by
    have := (abs_add_le _ _).trans (add_le_add hbb (hmul hc pp.e))
    unfold U
    linarith only [this]
  have hT := (abs_add_le _ _).trans (add_le_add
    (hmul hu.2.2 (-2*H pp z.1)) (hmul h2 (U pp z.1)))
  simp only [abs_mul,abs_neg,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),mul_one] at hT
  have hv' : 4*(|pp.q|+|1-pp.A|+|pp.j-pp.C|) + 2*(1+|pp.e|) ≤ B :=
    (le_abs_self (f v)).trans hv
  change |transverse pp z| ≤ B
  unfold transverse
  linarith only [hT,hU,hH,hv']

theorem speed_bound (p : Params) (z : Plane) {B : ℝ} (hb : |transverse p z| ≤ B) :
    speed p z ≤ work p z + (1+B) * |h z.2 * (p.field.eval z).2| := by
  have hl := mul_le_mul_of_nonneg_right hb (abs_nonneg (h z.2 * (p.field.eval z).2))
  rw [← abs_mul] at hl
  have hm := (abs_le.mp hl).1
  have h1 : |h z.2 * (p.field.eval z).2| = |(p.field.eval z).2|/(1+z.2^2) := by
    rw [abs_mul,abs_of_nonneg (hu_bound _).1,h]
    ring
  unfold speed work
  rw [← h1]
  linarith only [hm]

end
end FourCycles.Confinement
