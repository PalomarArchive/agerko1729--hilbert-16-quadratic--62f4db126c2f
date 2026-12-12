module

public import FourCycles.MidGate

@[expose] public section

/-! # Slope in the bounded row coordinate x = y/(1+y) -/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle

structure Model where
  i : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  ip : 0 < i
  ib : i < b
  bc : b < c
  small : b+c < 1
  star : 5*i < 2*(b+c)
  pos : 0 < e
  bound : e*(1-i)*(1-b-c+i) < i*((b-i)*(c-i))

namespace Model
variable (z : Model)
def m := z.b+z.c
def t := 1-z.m
def n := 1-z.i
def prod := (z.b-z.i)*(z.c-z.i)
def other := z.prod-z.e*z.n*(z.t+z.i)/z.i
def P (x : ℝ) := x^2*(z.c-x)*(x-z.b)/(x-z.i)
def T (x : ℝ) := (1-x)*(z.n*(x/(x-z.i))^3+z.t*(x/(x-z.i))^2)
def F (x : ℝ) := z.P x-z.e*z.T x
def L (x : ℝ) := (4-z.m/(1-x))/x-1/(x-z.i)
def H (x : ℝ) := x^2*(3*z.i/2-x)
def B (x : ℝ) := x^2/(z.i-x)
def Q (v : ℝ) := z.n^2*v^2+z.n*z.m*v+z.i*(z.m-z.i)
def J (v : ℝ) := v^2*z.Q v/(1+v)
def U (x : ℝ) := x/(z.i-x)
def A (x : ℝ) := z.H x + (z.m-5*z.i/2)*x^2 + z.other*z.B x + z.e*z.J (z.U x)

theorem bp : 0 < z.b := z.ip.trans z.ib
theorem cp : 0 < z.c := z.bp.trans z.bc
theorem c1 : z.c < 1 := by linarith only [z.bp,z.small]
theorem i1 : z.i < 2/5 := by linarith only [z.star,z.small]
theorem mp : 0 < z.m := add_pos z.bp z.cp
theorem tp : 0 < z.t := sub_pos.mpr z.small
theorem np : 0 < z.n := by unfold n;linarith only [z.i1]
theorem gap : 0 < z.m-5*z.i/2 := by unfold m;linarith only [z.star]
theorem pp : 0 < z.prod := mul_pos (sub_pos.mpr z.ib) (sub_pos.mpr (z.ib.trans z.bc))
theorem op : 0 < z.other := by
  unfold other
  rw [sub_pos,div_lt_iff₀ z.ip]
  unfold prod n t m
  linarith only [z.bound]
theorem Qp {v : ℝ} (hv : 0 < v) : 0 < z.Q v := by
  have := z.np
  have := z.mp
  have := z.ip
  have hh : 0 < z.m-z.i := by linarith only [z.gap,z.ip]
  unfold Q
  positivity

theorem expand {x : ℝ} (hx : x < z.i) : z.F x=z.A x := by
  have he : 1+z.U x=z.i/(z.i-x) := by
    unfold U
    field_simp [(sub_pos.mpr hx).ne']
    ring
  unfold F P T A H B J
  rw [he,show x-z.i=-(z.i-x) by ring]
  unfold Q U other
  field_simp [z.ip.ne',(sub_pos.mpr hx).ne']
  unfold prod n t m
  ring

theorem left_pos {x : ℝ} (hx : 0 < x) (hi : x < z.i) : 0 < z.F x := by
  rw [z.expand hi]
  have hh : 0 < 3*z.i/2-x := by linarith only [hi,z.ip]
  have hU : 0 < z.U x := div_pos hx (sub_pos.mpr hi)
  exact add_pos (add_pos (add_pos (mul_pos (sq_pos_of_pos hx) hh)
    (mul_pos z.gap (sq_pos_of_pos hx))) (mul_pos z.op (div_pos (sq_pos_of_pos hx) (sub_pos.mpr hi))))
      (mul_pos z.pos (div_pos (mul_pos (sq_pos_of_pos hU) (z.Qp hU)) (add_pos zero_lt_one hU)))

end Model
variable {p : Params}

theorem Range.n_mul (h : Range p) : (1-p.p)*(1+p.A)=1 := by
  have := h.A
  unfold Params.p
  field_simp
  ring

theorem Range.pole_form (h : Range p) {y : ℝ} (hy : 0 < y) (he : y ≠ p.A) :
    poleD p y / heightD p y = -(1-p.p)^2*(1-z y)*
      ((1-p.p)*(z y/(z y-p.p))^3-p.k*(z y/(z y-p.p))^2) := by
  have hi := h.A
  have hh : z y-p.p = (y-p.A)/((1+y)*(1+p.A)) := by
    unfold z Params.p
    field_simp
    ring
  rw [hh]
  have := (S_pos p hy).ne'
  unfold poleD heightD z Params.p
  field_simp
  unfold Params.k
  ring

namespace Gate
variable (h : Gate p)
def w := h.roots.some
def scale (p : Params) := gain p*((1-tilt p)/(1+p.A))
include h in
theorem sp : 0 < scale p := mul_pos h.toRange.gain_pos (h.w.weight h.toRange)

theorem gap_eq : (tilt p-phi p)*(1-p.p)*(p.p-p.k) =
    (1-tilt p)*(h.w.b-p.p)*(h.w.c-p.p) := by
  have he := h.w.poly p.p
  have hh := h.toRange.poly_zero
  unfold testPoly at hh he
  linarith only [he,hh]

theorem pole_bound : (p.α*(1-p.p)^2/scale p)*(1-p.p)*(1-h.w.b-h.w.c+p.p)
    < p.p*((h.w.b-p.p)*(h.w.c-p.p)) := by
  have hi := sub_pos.mpr h.toRange.i.2
  have hk := sub_pos.mpr (h.toRange.k.trans h.toRange.i.1)
  have ha := h.toRange.A
  have hg := h.toRange.gain_pos
  have hw := sub_pos.mpr h.w.div
  have he : p.α < (tilt p-phi p)*(gain p*p.A) :=
    (div_lt_iff₀ (mul_pos hg ha)).mp (by have := h.cap; unfold shift at this; linarith)
  rw [show 1-h.w.b-h.w.c+p.p=p.p-p.k by linarith only [h.w.sum]]
  have hc : p.α*(1-p.p)^2/scale p=p.α*(1-p.p)/(gain p*(1-tilt p)) := by
    unfold scale
    field_simp
    linear_combination p.α*h.toRange.n_mul
  rw [hc]
  have hd : p.A*(1-p.p)=p.p := by linarith only [h.toRange.n_mul]
  have hh := mul_lt_mul_of_pos_right he (mul_pos (mul_pos hi hi) hk)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos hg hw)]
  linarith only [hh,congrArg (gain p*p.A*(1-p.p)*·) h.gap_eq,
    congrArg (gain p*(1-tilt p)*(h.w.b-p.p)*(h.w.c-p.p)*·) hd]

def model : Model where
  i := p.p
  b := h.w.b
  c := h.w.c
  e := p.α*(1-p.p)^2/scale p
  ip := h.toRange.i.1
  ib := h.w.above h.toRange (h.cap.trans h.toRange.lower) h.star
  bc := h.w.lt
  small := by linarith only [h.w.sum,h.toRange.k]
  star := by have := h.star; unfold Params.pStar at this;linarith only [this,h.w.sum]
  pos := div_pos (mul_pos h.α (sq_pos_of_pos (sub_pos.mpr h.toRange.i.2))) h.sp
  bound := h.pole_bound

theorem s_eq {y : ℝ} (hy : 0 < y) (he : y ≠ p.A) :
    slope p y = p.γ+scale p*h.model.F (z y) := by
  have hm : h.model.t= -p.k := by change 1-(h.w.b+h.w.c)=_;linarith only [h.w.sum]
  have hp : h.model.P (z y)=h.w.G (z y) := by
    unfold Model.P model Roots.G Roots.H Roots.J
    ring
  have hh : scale p*h.model.e=p.α*(1-p.p)^2 := by
    change scale p*(p.α*(1-p.p)^2/scale p)=_
    field_simp [h.sp.ne']
  rw [h.toRange.slope_eq,h.w.base_form h.toRange hy he,mul_div_assoc p.α,h.toRange.pole_form hy he,
    Model.F,mul_sub (scale p),hp,←mul_assoc (scale p),hh,Model.T,hm]
  change _ = p.γ+(scale p*h.w.G (z y)-p.α*(1-p.p)^2*((1-z y)*
    ((1-p.p)*(z y/(z y-p.p))^3+ -p.k*(z y/(z y-p.p))^2)))
  unfold scale
  ring

include h in
theorem left_high {y : ℝ} (hy : 0 < y) (ha : y < p.A) : p.γ < slope p y := by
  rw [h.s_eq hy ha.ne]
  exact lt_add_of_pos_right _ (mul_pos h.sp (h.model.left_pos (z_mem hy).1 (z_order hy ha)))

end Gate
end FourCycles.Saddle.Middle
