module

public import FourCycles.MidJet

@[expose] public section

/-! # Polynomial test for the interior pole in the variable v = x/(i−x)

The simplex coordinates are 5i/2, m−5i/2 and 1−m. The test is
homogeneous of degree five in these coordinates.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle.Model

def quad (i n m v : ℝ) := n^2*v^2+n*m*v+i*(m-i)
def quadD (n m v : ℝ) := 2*n^2*v+n*m
def first (i n m v : ℝ) := (v+2)*quad i n m v + v*(1+v)*quadD n m v
def firstD (i n m v : ℝ) := quad i n m v+(3*v+3)*quadD n m v+v*(1+v)*(2*n^2)
def second (i n m v : ℝ) := (1-v)*first i n m v+v*(1+v)*firstD i n m v
def check (r i n m v : ℝ) :=
  3*quad i n m v*(second i n m v*(r+n*v)+((4+3*v)*(r+n*v)-m*(1+v))*first i n m v)-
    5*(r+n*v)*(first i n m v)^2

set_option maxHeartbeats 2000000 in
theorem simplex {x y w v : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) (hv : 0 < v) :
    0 < check (x+y+w) (2*x/5) (3*x/5+y+w) (x+y) v := by
  unfold check second firstD first quadD quad
  ring_nf
  positivity

variable (z : Model) {v x : ℝ}

theorem checked (hv : 0 < v) : 0 < check 1 z.i z.n z.m v := by
  have hi := z.ip
  have hh := simplex (show 0 < 5*z.i/2 by positivity) z.gap z.tp hv
  convert! hh using 2 <;> (try simp only [n,t]) <;> ring

def JV (v : ℝ) := v*first z.i z.n z.m v/(1+v)^2
def JVV (v : ℝ) := second z.i z.n z.m v/(1+v)^3
def JL (v : ℝ) := (4-z.m/(1+z.n*v))/v-1/(1+v)

theorem Qd (v : ℝ) : HasDerivAt z.Q (quadD z.n z.m v) v := by
  have h := hasDerivAt_id' v
  convert! ((((h.pow 2).const_mul (z.n^2)).add (h.const_mul (z.n*z.m))).add_const (z.i*(z.m-z.i))) using 1
  unfold quadD
  ring

theorem fd (v : ℝ) : HasDerivAt (first z.i z.n z.m) (firstD z.i z.n z.m v) v := by
  have h := hasDerivAt_id' v
  have hd : HasDerivAt (quadD z.n z.m) (2*z.n^2) v := by
    simpa only [mul_one] using! (h.const_mul (2*z.n^2)).add_const (z.n*z.m)
  convert! ((h.add_const 2).mul (z.Qd v)).add ((h.mul (h.const_add 1)).mul hd) using 1
  unfold firstD quad Q
  simp only [Pi.mul_apply]
  ring

theorem Jd (hv : 0 < v) : HasDerivAt z.J (z.JV v) v := by
  have h := hasDerivAt_id' v
  convert! (((h.pow 2).mul (z.Qd v)).div (h.const_add 1) (by positivity)) using 1
  unfold JV first quad Q
  simp only [Pi.mul_apply,Pi.pow_apply]
  ring

theorem Jdd (hv : 0 < v) : iteratedDeriv 2 z.J v=z.JVV v := by
  apply second_eq ((eventually_gt_nhds hv).mono fun _ hy => z.Jd hy)
  have h := hasDerivAt_id' v
  convert! (h.mul (z.fd v)).div ((h.const_add 1).pow 2) (pow_ne_zero _ (add_pos zero_lt_one hv).ne') using 1
  unfold JVV second
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

theorem Js (hv : 0 < v) : Strong (z.JL v) z.J v := by
  have hq := z.Qp hv
  have hn := z.np
  have hm := z.mp
  have hf : 0 < first z.i z.n z.m v := by
    unfold first quadD
    change 0 < (v+2)*z.Q v + _
    positivity
  refine ⟨by unfold J Q;fun_prop (disch := positivity),by unfold J;positivity,?_,?_⟩
  · rw [(z.Jd hv).deriv];unfold JV;positivity
  have hh : 3*z.J v*bend (z.JL v) z.J v-5*(deriv z.J v)^2 =
      v^2*check 1 z.i z.n z.m v/((1+z.n*v)*(1+v)^4) := by
    rw [bend,(z.Jd hv).deriv,z.Jdd hv]
    unfold JL J JV JVV check
    change 3*(v^2*quad z.i z.n z.m v/(1+v))*_ - _ = _
    field_simp
    ring
  rw [←sub_pos,hh]
  have := z.checked hv
  positivity

theorem Ud (hx : x < z.i) : HasDerivAt z.U (z.i/(z.i-x)^2) x := by
  have h := hasDerivAt_id' x
  convert! h.div (h.const_sub z.i) (sub_pos.mpr hx).ne' using 1
  ring

theorem Udd (hx : x < z.i) : iteratedDeriv 2 z.U x=2*z.i/(z.i-x)^3 := by
  have hn := (sub_pos.mpr hx).ne'
  apply second_eq ((eventually_lt_nhds hx).mono fun _ hy => z.Ud hy)
  convert! (hasDerivAt_const x z.i).div (((hasDerivAt_id' x).const_sub z.i).pow 2) (pow_ne_zero _ hn) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem JC (hx : 0 < x) (hi : x < z.i) : Strong (z.L x) (z.J ∘ z.U) x := by
  have hU : 0 < z.U x := div_pos hx (sub_pos.mpr hi)
  have hd := (sub_pos.mpr hi).ne'
  have hh := z.ip
  have h₁ : 0 < 1-x := by linarith only [hi,z.i1]
  refine (z.Js hU).comp (by unfold U;fun_prop (disch := assumption)) ?_ ?_
  · rw [(z.Ud hi).deriv];positivity
  have he : 1+z.U x=z.i/(z.i-x) := by unfold U;field_simp;ring
  have hf : 1+z.n*z.U x=z.i*(1-x)/(z.i-x) := by unfold U n;field_simp;ring
  rw [bend,z.Udd hi,(z.Ud hi).deriv,JL,he,hf,L,show x-z.i=-(z.i-x) by ring]
  unfold U
  field_simp
  ring

end FourCycles.Saddle.Middle.Model
