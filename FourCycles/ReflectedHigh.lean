module

public import FourCycles.ReflectedPacked

@[expose] public section

/-!
# The reflected polynomial for power index above one (§7.3)

The two positive parameters in the hyperbolic comparison satisfy
0 < v < 1/(k²−1) and k v ≤ w. We use independent variables
v/(1/(k²−1)−v) and a positive multiple of w−k v. Splitting at
z=2/(3+m) makes the residual coefficient tests nonnegative.
-/

noncomputable section
namespace FourCycles.One.Certificate.Reflected
open Packing
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ]
  [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 7] [OfNat R 10]

def highRaw (n y f u s : R) :=
  let p := -(2+n)
  let a := 1+n
  let b := (1+2*n)*f
  let t := b+y
  let k := n*(2+n)
  let e := k*(1+u)
  let d := e+a*u+s
  Thom p a t b (p*t*(e+u)*d) (a*b*e^2) e d -
    (Ahom p a t b (p*t*k^2) (a*b*k^2) k k)^2 - n^34*u
end

private theorem high_test_lo : Poly.Test 128
    (highRaw (Poly.var (0 : Fin 4)) (Poly.var 1) (1+Poly.var 1) (Poly.var 2) (Poly.var 3)) := by
  decide +kernel

private theorem high_test_hi : Poly.Test 128
    (highRaw (Poly.var (0 : Fin 4)) (1+Poly.var 1) 1 (Poly.var 2) (Poly.var 3)) := by
  decide +kernel

private theorem eval_high {k : ℕ} (x : Fin k → ℝ) (n y f u s : Poly k) :
    Poly.eval x (highRaw n y f u s) = highRaw (Poly.eval x n) (Poly.eval x y) (Poly.eval x f)
      (Poly.eval x u) (Poly.eval x s) := by
  simp only [highRaw,Thom,Ahom,Nhom,Bhom,Khom,Qhom,Q0hom,Q1hom,Q2hom,
    Poly.eval_add,Poly.eval_mul,Poly.eval_sub,Poly.eval_neg,Poly.eval_pow,Poly.eval_one,Poly.eval_ofNat]

theorem high_positive {k z v w : ℝ} (hk : 1 < k) (hz : 1 < z)
    (hv : 0 < v) (hv' : (k^2-1)*v < 1) (hw : k*v ≤ w) :
    let m := -(k+1)/k
    0 < target m z (m*z*(1+v)*(1+w)) (1/(1+w)) := by
  let n := k-1
  have hn : 0 < n := sub_pos.mpr hk
  let K := n*(2+n)
  have heq : K = k^2-1 := by unfold K n; ring
  have hK : 0 < K := by unfold K; positivity
  rw [←heq] at hv'
  let u := K*v/(1-K*v)
  have hu : 0 < u := div_pos (mul_pos hK hv) (sub_pos.mpr hv')
  let e := K*(1+u)
  have he : 0 < e := by unfold e; positivity
  have he' : u = e*v := by
    unfold e u
    field_simp [(sub_pos.mpr hv').ne']
    ring
  let s := (w-k*v)*e
  have hs : 0 ≤ s := by unfold s; positivity
  let a := 1+n
  have ha : a = k := by unfold a n; ring
  let d := e+a*u+s
  have hd : d = e*(1+w) := by unfold d s; rw [ha,he']; ring
  have hw' : 0 < w := (mul_pos (zero_lt_one.trans hk) hv).trans_le hw
  have hd' : 0 < d := by rw [hd]; positivity
  let p := -(2+n)
  have hp : p = -(k+1) := by unfold p n; ring
  let Y := (1+2*n)*(z-1)
  have hY : 0 < Y := by unfold Y; positivity
  have hsym (t : ℝ) (ht : 0 ≤ t) : ∀ i : Fin 4, 0 ≤ ![n,t,u,s] i := by
    intro i
    fin_cases i <;> simp <;> positivity
  dsimp only
  have main (y f : ℝ) (hf : 0 < f) (hy : y = Y*f) (h : 0 ≤ highRaw n y f u s) :
      0 < target (-(k+1)/k) z (-(k+1)/k*z*(1+v)*(1+w)) (1/(1+w)) := by
    let b := (1+2*n)*f
    have hb : 0 < b := by unfold b; positivity
    let t := b+y
    have ht : t = b*z := by unfold t; rw [hy]; unfold b Y; ring
    let l := p*t*(e+u)*d
    let c := a*b*e^2
    have ha' : 0 < a := ha.symm ▸ zero_lt_one.trans hk
    have hc : 0 < c := by unfold c; positivity
    have hL : l/c = -(k+1)/k*z*(1+v)*(1+w) := by
      unfold l c
      rw [hp,ha,ht,he',hd]
      field_simp
    have hM : e/d = 1/(1+w) := by rw [hd]; field_simp
    have hz' : t/b = z := by rw [ht]; field_simp
    change 0 ≤ Thom p a t b l c e d - _^2 - n^34*u at h
    have hm : 0 < Thom p a t b l c e d :=
      lt_of_lt_of_le (mul_pos (pow_pos hn _) hu) ((sub_nonneg.mp h).trans (sub_le_self _ (sq_nonneg _)))
    have hc' : 0 < target (p/a) (t/b) (l/c) (e/d) := by
      rw [homogeneous ha'.ne' hb.ne' hc.ne' hd'.ne']
      exact div_pos hm (by positivity)
    rwa [hp,ha,hz',hL,hM] at hc'
  rcases lt_or_ge Y 1 with hj | hj
  · let t := Y/(1-Y)
    have ht : 0 < t := div_pos hY (sub_pos.mpr hj)
    have hy : t = Y*(1+t) := by unfold t; field_simp [(sub_pos.mpr hj).ne']; ring
    apply main t (1+t) (by positivity) hy
    simpa [eval_high] using Poly.sound high_test_lo (hsym t ht.le)
  apply main (1+(Y-1)) 1 zero_lt_one (by ring)
  simpa [eval_high] using Poly.sound high_test_hi (hsym (Y-1) (sub_nonneg.mpr hj))

end FourCycles.One.Certificate.Reflected
