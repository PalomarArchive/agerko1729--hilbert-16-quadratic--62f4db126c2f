module

public import FourCycles.ParabolicPolynomial

@[expose] public section

/-!
# Rational bounds for the exponential

The diagonal Padé fractions of orders two and three
give opposite signs in the first-order differential
equation. Eighth powers extend the estimates to the
compact duration range.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set

noncomputable section

variable {s t x y : ℝ}

namespace Pade

def a (x : ℝ) := 12+6*x+x^2
def b (x : ℝ) := 120+60*x+12*x^2+x^3

theorem ad (x : ℝ) : HasDerivAt a (6+2*x) x := by
  have hd := hasDerivAt_id' x
  convert! ((hd.const_mul 6).const_add 12).add (hd.pow 2) using 1
  ring

theorem bd (x : ℝ) : HasDerivAt b (60+24*x+3*x^2) x := by
  have hd := hasDerivAt_id' x
  convert! (((hd.const_mul 60).const_add 120).add ((hd.pow 2).const_mul 12)).add (hd.pow 3) using 1
  ring

theorem apos (x : ℝ) : 0<a x := by unfold a; nlinarith only [sq_nonneg (x+3)]
theorem bpos (hx : -2≤x) : 0<b x := by
  unfold b
  nlinarith only [hx,mul_nonneg (sq_nonneg x) (show 0≤2+x by linarith only [hx]),sq_nonneg (x+3)]

def test (f : ℝ → ℝ) (x : ℝ) := f x/f (-x)/Real.exp x

theorem test_d {f : ℝ → ℝ} {p q : ℝ} (h : HasDerivAt f p x) (k : HasDerivAt f q (-x)) (hv : f (-x)≠0) :
    HasDerivAt (test f) ((p*f (-x)+q*f x-f x*f (-x))/(f (-x)^2*Real.exp x)) x := by
  convert! (h.div (k.comp x (hasDerivAt_id' x).neg) hv).div (Real.hasDerivAt_exp x) (Real.exp_ne_zero _) using 1
  simp only [Function.comp_apply,Pi.div_apply]
  field_simp
  ring

theorem test_a (x : ℝ) : HasDerivAt (test a) (-x^4/(a (-x)^2*Real.exp x)) x := by
  convert! test_d (ad x) (ad (-x)) (apos _).ne' using 1
  congr 1
  unfold a
  ring

theorem test_b (hx : x≤2) : HasDerivAt (test b) (x^6/(b (-x)^2*Real.exp x)) x := by
  convert! test_d (bd x) (bd (-x)) (bpos (neg_le_neg hx)).ne' using 1
  congr 1
  unfold b
  ring

theorem lower' (hx : 0≤x) : a x/a (-x) ≤ Real.exp x := by
  have hi := gain_le (a := -test a) hx (fun s _ => (test_a s).neg.continuousAt.continuousWithinAt)
    (fun s _ => ⟨_,(test_a s).neg,by rw [neg_div,neg_neg]; positivity⟩)
  have hh : test a 0=1 := by norm_num [test,a]
  simp only [Pi.neg_apply,neg_le_neg_iff,hh] at hi
  exact (div_le_one (Real.exp_pos _)).mp hi

theorem upper' (hx : 0≤x) (hy : x≤2) : Real.exp x ≤ b x/b (-x) := by
  have hi := gain_le (a := test b) hx
    (fun s hs => (test_b (hs.2.trans hy)).continuousAt.continuousWithinAt)
    (fun s hs => ⟨_,test_b (hs.2.le.trans hy),by positivity⟩)
  have hh : test b 0=1 := by norm_num [test,b]
  rw [hh] at hi
  exact (one_le_div (Real.exp_pos _)).mp hi

def bot (x : ℝ) := (a (x/8)/a (-(x/8)))^8
def top (x : ℝ) := (b (x/8)/b (-(x/8)))^8

theorem eighth (x : ℝ) : Real.exp (x/8)^8=Real.exp x := by
  rw [←Real.exp_nat_mul]
  congr 1
  ring

theorem bot_pos (x : ℝ) : 0<bot x := pow_pos (div_pos (apos _) (apos _)) _

theorem lower (hx : 0≤x) : bot x≤Real.exp x := by
  rw [←eighth x]
  exact pow_le_pow_left₀ (div_pos (apos _) (apos _)).le (lower' (by positivity)) _

theorem upper (hx : 0≤x) (hy : x≤16) : Real.exp x≤top x := by
  rw [←eighth x]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (upper' (by positivity) (by linarith only [hy])) _

end Pade

theorem Poly.Slope.excess_le (s : Poly.Slope) (hx : 0≤x) (hy : x≤t) {m n : ℕ}
    (hb : (m:ℝ) ≤ n*(Pade.bot (x/(2*s.r))-1)) : (m:ℝ) ≤ n*s.excess t :=
  hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ((Pade.lower (by positivity)).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hy (by positivity)))) _) (Nat.cast_nonneg _))

def quot (x z : ℝ) := (z-1-x)/(1+(x-1)*z)
def qStar (x : ℝ) := quot x (Real.exp x)

theorem denom (hx : 0<x) : 0<1+(x-1)*Real.exp x := by
  have hv := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  rw [Real.exp_neg,←one_div,lt_div_iff₀ (Real.exp_pos _)] at hv
  linarith only [hv]

theorem quot_le (hx : 0<x) (hz : Real.exp x≤y) (hp : 0<1+(x-1)*y) :
    qStar x ≤ quot x y := by
  unfold qStar quot
  rw [div_le_div_iff₀ (denom hx) hp]
  nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg x)]

theorem qStar_d (hx : 0<x) :
    HasDerivAt qStar ((x^2*Real.exp x-(Real.exp x-1)^2)/(1+(x-1)*Real.exp x)^2) x := by
  have hd := Real.hasDerivAt_exp x
  have hf := hasDerivAt_id' x
  convert! ((hd.sub_const 1).sub hf).div (((hf.sub_const 1).mul hd).const_add 1) (denom hx).ne' using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  ring

theorem qStar_anti (hx : 0<x) (hy : x≤y) : qStar y≤qStar x := by
  have hi := gain_le (a := -qStar) hy
    (fun s hs => (qStar_d (hx.trans_le hs.1)).neg.continuousAt.continuousWithinAt)
    (fun s hs => by
      have hp := hx.trans hs.1
      have hl : s/2 ≤ Real.sinh (s/2) := Real.self_le_sinh_iff.mpr (by positivity)
      have he : Real.exp s=Real.exp (s/2)^2 := by rw [pow_two,←Real.exp_add]; congr 1; ring
      rw [Real.sinh_eq,Real.exp_neg] at hl
      field_simp at hl
      have ha : s*Real.exp (s/2) ≤ Real.exp s-1 := by rw [he]; nlinarith only [hl]
      have hd := pow_le_pow_left₀ (mul_nonneg hp.le (Real.exp_pos _).le) ha 2
      rw [mul_pow,←he] at hd
      exact ⟨_,(qStar_d hp).neg,neg_nonneg.mpr
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (sq_nonneg _))⟩)
  exact neg_le_neg_iff.mp hi

theorem Good.inverse_le {u : Data} (h : Good u) : 1/f u ≤ qStar (u.1/2) := by
  rw [f,one_div_div,E,div_le_iff₀ (Real.exp_pos _)]
  have hh := (quarter h.1).1
  unfold rStar at hh
  unfold qStar quot
  exact hh.trans_eq (by ring)

theorem Good.finverse {u : Data} (h : Good u) (ht : 2<u.1) : 1/f u ≤ 1/(u.1/2-1) := by
  refine h.inverse_le.trans ?_
  unfold qStar quot
  rw [div_le_div_iff₀ (denom (half_pos h.Tpos)) (by linarith only [ht])]
  nlinarith only [sq_nonneg u.1]

end
end FourCycles.Quarter.Parabolic.Dirichlet
