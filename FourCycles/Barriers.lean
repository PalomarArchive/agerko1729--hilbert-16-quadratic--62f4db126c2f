module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import FourCycles.Normal
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Polynomial barriers for the four auxiliary rational fields

The coefficients of the polynomial and of the proposed normal form are rounded
to a common denominator. We keep the field exact, and bound every coefficient
of the resulting error, including the errors from rounding the low orders.
-/

namespace FourCycles.Barriers
noncomputable section

/-- All entries of a homogeneous form share a denominator. Index `i`
corresponds to `u^(n-i) w^i`, where `w = v/K`. -/
abbrev Row := ℕ → ℤ

def ev : ℕ → Row → ℝ → ℝ → ℝ
  | 0, a, _, _ => a 0
  | n+1, a, u, w => u * ev n a u w + (a (n+1) : ℝ) * w ^ (n+1)

def weight : ℕ → Row → ℤ
  | 0, a => |a 0|
  | n+1, a => weight n a + |a (n+1)|

variable (n : ℕ) (a b : Row) (u w : ℝ)

theorem ev_succ : ev (n+1) a u w = u * ev n a u w + (a (n+1) : ℝ) * w^(n+1) := rfl

theorem weight_nonneg : 0 ≤ weight n a := by
  induction n with
  | zero => exact abs_nonneg _
  | succ n ih => exact add_nonneg ih (abs_nonneg _)

theorem ev_bound {r : ℝ} (hu : |u| ≤ r) (hw : |w| ≤ r) :
    |ev n a u w| ≤ (weight n a : ℝ) * r ^ n := by
  induction n with
  | zero => simp [ev, weight]
  | succ n ih =>
    simp only [ev, weight, Int.cast_add, Int.cast_abs]
    calc
      _ ≤ |u| * |ev n a u w| + |(a (n+1) : ℝ)| * |w| ^ (n+1) := by
        simpa only [abs_mul, abs_pow] using abs_add_le (u * ev n a u w) ((a (n+1) : ℝ) * w ^ (n+1))
      _ ≤ r * ((weight n a : ℝ) * r^n) + |(a (n+1) : ℝ)| * r^(n+1) :=
        add_le_add (mul_le_mul hu ih (abs_nonneg _) ((abs_nonneg _).trans hu))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw _) (abs_nonneg _))
      _ = _ := by ring

theorem ev_add : ev n (a + b) u w = ev n a u w + ev n b u w := by
  induction n with
  | zero => simp [ev]
  | succ n ih => rw [ev, ev, ev, ih, Pi.add_apply, Int.cast_add]; ring

def scale (k : ℤ) (c : Row) : Row := fun i => k * c i

theorem ev_scale (k : ℤ) : ev n (scale k a) u w = (k : ℝ) * ev n a u w := by
  induction n with
  | zero => simp [ev, scale]
  | succ n ih => rw [ev, ev, ih, scale, Int.cast_mul]; ring

theorem ev_congr (h : ∀ i ≤ n, a i = b i) : ev n a u w = ev n b u w := by
  induction n with
  | zero => simp only [ev, h 0 (by omega)]
  | succ n ih =>
    rw [ev, ev, ih (fun i hi => h i (by omega)), h (n+1) (by omega)]

/-- Multiplications by the coordinate variables. -/
def mu (n : ℕ) (a : Row) : Row := fun i => if i = n+1 then 0 else a i
def mw (a : Row) : Row
  | 0 => 0
  | i+1 => a i

theorem ev_mu : ev (n+1) (mu n a) u w = u * ev n a u w := by
  rw [ev, ev_congr n (mu n a) a u w (by intro i hi; simp [mu, show i ≠ n+1 by omega])]
  simp [mu]

theorem ev_mw : ev (n+1) (mw a) u w = w * ev n a u w := by
  induction n with
  | zero => simp [ev, mw, mul_comm]
  | succ n ih => rw [ev, ih, mw, ev]; ring

/-- Partial derivatives of a form of degree n+1. -/
def du (n : ℕ) (a : Row) : Row := fun i => ((n : ℤ)+1-i)*a i
def dw (a : Row) : Row := fun i => ((i : ℤ)+1)*a (i+1)

theorem ev_du_step : ev (n+1) (du (n+1) a) u w =
    ev (n+1) a u w + u * ev n (du n a) u w := by
  have hh : du (n+1) a = a + du n a := by
    funext i
    simp only [du, Pi.add_apply, Nat.cast_add, Nat.cast_one]
    ring
  rw [hh, ev_add, ev_succ n (du n a)]
  simp [du]

theorem ev_derivative {x y : ℝ → ℝ} {t dx dy : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => ev (n+1) a (x s) (y s))
      (ev n (du n a) (x t) (y t) * dx + ev n (dw a) (x t) (y t) * dy) t := by
  induction n with
  | zero =>
    convert! (hx.mul_const (a 0 : ℝ)).fun_add (hy.const_mul (a 1 : ℝ)) using 1 <;>
      first | rfl | (funext s; simp [ev]) | (simp [ev, du, dw]; ring)
  | succ n ih =>
    rw [ev_du_step, ev_succ n (dw a)]
    convert! (hx.fun_mul ih).fun_add ((hy.pow (n+1+1)).const_mul (a (n+1+1) : ℝ)) using 1
    simp [dw]
    ring

/-- The dynamics in (u,w), multiplied by the common positive denominator D. -/
structure Jet where
  D : ℤ
  nu : ℤ
  k : ℤ
  B : ℤ
  U₀ : ℤ
  U₁ : ℤ
  U₂ : ℤ := 0
  V₀ : ℤ
  V₁ : ℤ
  V₂ : ℤ

namespace Jet
variable (F : Jet)

def U : ℝ := F.U₀ * u^2 + F.U₁ * u * w + F.U₂ * w^2
def V : ℝ := F.V₀ * u^2 + F.V₁ * u * w + F.V₂ * w^2
def velU : ℝ := F.nu * u + F.k * w + F.U u w
def velW : ℝ := -F.B * u + F.nu * w + F.V u w

/-- Coefficients of the directional derivative of a degree n+1 form
along the linear and quadratic parts, respectively. -/
def L : Row :=
  scale F.nu (mu n (du n a)) + scale F.k (mw (du n a)) +
    scale (-F.B) (mu n (dw a)) + scale F.nu (mw (dw a))

def N : Row :=
  scale F.U₀ (mu (n+1) (mu n (du n a))) + scale F.U₁ (mw (mu n (du n a))) +
    scale F.U₂ (mw (mw (du n a))) +
    scale F.V₀ (mu (n+1) (mu n (dw a))) + scale F.V₁ (mw (mu n (dw a))) +
    scale F.V₂ (mw (mw (dw a)))

theorem ev_LN :
    ev (n+1) (F.L n a) u w + ev (n+1+1) (F.N n a) u w =
      ev n (du n a) u w * F.velU u w + ev n (dw a) u w * F.velW u w := by
  simp only [L, N, ev_add, ev_scale, ev_mu, ev_mw, velU, velW, U, V, Int.cast_neg]
  ring
end Jet

/-- A polynomial with an elliptic quadratic leading term. All polynomial
coefficients have the common denominator S. -/
structure Data extends Jet where
  S : ℤ
  J : ℤ
  terms : ℕ → Row
  c : ℕ → ℤ
  E : ℕ → ℤ

namespace Data
variable (A : Data)

def I : ℝ := u^2 + (A.J : ℝ)/A.S * w^2

def base : Row
  | 0 => 1
  | _ => 0

def Q : ℕ → Row
  | 0 => base
  | i+1 => scale A.S (mu (2*i+1) (mu (2*i) (Q i))) + scale A.J (mw (mw (Q i)))

theorem ev_Q (hS : (A.S : ℝ) ≠ 0) :
    ev (2*n) (A.Q n) u w = ((A.S : ℝ) * A.I u w)^n := by
  induction n with
  | zero => simp [Q, base, ev]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Q, ev_add, ev_scale, ev_scale, ev_mu,
      ev_mu, ev_mw, ev_mw, ih, pow_succ]
    have hi : (A.S : ℝ) * A.I u w = (A.S : ℝ)*u^2 + (A.J : ℝ)*w^2 := by
      unfold I
      field_simp
    rw [hi]
    ring

def p : ℕ → Row
  | 2 => A.Q 1
  | j => A.terms j

def P : ℝ := (ev 2 (A.p 2) u w + ev 3 (A.p 3) u w + ev 4 (A.p 4) u w +
    ev 5 (A.p 5) u w + ev 6 (A.p 6) u w + ev 7 (A.p 7) u w + ev 8 (A.p 8) u w) / A.S

def G : ℕ → Row
  | 2 => A.toJet.L 1 (A.p 2)
  | 9 => A.toJet.N 7 (A.p 8)
  | j => A.toJet.L (j-1) (A.p j) + A.toJet.N (j-2) (A.p (j-1))

def dot : ℝ := (ev 2 (A.G 2) u w + ev 3 (A.G 3) u w + ev 4 (A.G 4) u w +
    ev 5 (A.G 5) u w + ev 6 (A.G 6) u w + ev 7 (A.G 7) u w +
    ev 8 (A.G 8) u w + ev 9 (A.G 9) u w) / ((A.S : ℝ)*A.D)

theorem oriented_derivative {x y : ℝ → ℝ} {t s : ℝ}
    (hx : HasDerivAt x (s * (A.toJet.velU (x t) (y t) / A.D)) t)
    (hy : HasDerivAt y (s * (A.toJet.velW (x t) (y t) / A.D)) t) :
    HasDerivAt (fun z => A.P (x z) (y z)) (s * A.dot (x t) (y t)) t := by
  have h (j : ℕ) :
      HasDerivAt (fun z => ev (j+1) (A.p (j+1)) (x z) (y z))
        (s * ((ev (j+1) (A.toJet.L j (A.p (j+1))) (x t) (y t) +
          ev (j+1+1) (A.toJet.N j (A.p (j+1))) (x t) (y t)) / A.D)) t := by
    rw [Jet.ev_LN]
    convert! ev_derivative j (A.p (j+1)) hx hy using 1
    ring
  have hp := (((((((h 1).fun_add (h 2)).fun_add (h 3)).fun_add (h 4)).fun_add
     (h 5)).fun_add (h 6)).fun_add (h 7)).div_const (A.S : ℝ)
  convert! hp using 1
  simp only [dot, G, ev_add, Nat.reduceSub, Nat.reduceAdd, div_eq_mul_inv, mul_inv_rev]
  ring

theorem derivative {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A.toJet.velU (x t) (y t) / A.D) t)
    (hy : HasDerivAt y (A.toJet.velW (x t) (y t) / A.D) t) :
    HasDerivAt (fun z => A.P (x z) (y z)) (A.dot (x t) (y t)) t := by
  simpa only [one_mul] using A.oriented_derivative (x := x) (y := y) (t := t) (s := 1)
    (by simpa using hx) (by simpa using hy)

def target (j : ℕ) : Row :=
  if j%2=0 then scale (A.D * A.c (j/2) * A.S^(4-j/2)) (A.Q (j/2))
  else scale 0 base

def errorRow (j : ℕ) : Row := scale (A.S^4) (A.G j) + scale (-1) (A.target j)
def coeff (j : ℕ) : ℤ := if j%2=0 then A.c (j/2) else 0

theorem ev_errorRow {r : ℝ} (j : ℕ) (hj : j ≤ 9) (hS : (A.S : ℝ) ≠ 0)
    (hr : A.I u w = r^2) :
    ev j (A.errorRow j) u w =
      (A.S : ℝ)^4 * (ev j (A.G j) u w - A.D * (A.coeff j : ℝ) * r^j) := by
  simp only [errorRow, ev_add, ev_scale, Int.cast_pow, Int.cast_neg, Int.cast_one]
  by_cases hh : j%2=0
  · have he : j = 2*(j/2) := by omega
    have hq : ev j (A.Q (j/2)) u w = ((A.S : ℝ)*A.I u w)^(j/2) := by
      simpa only [← he] using A.ev_Q (j/2) u w hS
    simp only [target, coeff, hh, ↓reduceIte, ev_scale, Int.cast_mul, Int.cast_pow,
      hq, hr, mul_pow, ← pow_mul, ← he]
    have hp : (A.S : ℝ)^(4-j/2) * (A.S : ℝ)^(j/2) = (A.S : ℝ)^4 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [← hp]
    ring
  · simp [hh, target, coeff, ev_scale]

def cert (j : ℕ) : Prop := weight j (A.errorRow j) ≤ A.E j * A.D * A.S^4
  deriving Decidable

/-- Contribution of order j to the lower bound on the signed derivative
on a band with radii l ≤ r ≤ h. -/
def lower (s l h : ℝ) (j : ℕ) : ℝ :=
  min (s * A.coeff j * l^j) (s * A.coeff j * h^j) - A.E j * h^j

theorem term_lower {l h r s : ℝ} {j : ℕ} (hj : j ≤ 9) (hcert : A.cert j)
    (hs : |s| = 1) (hS : 0 < (A.S : ℝ)) (hD : 0 < (A.D : ℝ))
    (hl : 0 ≤ l) (hlr : l ≤ r) (hrh : r ≤ h)
    (hu : |u| ≤ r) (hw : |w| ≤ r) (hr : A.I u w = r^2) :
    (A.D : ℝ) * A.lower s l h j ≤ s * ev j (A.G j) u w := by
  have heq := A.ev_errorRow u w j hj hS.ne' hr
  have hweight : (weight j (A.errorRow j) : ℝ) ≤ (A.E j : ℝ) * A.D * (A.S : ℝ)^4 := by
    exact_mod_cast hcert
  have hb := ev_bound j (A.errorRow j) u w (hu.trans hrh) (hw.trans hrh)
  have hh : 0 ≤ h := hl.trans (hlr.trans hrh)
  have he := hb.trans (mul_le_mul_of_nonneg_right hweight (pow_nonneg hh j))
  rw [heq, abs_mul, abs_of_pos (pow_pos hS 4)] at he
  have hb' : |s * (ev j (A.G j) u w - A.D * (A.coeff j : ℝ) * r^j)| ≤ (A.D : ℝ)*A.E j*h^j := by
    rw [abs_mul, hs, one_mul]
    exact (mul_le_mul_iff_right₀ (pow_pos hS 4)).mp (by convert! he using 1; ring)
  have hm : min (s * (A.coeff j : ℝ)*l^j) (s * (A.coeff j : ℝ)*h^j) ≤ s * (A.coeff j : ℝ)*r^j := by
    rcases le_total 0 (s * (A.coeff j : ℝ)) with hp|hn
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlr _) hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (hl.trans hlr) hrh _) hn)
  have hm' := mul_le_mul_of_nonneg_left hm hD.le
  unfold lower
  linarith only [(abs_le.mp hb').1, hm']

def margin (s l h : ℝ) : ℝ :=
  A.lower s l h 2 + A.lower s l h 3 + A.lower s l h 4 +
  A.lower s l h 5 + A.lower s l h 6 + A.lower s l h 7 +
  A.lower s l h 8 + A.lower s l h 9

def small (j : ℕ) : Prop := weight j (A.p j) ≤ (if j = 3 then 1000000 else 1000000000000) * A.S
  deriving Decidable

/-- Finite integer inequalities. The denominator, ellipticity, nonlinear
terms, higher orders and error are all part of the certificate. -/
def Good : Prop :=
  0 < A.S ∧ 0 < A.D ∧ A.S ≤ A.J ∧ A.J ≤ 4 * A.S ∧
  A.D ≤ 10 * A.k ∧ A.D ≤ 10 * A.B ∧
  |A.U₀| + |A.U₁| + |A.U₂| + |A.V₀| + |A.V₁| + |A.V₂| ≤ 1000 * A.D ∧
  A.small 3 ∧ A.small 4 ∧ A.small 5 ∧ A.small 6 ∧ A.small 7 ∧ A.small 8 ∧
  A.cert 2 ∧ A.cert 3 ∧ A.cert 4 ∧ A.cert 5 ∧ A.cert 6 ∧ A.cert 7 ∧ A.cert 8 ∧ A.cert 9
  deriving Decidable

theorem axes (hA : A.Good) {r : ℝ} (hr : 0 ≤ r) (he : A.I u w = r^2) :
    |u| ≤ r ∧ |w| ≤ r ∧ r^2 ≤ 4 * (u^2 + w^2) := by
  have hS : 0 < (A.S : ℝ) := by exact_mod_cast hA.1
  have hJ : (A.S : ℝ) ≤ A.J := by exact_mod_cast hA.2.2.1
  have hK : (A.J : ℝ) ≤ 4 * A.S := by exact_mod_cast hA.2.2.2.1
  have hlo : 1 ≤ (A.J : ℝ) / A.S := (le_div_iff₀ hS).mpr (by simpa using hJ)
  have hup := (div_le_iff₀ hS).mpr hK
  have ha := mul_le_mul_of_nonneg_right hlo (sq_nonneg w)
  have hb := mul_le_mul_of_nonneg_right hup (sq_nonneg w)
  unfold I at he
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [sq_abs u, he, hr, ha, sq_nonneg w]
  · nlinarith only [sq_abs w, he, hr, ha, sq_nonneg u]
  · linarith only [he, hb, sq_nonneg u]

theorem band (hA : A.Good) {s l h r : ℝ} (hs : |s| = 1)
    (hm : 0 < A.margin s l h) (hl : 0 ≤ l) (hlr : l ≤ r) (hrh : r ≤ h)
    (hr : A.I u w = r^2) : 0 < s * A.dot u w := by
  obtain ⟨hu,hw,_⟩ := A.axes u w hA (hl.trans hlr) hr
  obtain ⟨hS,hD,_,_,_,_,_,_,_,_,_,_,_,a,b,c,d,e,f,g,k⟩ := hA
  have hS' : 0 < (A.S : ℝ) := by exact_mod_cast hS
  have hD' : 0 < (A.D : ℝ) := by exact_mod_cast hD
  have H {j : ℕ} (hj : j ≤ 9) (hc : A.cert j) :=
    A.term_lower u w hj hc hs hS' hD' hl hlr hrh hu hw hr
  unfold dot
  rw [← mul_div_assoc]
  refine div_pos ?_ (mul_pos hS' hD')
  have hsum := mul_pos hD' hm
  unfold margin at hsum
  linarith only [hsum, H (by decide) a, H (by decide) b, H (by decide) c,
    H (by decide) d, H (by decide) e, H (by decide) f, H (by decide) g, H (by decide) k]

def radial : ℝ := (2 * ev 2 (A.p 2) u w + 3 * ev 3 (A.p 3) u w + 4 * ev 4 (A.p 4) u w +
    5 * ev 5 (A.p 5) u w + 6 * ev 6 (A.p 6) u w + 7 * ev 7 (A.p 7) u w +
    8 * ev 8 (A.p 8) u w) / A.S

theorem ev_homogeneous (t : ℝ) :
    ev n a (t*u) (t*w) = t^n * ev n a u w := by
  induction n with
  | zero => simp [ev]
  | succ n ih => rw [ev, ev, ih, mul_pow]; ring

theorem radial_derivative :
    HasDerivAt (fun t => A.P (t*u) (t*w)) (A.radial u w) 1 := by
  have h (j : ℕ) : HasDerivAt (fun t => ev j (A.p j) (t*u) (t*w))
      (j * ev j (A.p j) u w) 1 := by
    simp only [ev_homogeneous]
    simpa using ((hasDerivAt_id' (1:ℝ)).pow j).mul_const (ev j (A.p j) u w)
  simpa only [P, radial, Nat.cast_ofNat] using
    (((((((h 2).fun_add (h 3)).fun_add (h 4)).fun_add (h 5)).fun_add
      (h 6)).fun_add (h 7)).fun_add (h 8)).div_const (A.S : ℝ)

def R : ℝ := 2/10^14

theorem estimates (hA : A.Good) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (he : A.I u w = r^2) :
    (999/1000)*r^2 < A.P u w ∧ A.P u w < (1001/1000)*r^2 ∧ 0 < A.radial u w := by
  obtain ⟨hu,hw,_⟩ := A.axes u w hA hr.le he
  obtain ⟨hS,_,_,_,_,_,_,a,b,c,d,e,f,_⟩ := hA
  have hS' : 0 < (A.S : ℝ) := by exact_mod_cast hS
  have hp : ev 2 (A.p 2) u w = (A.S : ℝ)*r^2 := by
    change ev (2*1) (A.Q 1) u w = _
    rw [A.ev_Q 1 u w hS'.ne', he, pow_one]
  have hr1 : r ≤ 1 := hrR.trans (by norm_num [R])
  have tiny : 1000000*r ≤ (1/100000:ℝ) := by unfold R at hrR; linarith
  have pos := mul_pos hS' (sq_pos_of_pos hr)
  have H {j : ℕ} (hj : 3 ≤ j) (hs : A.small j) :
      -(1/100000*(A.S:ℝ)*r^2) ≤ ev j (A.p j) u w ∧
      ev j (A.p j) u w ≤ 1/100000*(A.S:ℝ)*r^2 := by
    unfold small at hs
    apply abs_le.mp
    calc
      _ ≤ (weight j (A.p j) : ℝ) * r^j := ev_bound j (A.p j) u w hu hw
      _ ≤ 1000000*(A.S:ℝ)*r^3 := by
        by_cases he : j = 3
        · subst j
          simp only [↓reduceIte] at hs
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le 3)
          exact_mod_cast hs
        · rw [ite_eq_right he] at hs
          have hs' : (weight j (A.p j) : ℝ) ≤ 1000000000000 * (A.S : ℝ) := by exact_mod_cast hs
          have hj' := pow_le_pow_of_le_one hr.le hr1 (show 4 ≤ j by omega)
          have hh := mul_le_mul hs' hj' (pow_nonneg hr.le j) (by positivity)
          linarith only [hh,mul_le_mul_of_nonneg_right tiny
            (show 0 ≤ (A.S:ℝ)*r^3 by positivity),show 0 < (A.S:ℝ)*r^3 by positivity]
      _ ≤ 1/100000*(A.S:ℝ)*r^2 := by
        linarith only [mul_le_mul_of_nonneg_right tiny pos.le]
  obtain ⟨a1,a2⟩ := H (by decide) a
  obtain ⟨b1,b2⟩ := H (by decide) b
  obtain ⟨c1,c2⟩ := H (by decide) c
  obtain ⟨d1,d2⟩ := H (by decide) d
  obtain ⟨e1,e2⟩ := H (by decide) e
  obtain ⟨f1,f2⟩ := H (by decide) f
  unfold P radial
  rw [hp]
  refine ⟨(lt_div_iff₀ hS').mpr ?_, (div_lt_iff₀ hS').mpr ?_, div_pos ?_ hS'⟩
  · linarith only [pos,a1,b1,c1,d1,e1,f1]
  · linarith only [pos,a2,b2,c2,d2,e2,f2]
  · linarith only [pos,a1,b1,c1,d1,e1,f1]

theorem I_scale (x : ℝ) : A.I (x*u) (x*w) = x^2 * A.I u w := by unfold I; ring

theorem ray_continuous : Continuous (fun r => A.P (r*u) (r*w)) := by
  simp only [P, ev_homogeneous]
  fun_prop

theorem ray_derivative (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x => A.P (x*u) (x*w)) (A.radial (r*u) (r*w) / r) r := by
  have hd := A.radial_derivative (r*u) (r*w)
  have hh := hd.comp_of_eq r ((hasDerivAt_id' r).div_const r) (div_self hr).symm
  simpa only [Function.comp_def, ← mul_assoc, div_mul_cancel₀ _ hr, mul_one_div] using hh

theorem ray_increasing (hA : A.Good) (he : A.I u w = 1) :
    StrictMonoOn (fun r => A.P (r*u) (r*w)) (Set.Icc 0 R) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 R) (A.ray_continuous u w).continuousOn
  intro r hr
  rw [interior_Icc] at hr
  rw [(A.ray_derivative u w r hr.1.ne').deriv]
  have h := A.estimates (r*u) (r*w) hA hr.1 hr.2.le (by rw [I_scale, he, mul_one])
  exact div_pos h.2.2 hr.1

/-- Each level used by the four comparisons crosses every normalized ray
exactly once inside the small ellipse. -/
theorem ray_level (hA : A.Good) {t : ℝ} (ht : 0 < t) (htR : t ≤ R/2)
    (he : A.I u w = 1) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 R ∧ A.P (r*u) (r*w) = t^2 := by
  have hR : 0 < R := by norm_num [R]
  have lo : A.P (0*u) (0*w) < t^2 := by
    simp only [P, ev_homogeneous]
    norm_num
    positivity
  have hi : t^2 < A.P (R*u) (R*w) := by
    have h := A.estimates (R*u) (R*w) hA hR le_rfl (by rw [I_scale, he, mul_one])
    nlinarith only [ht, htR, h.1]
  obtain ⟨r,hr,heq⟩ := intermediate_value_Icc hR.le (A.ray_continuous u w).continuousOn
    ⟨lo.le,hi.le⟩
  refine ⟨r, ⟨⟨?_,?_⟩,heq⟩, ?_⟩
  · exact lt_of_le_of_ne hr.1 (fun e => by subst r; exact ne_of_lt lo heq)
  · exact lt_of_le_of_ne hr.2 (fun e => by subst r; exact ne_of_gt hi heq)
  · intro v hv
    exact (A.ray_increasing u w hA he).injOn ⟨hv.1.1.le,hv.1.2.le⟩ hr (hv.2.trans heq.symm)

/-- The nonlinear part of the angular numerator. -/
def cross : Row
  | 0 => A.V₀
  | 1 => A.V₁ - A.U₀
  | 2 => A.V₂ - A.U₁
  | _ => -A.U₂

theorem clockwise (hA : A.Good) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (he : A.I u w = r^2) :
    u * (A.toJet.velW u w / A.D) - w * (A.toJet.velU u w / A.D) < 0 := by
  obtain ⟨hu,hw,he'⟩ := A.axes u w hA hr.le he
  obtain ⟨_,hD,_,_,hk,hB,hUV,_⟩ := hA
  have hD' : 0 < (A.D : ℝ) := by exact_mod_cast hD
  have hk' : (A.D : ℝ) ≤ 10*(A.k:ℝ) := by exact_mod_cast hk
  have hB' : (A.D : ℝ) ≤ 10*(A.B:ℝ) := by exact_mod_cast hB
  have hwgt : weight 3 A.cross ≤ 1000 * A.D := by
    simp [weight, cross]
    linarith only [abs_sub A.V₁ A.U₀, abs_sub A.V₂ A.U₁, hUV]
  have hwgt' : (weight 3 A.cross : ℝ) ≤ 1000 * (A.D : ℝ) := by exact_mod_cast hwgt
  have hb := (le_abs_self (ev 3 A.cross u w)).trans
    ((ev_bound 3 A.cross u w hu hw).trans
      (mul_le_mul_of_nonneg_right hwgt' (pow_nonneg hr.le 3)))
  have hh : u * A.toJet.velW u w - w * A.toJet.velU u w =
      -(A.B:ℝ)*u^2 - (A.k:ℝ)*w^2 + ev 3 A.cross u w := by
    simp [Jet.velW, Jet.velU, Jet.U, Jet.V, ev, cross]
    ring
  have tiny : 1000*r < (1/40:ℝ) := by unfold R at hrR; linarith
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, hh]
  refine div_neg_of_neg_of_pos ?_ hD'
  linarith only [hb, mul_le_mul_of_nonneg_right hk' (sq_nonneg w),
    mul_le_mul_of_nonneg_right hB' (sq_nonneg u), mul_le_mul_of_nonneg_left he' hD'.le,
    mul_lt_mul_of_pos_right tiny (mul_pos hD' (sq_pos_of_pos hr))]

/-- Outward derivative sign on the part of a level inside the small ellipse. -/
def Outward (s t : ℝ) : Prop :=
  ∀ u w r : ℝ, 0 < r → r ≤ R → A.I u w = r^2 → A.P u w = t^2 → 0 < s*A.dot u w

theorem outward (hA : A.Good) {s t : ℝ} (hs : |s| = 1) (ht : 0 < t)
    (hm : 0 < A.margin s (99/100*t) (101/100*t)) : A.Outward s t := by
  intro u w r hr hrR he hp
  obtain ⟨hl,hu,_⟩ := A.estimates u w hA hr hrR he
  rw [hp] at hl hu
  apply A.band u w hA hs hm (by positivity) ?_ ?_ he
  · nlinarith only [hr, ht, hu]
  · nlinarith only [hr, ht, hl]
end Data
end
end FourCycles.Barriers
