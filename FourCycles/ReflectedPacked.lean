module

public import FourCycles.PackedPolynomial
public import FourCycles.ReflectedCertificate
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Homogeneous sign test for the reflected shell (§7.3)

At M = 1 and L = mz the square has a zero at z = 2/(3+m).
Splitting at this point makes both homogenized tests nonnegative
coefficientwise, without any Pólya multiplier.
-/

noncomputable section
namespace FourCycles.One.Certificate.Reflected
open Packing
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ]
  [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 7] [OfNat R 10]
variable (p a t b l c e d : R)

def Bhom := p*l*b*d + a*b*c*e + (t+b)*p*c*d
def Khom := a*b*c*d + ((p+2*a)*e*b+(t-b)*p*d)*l
def Nhom := (c+l)*b*((t-b)*a*c*d+Khom p a t b l c e d) - l*(b-t)*(a*b*e+p*t*d)*c
def Ahom := (a*b*e+p*t*d)*(a+p)*Nhom p a t b l c e d -
  2*a*(b-t)*Bhom p a t b l c e d*Khom p a t b l c e d

def Q0hom := (a*b*c+(p*t+2*a*b)*l)*
  ((p+a)*a*b^2*c^2+(p+3*a)*t*(a*b+p*t)*l*c+(2*a^2*b+p*(p+3*a)*t)*b*l^2)
def Q1hom := a^3*b^2*c^3 +
  ((2*p+4*a)*a*b+(p^2+3*p*a+3*a^2)*t)*a*b*l*c^2 +
  ((3*p+4*a)*a^2*b^2+(p^3+4*p^2*a+7*p*a^2+10*a^3)*t*b+p*(3*p+7*a)*t^2*a)*l^2*c +
  (p+2*a)*(4*a^2*b+p*(p+4*a)*t)*b*l^3
def Q2hom := l*(p+2*a)*(a*b*c^2+((p+a)*b+2*t*a)*l*c+(p+2*a)*b*l^2)
def Qhom := Q0hom p a t b l c*d^2+Q1hom p a t b l c*b*(e-d)*d+
  Q2hom p a t b l c*a*b^2*(e-d)^2

def Thom := (Ahom p a t b l c e d)^2 +
  4*a*b*Bhom p a t b l c e d*(b-t)*(a+p)*(e-d)*Qhom p a t b l c e d

end

variable {p a t b l c e d : ℝ}

theorem homogeneous (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    target (p/a) (t/b) (l/c) (e/d) = Thom p a t b l c e d/(a^6*b^6*c^4*d^4) := by
  have hB : B (p/a) (t/b) (l/c) (e/d) = Bhom p a t b l c e d/(a*b*c*d) := by
    unfold B Bhom
    field_simp
    ring
  have hK : K (p/a) (t/b) (l/c) (e/d) = Khom p a t b l c e d/(a*b*c*d) := by
    unfold K Khom
    field_simp
    ring
  have hN : N (p/a) (t/b) (l/c) (e/d) = Nhom p a t b l c e d/(a*b^2*c^2*d) := by
    rw [N,hK,Nhom]
    field_simp
    ring
  have hQ₀ : Q₀ (p/a) (t/b) (l/c) = Q0hom p a t b l c/(a^3*b^3*c^3) := by
    unfold Q₀ Q0hom
    field_simp
  have hQ₁ : Q₁ (p/a) (t/b) (l/c) = Q1hom p a t b l c/(a^3*b^2*c^3) := by
    unfold Q₁ Q1hom
    field_simp
  have hQ₂ : Q₂ (p/a) (t/b) (l/c) = Q2hom p a t b l c/(a^2*b*c^3) := by
    unfold Q₂ Q2hom
    field_simp
  have hQ : Q (p/a) (t/b) (l/c) (e/d) = Qhom p a t b l c e d/(a^3*b^3*c^3*d^2) := by
    rw [Q,hQ₀,hQ₁,hQ₂,Qhom]
    field_simp
  rw [target,R,hN,hB,hK,hQ,Thom,Ahom]
  field_simp
  ring

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ]
  [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 7] [OfNat R 10]

def raw (n s b v w : R) :=
  let p := -(2+3*n)
  let a := 1+n
  let t := b+(1+2*n)*s
  let l := p*t-b*v
  let c := a*b
  Thom p a t b l c 1 (1+w) - (Ahom p a t b l c 1 1)^2 - w
end

private theorem test_lo : Poly.Test 90
    (raw (Poly.var (0 : Fin 4)) (Poly.var 1) (1+Poly.var 1) (Poly.var 2) (Poly.var 3)) := by
  decide +kernel

private theorem test_hi : Poly.Test 90
    (raw (Poly.var (0 : Fin 4)) (1+Poly.var 1) 1 (Poly.var 2) (Poly.var 3)) := by
  decide +kernel

private theorem eval_raw {k : ℕ} (x : Fin k → ℝ) (n s b v w : Poly k) :
    Poly.eval x (raw n s b v w) = raw (Poly.eval x n) (Poly.eval x s) (Poly.eval x b)
      (Poly.eval x v) (Poly.eval x w) := by
  simp only [raw,Thom,Ahom,Nhom,Bhom,Khom,Qhom,Q0hom,Q1hom,Q2hom,
    Poly.eval_add,Poly.eval_mul,Poly.eval_sub,Poly.eval_neg,Poly.eval_pow,Poly.eval_one,
    Poly.eval_ofNat]

private theorem from_raw {n s v w : ℝ} (hn : 0 < n) (hb : 0 < b) (hw : 0 < w)
    (h : 0 ≤ raw n s b v w) :
    let m := -(2+3*n)/(1+n)
    let z := 1+(1+2*n)*(s/b)
    0 < target m z (m*z-v/(1+n)) (1/(1+w)) := by
  dsimp only
  let p := -(2+3*n)
  let a := 1+n
  let t := b+(1+2*n)*s
  let l := p*t-b*v
  have ha : 0 < a := by unfold a; positivity
  have hz : 1+(1+2*n)*(s/b) = t/b := by unfold t; field_simp
  have hl : p/a*(t/b)-v/a = l/(a*b) := by unfold l; field_simp
  change 0 ≤ Thom p a t b l (a*b) 1 (1+w) - (Ahom p a t b l (a*b) 1 1)^2 - w at h
  have hm : 0 < Thom p a t b l (a*b) 1 (1+w) :=
    lt_of_lt_of_le hw ((sub_nonneg.mp h).trans (sub_le_self _ (sq_nonneg _)))
  change 0 < target (p/a) _ (p/a*_ - v/a) _
  rw [hz,hl,homogeneous ha.ne' hb.ne' (mul_pos ha hb).ne' (by positivity)]
  exact div_pos hm (by positivity)

theorem positive_mid {m z L M : ℝ} (hm : -3 < m) (hm' : m < -2) (hz : 1 < z)
    (hL : L ≤ m*z) (hM : 0 < M) (hM' : M < 1) : 0 < target m z L M := by
  let n := -(m+2)/(m+3)
  have ha : 0 < m+3 := by linarith
  have hn : 0 < n := div_pos (by linarith) ha
  have he : -(2+3*n)/(1+n) = m := by
    apply (div_eq_iff (by positivity)).mpr
    unfold n
    field_simp
    ring
  let y := (z-1)/(1+2*n)
  have hy : 0 < y := by unfold y; positivity
  let v := (m*z-L)*(1+n)
  have hv : 0 ≤ v := by unfold v; positivity
  let w := 1/M-1
  have hw : 0 < w := sub_pos.mpr ((lt_div_iff₀ hM).mpr (by simpa using hM'))
  have hw' : 1/(1+w) = M := by unfold w; field_simp; ring
  have hv' : m*z-v/(1+n) = L := by unfold v; field_simp; ring
  have hsym (u : ℝ) (hu : 0 ≤ u) : ∀ i : Fin 4, 0 ≤ ![n,u,v,w] i := by
    intro i
    fin_cases i <;> simp <;> positivity
  have main (s b : ℝ) (hb : 0 < b) (hy' : s/b = y) (h : 0 ≤ raw n s b v w) :
      0 < target m z L M := by
    have hz' : 1+(1+2*n)*(s/b) = z := by rw [hy']; unfold y; field_simp; ring
    simpa only [he,hz',hw',hv'] using from_raw hn hb hw h
  rcases lt_or_ge y 1 with hj | hj
  · let u := y/(1-y)
    have hu : 0 < u := div_pos hy (sub_pos.mpr hj)
    have ht : u/(1+u) = y := by
      apply (div_eq_iff (by positivity)).mpr
      unfold u
      field_simp [(sub_pos.mpr hj).ne']
      ring
    apply main u (1+u) (by positivity) ht
    simpa [eval_raw] using Poly.sound test_lo (hsym u hu.le)
  apply main (1+(y-1)) 1 zero_lt_one (by ring)
  simpa [eval_raw] using Poly.sound test_hi (hsym (y-1) (sub_nonneg.mpr hj))

theorem positive_below {m z L M : ℝ} (hm : m < -2) (hn : m ≠ -3) (hz : 1 < z)
    (hL : L ≤ m*z) (hM : 0 < M) (hM' : M < 1) : 0 < target m z L M := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact positive h hz hL hM hM'
  exact positive_mid h hm hz hL hM hM'

end FourCycles.One.Certificate.Reflected
