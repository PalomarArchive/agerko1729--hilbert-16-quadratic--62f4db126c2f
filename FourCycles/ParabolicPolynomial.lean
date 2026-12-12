module

public import FourCycles.ParabolicResidual

@[expose] public section

/-!
# Polynomial inequalities for the affine ratio

The indeterminate is the excess of an exponential over one.
Evaluate by Horner's rule. A nonnegative lower bound for
every partial evaluation at a rational left endpoint is a
certificate on the entire half-line. Integer arithmetic
checks the certificate inside the kernel.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set

namespace Poly

abbrev Row := List ℤ

def scale (k : ℤ) : Row → Row
  | [] => []
  | a::xs => k*a :: scale k xs

def plus : Row → Row → Row
  | [],ys => ys
  | xs,[] => xs
  | a::xs,b::ys => (a+b) :: plus xs ys

def times : Row → Row → Row
  | [],_ => []
  | a::xs,ys => plus (scale a ys) (0::times xs ys)

def xp : ℕ → Row
  | 0 => [1]
  | n+1 => plus (xp n) (0::xp n)

def pow : Row → ℕ → Row
  | _,0 => [1]
  | xs,n+1 => times xs (pow xs n)

def minus (a b : Row) := plus a (scale (-1) b)

structure Check where
  num : ℤ
  den : ℕ
  pass : Bool

def check (m n : ℕ) : Row → Check
  | [] => ⟨0,1,true⟩
  | a::xs =>
    let v := check m n xs
    let d := n*v.den
    let y := a*d+m*v.num
    ⟨y,d,v.pass && decide (0≤y)⟩

end Poly

noncomputable section

namespace Poly

def val (z : ℝ) : Row → ℝ
  | [] => 0
  | a::xs => a+z*val z xs

variable {m n : ℕ} {z : ℝ}

theorem certified (xs : Row) (hn : 0<n) (hz : (m:ℝ)≤n*z)
    (hc : (check m n xs).pass) : 0≤val z xs := by
  have hp : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hm : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hi : ∀ ys, (check m n ys).pass → 0<(check m n ys).den ∧
      0≤(check m n ys).num ∧ ((check m n ys).num:ℝ) ≤ (check m n ys).den*val z ys := by
    intro ys hh
    induction ys with
    | nil => simp [check,val]
    | cons a ys ih =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
      obtain ⟨ha,hb,hc⟩ := ih hh.1
      refine ⟨Nat.mul_pos hn ha,hh.2,?_⟩
      change ((a*↑(n*(check m n ys).den)+↑m*(check m n ys).num : ℤ):ℝ) ≤ _
      have hv := mul_le_mul hz hc (Int.cast_nonneg hb) (hm.trans hz)
      simp only [check,val,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
      nlinarith only [hv]
  obtain ⟨ha,hb,he⟩ := hi xs hc
  exact nonneg_of_mul_nonneg_right ((Int.cast_nonneg hb).trans he) (Nat.cast_pos.mpr ha)

theorem val_scale (k : ℤ) (xs : Row) : val z (scale k xs)=k*val z xs := by
  induction xs with
  | nil => simp [scale,val]
  | cons a xs ih => simp only [scale,val,Int.cast_mul,ih]; ring

theorem val_plus (xs ys : Row) : val z (plus xs ys)=val z xs+val z ys := by
  induction xs generalizing ys with
  | nil => simp [plus,val]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus,val]
    | cons b ys => simp only [plus,val,Int.cast_add,ih]; ring

theorem val_minus (xs ys : Row) : val z (minus xs ys)=val z xs-val z ys := by
  simp only [minus,val_plus,val_scale,Int.cast_neg,Int.cast_one]
  ring

theorem val_times (xs ys : Row) : val z (times xs ys)=val z xs*val z ys := by
  induction xs with
  | nil => simp [times,val]
  | cons a xs ih => simp only [times,val_plus,val_scale,val,Int.cast_zero,ih]; ring

theorem val_xp (n : ℕ) : val z (xp n)=(1+z)^n := by
  induction n with
  | zero => simp [xp,val]
  | succ n ih => simp only [xp,val_plus,val,Int.cast_zero,ih,pow_succ]; ring

theorem val_pow (xs : Row) (n : ℕ) : val z (pow xs n)=val z xs^n := by
  induction n with
  | zero => simp [pow,val]
  | succ n ih => simp only [pow,val_times,ih,pow_succ,mul_comm]

def outRow (r j : ℕ) := plus (scale (2*j) (xp (r+r)))
  (minus (scale (↑r-↑j) (xp (r-j))) (scale (r+j) (xp (r+j))))

def backRow (r j : ℕ) := plus [2*j]
  (minus (scale (↑r-↑j) (xp (r+j))) (scale (r+j) (xp (r-j))))

def lowRow (r j b : ℕ) :=
  minus (scale 23 (times (xp b) (backRow r j))) (scale 25 (outRow r j))

def numRow (r : ℕ) :=
  let x := [0,1]
  let y := [2,1]
  scale (4*r) (times x (plus (scale 15 (pow y 4))
    (plus (scale 5 (times (pow x 2) (pow y 2))) (scale 3 (pow x 4)))))

def denRow := scale 15 (pow [2,1] 5)

def bigRow (r j : ℕ) :=
  let a := outRow r j
  let b := backRow r j
  let top := times (numRow r) (times (xp r) (times (pow a 2) (times (pow b 2) (plus a b))))
  let left := times (xp (r+r)) (times (pow b 3) (minus (scale 2 b) a))
  let right := times (pow a 3) (minus (scale 2 a) b)
  minus top (times denRow (scale 3 (times (minus a b) (plus left right))))

structure Slope where
  r : ℕ
  j : ℕ
  pos : 0<j
  lt : j<r

namespace Slope
variable (s : Slope)

theorem hp : 0 < (s.j:ℝ) := Nat.cast_pos.mpr s.pos
theorem hq : (s.j:ℝ)<s.r := Nat.cast_lt.mpr s.lt
theorem hr : 0 < (s.r:ℝ) := s.hp.trans s.hq

def model : Ref where
  k := s.j/(2*(s.r:ℝ))
  nonneg := (div_pos s.hp (mul_pos (by norm_num) s.hr)).le
  small := by rw [div_lt_iff₀ (mul_pos (by norm_num) s.hr)]; linarith only [s.hq]

def excess (t : ℝ) := Real.exp (t/(2*s.r))-1

theorem xp_eq (t : ℝ) (b : ℕ) : val (s.excess t) (xp b)=Real.exp (b*(t/(2*s.r))) := by
  rw [val_xp,excess,add_sub_cancel,Real.exp_nat_mul]

theorem half (t : ℝ) : val (s.excess t) (xp s.r)=Real.exp (t/2) := by
  rw [s.xp_eq]
  congr 1
  field_simp [s.hr.ne']

theorem entire (t : ℝ) : val (s.excess t) (xp (s.r+s.r))=Real.exp (t/2)^2 := by
  rw [←s.half,val_xp,val_xp,pow_add,pow_two]

theorem rows (t : ℝ) :
    val (s.excess t) (outRow s.r s.j)=2*s.j*Real.exp (t/2)*s.model.A t ∧
    val (s.excess t) (backRow s.r s.j)=2*s.j*Real.exp (t/2)*s.model.B t := by
  have h₀ : s.model.k ≠ 0 := (div_pos s.hp (mul_pos (by norm_num) s.hr)).ne'
  have hp : val (s.excess t) (xp (s.r+s.j))=Real.exp (t/2)*Real.exp (s.model.k*t) := by
    rw [s.xp_eq,← Real.exp_add,Nat.cast_add]
    congr 1
    unfold model
    field_simp [s.hr.ne']
  have hm : val (s.excess t) (xp (s.r-s.j))=Real.exp (t/2)*Real.exp (-(s.model.k*t)) := by
    rw [s.xp_eq,← Real.exp_add,Nat.cast_sub s.lt.le]
    congr 1
    unfold model
    field_simp [s.hr.ne']; ring
  have he : 2*(s.r:ℝ)*s.model.k=s.j := by
    unfold model
    field_simp [s.hr.ne']
  simp only [outRow,backRow,val_minus,val_scale,val_plus,val,Int.cast_natCast,Int.cast_ofNat,
    Int.cast_mul,Int.cast_sub,Int.cast_add,mul_zero,add_zero,hp,hm,s.entire,
    Jacobi.Reference.A,Jacobi.Reference.B,Jacobi.Reference.E,Jacobi.Reference.C,
    Jacobi.Reference.S,ite_eq_right h₀,Real.cosh_eq,Real.sinh_eq]
  rw [←he]
  constructor <;> field_simp <;> ring

theorem low {t : ℝ} (ht : 0<t) (b : ℕ) (hb : 3*b=2*s.r)
    (hz : (m:ℝ)≤n*s.excess t) (hn : 0<n) (hc : (check m n (lowRow s.r s.j b)).pass) :
    Reject s.model t := by
  have hh := certified (lowRow s.r s.j b) hn hz hc
  have ha := s.rows t
  have he : (b:ℝ)*(t/(2*s.r))=t/3 := by
    have hv : 3*(b:ℝ)=2*s.r := by exact_mod_cast hb
    field_simp [s.hr.ne']
    linarith only [hv]
  simp only [lowRow,val_minus,val_scale,val_times,s.xp_eq,ha.1,ha.2,he,Int.cast_ofNat] at hh
  left
  rw [ratio,div_le_iff₀ (s.model.bpos ht)]
  unfold Dirichlet.low
  apply le_of_mul_le_mul_left _ (mul_pos s.hp (Real.exp_pos (t/2)))
  nlinarith only [hh]

end Slope
end Poly

namespace Poly

def logistic (s : ℝ) := (Real.exp s-1)/(Real.exp s+1)
def lower (s : ℝ) := 2*(logistic s+logistic s^3/3+logistic s^5/5)

theorem lower_d (s : ℝ) : HasDerivAt lower (1-logistic s^6) s := by
  have ha := Real.hasDerivAt_exp s
  have hv : HasDerivAt logistic ((1-logistic s^2)/2) s := by
    convert! ((ha.sub_const 1).div (ha.add_const 1) (by positivity)) using 1
    unfold logistic
    field_simp
    ring
  convert! ((hv.add ((hv.pow 3).div_const 3)).add ((hv.pow 5).div_const 5)).const_mul 2 using 1
  ring

theorem lower_le (s : ℝ) (hs : 0 ≤ s) : lower s ≤ s := by
  have hi := compare_le (a := lower) (c := id) hs (fun x _ => (lower_d x).differentiableAt)
    (fun _ _ => differentiableAt_id) (fun x _ => by rw [(lower_d x).deriv,deriv_id']; exact sub_le_self _ (by positivity))
  have hz : lower 0=0 := by norm_num [lower,logistic]
  simpa only [id_eq,hz,sub_zero] using hi

theorem Slope.num (s : Slope) (t : ℝ) :
    0 < val (s.excess t) denRow ∧
    val (s.excess t) (numRow s.r)=2*s.r*lower (t/(2*s.r))*val (s.excess t) denRow := by
  simp only [numRow,denRow,val_scale,val_plus,val_times,val_pow,val,
    Int.cast_ofNat,Int.cast_natCast,Int.cast_mul,Int.cast_one,Int.cast_zero,
    mul_one,mul_zero,add_zero,zero_add,Slope.excess,lower,logistic]
  rw [show 2+(Real.exp (t/(2*s.r))-1) = Real.exp (t/(2*s.r))+1 by ring]
  refine ⟨by positivity,?_⟩
  generalize_proofs
  field_simp
  ring

theorem Y_sign {N D E A B t : ℝ} (hd : 0<D) (he : 0<E) (ha : 0<A) (hb : 0<B)
    (hc : N≤t*D)
    (hi : 0 ≤ N*(E*(A^2*(B^2*(A+B)))) -
      D*(3*((A-B)*(E^2*(B^3*(2*B-A)) + A^3*(2*A-B))))) :
    Quarter.Y E (A/B) ≤ t := by
  have hp := mul_le_mul_of_nonneg_right hc (show 0≤E*(A^2*(B^2*(A+B))) by positivity)
  have heq : Quarter.Y E (A/B) =
      3*(A-B)*(E^2*B^3*(2*B-A)+A^3*(2*A-B))/(E*(A^2*(B^2*(A+B)))) := by
    unfold Quarter.Y
    field_simp
  rw [heq,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [hp,hi]

theorem Slope.big (s : Slope) {t : ℝ} {m n : ℕ} (ht : 0<t)
    (hz : (m:ℝ)≤n*s.excess t) (hn : 0<n) (hc : (check m n (bigRow s.r s.j)).pass) :
    Reject s.model t := by
  have hh := certified (bigRow s.r s.j) hn hz hc
  have ha := s.rows t
  have hp : 0<2*(s.j:ℝ)*Real.exp (t/2) := mul_pos (mul_pos (by norm_num) s.hp) (Real.exp_pos _)
  have hq : 0<2*(s.r:ℝ) := mul_pos (by norm_num) s.hr
  have hd := s.num t
  have hi : val (s.excess t) (numRow s.r) ≤ t*val (s.excess t) denRow := by
    rw [hd.2]
    apply mul_le_mul_of_nonneg_right _ hd.1.le
    rw [mul_comm]
    exact (le_div_iff₀ hq).mp (lower_le _ (div_pos ht hq).le)
  simp only [bigRow,val_scale,val_minus,val_plus,val_times,val_pow,s.half,s.entire,
    Int.cast_ofNat,ha.1,ha.2] at hh
  have hv := Y_sign hd.1 (Real.exp_pos _) (mul_pos hp (s.model.apos ht))
    (mul_pos hp (s.model.bpos ht)) hi hh
  rw [mul_div_mul_left _ _ hp.ne'] at hv
  exact Or.inr hv

end Poly

end
end FourCycles.Quarter.Parabolic.Dirichlet
