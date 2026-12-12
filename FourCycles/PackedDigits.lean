module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Sign checks for integer coefficients in a large radix

The polynomial evaluation at a power of two represents a list
of signed coefficients. If the absolute coefficient bound fits
in half of one digit, a negative coefficient at the least
offending position would set the high bit of that digit.
-/

namespace FourCycles.Packing
open Finset

def radix (w : ℕ) := 2^(w+1)
def high (w : ℕ) := 2^w
def ones (w n : ℕ) := ((1 <<< ((w+1)*n))-1)/(radix w-1)
def mask (w n : ℕ) := ones w n*high w

theorem radix_eq (w : ℕ) : radix w = 2*high w := by rw [radix,high,pow_succ,mul_comm]
theorem high_pos (w : ℕ) : 0 < high w := Nat.two_pow_pos _
theorem radix_gt (w : ℕ) : high w < radix w := by rw [radix_eq]; have := high_pos w; omega
theorem radix_one (w : ℕ) : 1 < radix w := lt_of_le_of_lt (high_pos w) (radix_gt w)

theorem ones_rec (w n : ℕ) : ones w (n+1) = radix w*ones w n+1 := by
  let b := radix w
  let f : ℕ → ℕ := fun i => ∑ k ∈ range i, b^k
  have hb : 1 < b := radix_one w
  have he : ∀ i, f i*(b-1)+1=b^i := by
    intro i
    induction i with
    | zero => simp [f]
    | succ i ih =>
      have h₁ : f (i+1)=f i+b^i := sum_range_succ _ _
      rw [h₁,pow_succ,add_mul]
      have hh := Nat.sub_add_cancel hb.le
      nlinarith only [ih,congrArg (b^i*·) hh]
  have hu (i : ℕ) : ones w i = f i := by
    unfold ones
    rw [Nat.shiftLeft_eq,one_mul,pow_mul]
    change (b^i-1)/(b-1) = _
    rw [← he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
  rw [hu,hu]
  have hh := he n
  have h₁ : f (n+1)=f n+b^n := sum_range_succ _ _
  change f (n+1)=b*f n+1
  rw [h₁,← hh]
  nlinarith only [congrArg (f n*·) (Nat.sub_add_cancel hb.le)]

theorem mask_rec (w n : ℕ) : mask w (n+1) = radix w*mask w n+high w := by
  unfold mask
  rw [ones_rec]
  ring

theorem high_set (w n : ℕ) : (mask w (n+1)).testBit w = true := by
  rw [mask_rec,radix,Nat.testBit_two_pow_mul_add _ (radix_gt w),ite_eq_left (by omega)]
  exact Nat.testBit_two_pow_self

theorem shift_bits {w a : ℕ} (ha : a < radix w) (t i : ℕ) :
    (radix w*t+a).testBit (i+(w+1)) = t.testBit i := by
  rw [radix,Nat.testBit_two_pow_mul_add _ ha,ite_eq_right (by omega),Nat.add_sub_cancel]

def clearBits (w n : ℕ) (z : ℤ) : Prop := 0 ≤ z ∧ z.toNat &&& mask w n = 0
instance (w n : ℕ) (z : ℤ) : Decidable (clearBits w n z) := by unfold clearBits; infer_instance

theorem peel {w n : ℕ} {u v : ℤ} (hl : -(high w:ℤ) < u) (hu : u < high w)
    (ht : clearBits w (n+1) ((radix w:ℤ)*v+u)) : 0 ≤ u ∧ clearBits w n v := by
  have hb : (radix w:ℤ) = 2*high w := by rw [radix_eq,Nat.cast_mul,Nat.cast_ofNat]
  have hp : (0:ℤ) < high w := by exact_mod_cast high_pos w
  have hv : 0 ≤ v := by
    by_contra! hc
    have he := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) (by positivity : (0:ℤ) ≤ radix w)
    linarith only [ht.1,he,hb,hp,hu]
  have he {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ((radix w:ℤ)*b+a).toNat = radix w*b.toNat+a.toNat := by
    rw [Int.toNat_add (by positivity) ha,Int.toNat_mul (by positivity) hb,Int.toNat_natCast]
  have hw : 0 ≤ u := by
    by_contra! hc
    have hv' : 0 ≤ v-1 := by
      by_contra! hy
      have hh : v=0 := by omega
      have hh' := ht.1
      rw [hh,mul_zero,zero_add] at hh'
      exact hc.not_ge hh'
    let a := (radix w:ℤ)+u
    have ha : (high w:ℤ) ≤ a := by unfold a; omega
    have ha' : a < (radix w:ℤ) := by unfold a; omega
    have hua : high w ≤ a.toNat := by omega
    have huv : a.toNat < radix w := by omega
    have hy := congrArg (fun x : ℕ => x.testBit w) ht.2
    have hid : (radix w:ℤ)*v+u=(radix w:ℤ)*(v-1)+a := by unfold a; ring
    rw [hid,he (by omega) hv',Nat.testBit_and,high_set] at hy
    rw [radix,Nat.testBit_two_pow_mul_add _ huv,ite_eq_left (by omega),
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hua huv] at hy
    simp at hy
  refine ⟨hw,hv,?_⟩
  have ha : u.toNat < radix w := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  have hy := congrArg (fun x : ℕ => x.testBit (i+(w+1))) ht.2
  rw [he hw hv,mask_rec,Nat.testBit_and,shift_bits ha,shift_bits (radix_gt w)] at hy
  simpa only [Nat.testBit_and,Nat.zero_testBit] using hy

theorem unpack (w n : ℕ) (c : ℕ → ℤ)
    (hc : ∀ i < n, |c i| < (high w:ℤ))
    (h : clearBits w n (∑ i ∈ range n, (radix w:ℤ)^i*c i)) : ∀ i < n, 0 ≤ c i := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ'] at h
    simp only [pow_succ',pow_zero,one_mul,mul_assoc,← mul_sum] at h
    obtain ⟨h₁,h₂⟩ := peel (abs_lt.mp (hc 0 (by omega))).1 (abs_lt.mp (hc 0 (by omega))).2 h
    intro i hi
    cases i with
    | zero => exact h₁
    | succ i => exact ih (fun j => c (j+1)) (fun j hj => hc _ (by omega)) h₂ i (by omega)

end FourCycles.Packing
