module

public import FourCycles.PackedDigits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Kronecker substitution with degree and coefficient bounds -/

namespace FourCycles.Packing
open Finset

abbrev Word (n : ℕ) := Fin n → ℕ
def unit {n : ℕ} (i : Fin n) : Word n := fun k => if i = k then 1 else 0

def address : {n : ℕ} → Word n → Word n → ℕ
  | 0, _, _ => 0
  | _+1, D, a => a 0+(D 0+1)*address (Fin.tail D) (Fin.tail a)

variable {n : ℕ} {D u v : Word n}

theorem address_mono (h : u ≤ v) : address D u ≤ address D v := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [address,address]
    exact Nat.add_le_add (h 0) (Nat.mul_le_mul_left _ (ih (fun i => h i.succ)))

theorem address_zero (D : Word n) : address D 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0+(D 0+1)*address (Fin.tail D) 0=0
    rw [ih,mul_zero,add_zero]

theorem address_add (D u v : Word n) : address D (u+v) = address D u+address D v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [address,address,address,show Fin.tail (u+v)=Fin.tail u+Fin.tail v from rfl,ih]
    simp only [Pi.add_apply]
    ring

theorem address_inj (hu : u ≤ D) (hv : v ≤ D) (he : address D u = address D v) : u=v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [address,address] at he
    have hu' : u 0 < D 0+1 := Nat.lt_succ_of_le (hu 0)
    have hv' : v 0 < D 0+1 := Nat.lt_succ_of_le (hv 0)
    have h := congrArg (fun i => i%(D 0+1)) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu',Nat.mod_eq_of_lt hv'] at h
    have ht : address (Fin.tail D) (Fin.tail u)=address (Fin.tail D) (Fin.tail v) := by
      rw [h] at he
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he)
    have hvu : Fin.tail u=Fin.tail v := ih (fun i => hu i.succ) (fun i => hv i.succ) ht
    funext i
    exact Fin.cases h (fun j => congrFun hvu j) i

inductive Poly (n : ℕ) where
  | const (z : ℤ)
  | var (i : Fin n)
  | add (p q : Poly n)
  | mul (p q : Poly n)
  | neg (p : Poly n)

namespace Poly
instance : Add (Poly n) := ⟨add⟩
instance : Mul (Poly n) := ⟨mul⟩
instance : Neg (Poly n) := ⟨neg⟩
instance : Sub (Poly n) := ⟨fun p q => add p (neg q)⟩
instance (k : ℕ) : OfNat (Poly n) k := ⟨const k⟩

def power (p : Poly n) : ℕ → Poly n
  | 0 => 1
  | k+1 => power p k*p
instance : Pow (Poly n) ℕ := ⟨power⟩

def degree : Poly n → Word n
  | .const _ => 0
  | .var i => unit i
  | .add p q => fun i => max (degree p i) (degree q i)
  | .mul p q => degree p + degree q
  | .neg p => degree p

def norm : Poly n → ℕ
  | .const a => a.natAbs
  | .var _ => 1
  | .add p q => norm p + norm q
  | .mul p q => norm p * norm q
  | .neg p => norm p

def eval {R : Type*} [CommRing R] (x : Fin n → R) : Poly n → R
  | .const a => a
  | .var i => x i
  | .add p q => eval x p+eval x q
  | .mul p q => eval x p*eval x q
  | .neg p => -eval x p

def code (w : ℕ) (D : Word n) (i : Fin n) : ℤ :=
  Int.ofNat (1 <<< ((w+1)*address D (unit i)))

theorem code_eq (w : ℕ) (D : Word n) (i : Fin n) :
    code w D i = (radix w:ℤ)^address D (unit i) := by
  unfold code
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  exact Nat.cast_pow _ _

def Term : Poly n → Type
  | .const _ => Unit
  | .var _ => Unit
  | .add p q => Term p ⊕ Term q
  | .mul p q => Term p × Term q
  | .neg p => Term p

noncomputable instance terms (p : Poly n) : Fintype (Term p) := by
  induction p <;> unfold Term <;> infer_instance

def coeff : (p : Poly n) → Term p → ℤ
  | .const a, _ => a
  | .var _, _ => 1
  | .add p q, t => Sum.elim (coeff p) (coeff q) t
  | .mul p q, t => coeff p t.1 * coeff q t.2
  | .neg p, t => -coeff p t

def word : (p : Poly n) → Term p → Word n
  | .const _, _ => 0
  | .var i, _ => unit i
  | .add p q, t => Sum.elim (word p) (word q) t
  | .mul p q, t => word p t.1 + word q t.2
  | .neg p, t => word p t

theorem word_le (p : Poly n) (t : Term p) : word p t ≤ degree p := by
  induction p with
  | const => exact le_rfl
  | var => exact le_rfl
  | neg p ih => exact ih t
  | mul p q ih jh => exact fun i => add_le_add (ih t.1 i) (jh t.2 i)
  | add p q ih jh =>
    cases t with
    | inl a => exact fun i => (ih a i).trans (le_max_left _ _)
    | inr b => exact fun i => (jh b i).trans (le_max_right _ _)

theorem expansion {R : Type*} [CommRing R] (x : Fin n → R)
    (f : Word n → R) (hf : f 0=1) (hg : ∀ i, f (unit i)=x i)
    (hm : ∀ u v, f (u+v)=f u*f v) (p : Poly n) :
    eval x p = ∑ t : Term p, f (word p t)*(coeff p t:R) := by
  induction p with
  | const a =>
    change (a:R)=∑ _ : Unit, f 0*(a:R)
    simp [hf]
  | var i =>
    change x i=∑ _ : Unit, f (unit i)*((1:ℤ):R)
    simp [hg]
  | neg p ih =>
    change -eval x p=∑ t : Term p, f (word p t)*((-coeff p t:ℤ):R)
    simp only [ih,Int.cast_neg,mul_neg,sum_neg_distrib]
  | add p q ih jh =>
    change eval x p+eval x q = ∑ t : Term p ⊕ Term q,
      f (Sum.elim (word p) (word q) t)*((Sum.elim (coeff p) (coeff q) t:ℤ):R)
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ih,jh]
  | mul p q ih jh =>
    change eval x p*eval x q = ∑ t : Term p × Term q,
      f (word p t.1+word q t.2)*((coeff p t.1*coeff q t.2:ℤ):R)
    rw [Fintype.sum_prod_type,ih,jh,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [hm,Int.cast_mul]
    ring

theorem norm_eq (p : Poly n) : (norm p:ℤ)=∑ t : Term p, |coeff p t| := by
  induction p with
  | const a =>
    change (a.natAbs:ℤ)=∑ _ : Unit, |a|
    simp
  | var i =>
    change (1:ℤ)=∑ _ : Unit, |(1:ℤ)|
    simp
  | neg p ih =>
    change (norm p:ℤ)=∑ t : Term p, |-coeff p t|
    simp only [abs_neg,ih]
  | add p q ih jh =>
    change ((norm p+norm q:ℕ):ℤ) = ∑ t : Term p ⊕ Term q,
      |Sum.elim (coeff p) (coeff q) t|
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Nat.cast_add,ih,jh]
  | mul p q ih jh =>
    change ((norm p*norm q:ℕ):ℤ) = ∑ t : Term p × Term q, |coeff p t.1*coeff q t.2|
    rw [Fintype.sum_prod_type,Nat.cast_mul,ih,jh,sum_mul]
    simp only [mul_sum,abs_mul]

noncomputable def grouped (p : Poly n) (D : Word n) (k : ℕ) :=
  ∑ t : Term p, if address D (word p t)=k then coeff p t else 0

theorem grouped_le (p : Poly n) (D : Word n) (k : ℕ) : |grouped p D k| ≤ (norm p:ℤ) := by
  unfold grouped
  rw [norm_eq]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro t _
  split_ifs <;> simp

theorem collect {R : Type*} [CommRing R] (p : Poly n) (D : Word n)
    (hD : p.degree ≤ D) (f : ℕ → R) :
    ∑ k ∈ range (address D D+1), f k*(grouped p D k:R) =
      ∑ t : Term p, f (address D (word p t))*(coeff p t:R) := by
  simp only [grouped,Int.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have hk : address D (word p t) ∈ range (address D D+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (address_mono ((word_le p t).trans hD)))
  rw [sum_eq_single (address D (word p t))]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj.symm,Int.cast_zero,mul_zero]
  exact fun h => (h hk).elim

theorem packed_eq (w : ℕ) (p : Poly n) (D : Word n) (hD : p.degree ≤ D) :
    eval (code w D) p = ∑ k ∈ range (address D D+1), (radix w:ℤ)^k*grouped p D k := by
  have he := collect p D hD (fun k => (radix w:ℤ)^k)
  simp only [Int.cast_id] at he
  rw [he]
  exact expansion (code w D) (fun v => (radix w:ℤ)^address D v)
    (by simp only [address_zero,pow_zero]) (fun i => (code_eq w D i).symm)
    (by intro u v; simp only [address_add,pow_add]) p

noncomputable def decode (D : Word n) (k : ℕ) : Word n := by
  classical
  exact if h : ∃ v, v ≤ D ∧ address D v=k then h.choose else 0

theorem decode_address (h : u ≤ D) : decode D (address D u) = u := by
  have hv : ∃ v, v ≤ D ∧ address D v=address D u := ⟨u,h,rfl⟩
  rw [decode,dif_pos hv]
  exact address_inj hv.choose_spec.1 h hv.choose_spec.2

noncomputable def mon (x : Fin n → ℝ) (u : Word n) := ∏ i, x i ^ u i

theorem mon_unit (x : Fin n → ℝ) (i : Fin n) : mon x (unit i)=x i := by
  unfold mon unit
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  simp

theorem real_eq (x : Fin n → ℝ) (p : Poly n) (D : Word n) (hD : p.degree ≤ D) :
    eval x p=∑ k ∈ range (address D D+1), mon x (decode D k)*(grouped p D k:ℝ) := by
  rw [collect p D hD (fun k => mon x (decode D k))]
  have h := expansion x (mon x) (by simp [mon]) (mon_unit x)
    (by intro u v; simp only [mon,Pi.add_apply,pow_add,prod_mul_distrib]) p
  rw [h]
  apply sum_congr rfl
  intro t _
  rw [decode_address ((word_le p t).trans hD)]

/-- Kernel-checkable positivity certificate. -/
def Test (w : ℕ) (p : Poly n) : Prop :=
  p.norm < high w ∧ clearBits w (address p.degree p.degree+1) (eval (code w p.degree) p)

instance (w : ℕ) (p : Poly n) : Decidable (Test w p) := by unfold Test; infer_instance

theorem sound {p : Poly n} {w : ℕ} (h : Test w p) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval x p := by
  let D := p.degree
  have hv : (p.norm:ℤ) < high w := by exact_mod_cast h.1
  have hc := h.2
  rw [packed_eq w p D le_rfl] at hc
  have hs := unpack w (address D D+1) (grouped p D) (fun j _ => (grouped_le p D j).trans_lt hv) hc
  rw [real_eq x p D le_rfl]
  apply sum_nonneg
  intro k hk
  have he : (0:ℝ) ≤ (grouped p D k:ℝ) := by exact_mod_cast hs k (mem_range.mp hk)
  exact mul_nonneg (prod_nonneg (fun i _ => pow_nonneg (hx i) _)) he

variable {R : Type*} [CommRing R] (x : Fin n → R) (p q : Poly n)
@[simp] theorem eval_add : eval x (p+q)=eval x p+eval x q := rfl
@[simp] theorem eval_sub : eval x (p-q)=eval x p-eval x q := by rw [sub_eq_add_neg]; rfl
@[simp] theorem eval_mul : eval x (p*q)=eval x p*eval x q := rfl
@[simp] theorem eval_neg : eval x (-p)= -eval x p := rfl
@[simp] theorem eval_var (i : Fin n) : eval x (var i)=x i := rfl
@[simp] theorem eval_const (a : ℤ) : eval x (const a)=(a:R) := rfl
@[simp] theorem eval_num (k : ℕ) : eval x (OfNat.ofNat k)=(k:R) := by exact Int.cast_natCast _
@[simp] theorem eval_one : eval x 1 = 1 := Int.cast_one
@[simp] theorem eval_zero : eval x 0 = 0 := Int.cast_zero
@[simp] theorem eval_ofNat (k : ℕ) [k.AtLeastTwo] : eval x (ofNat(k)) = ofNat(k) :=
  Int.cast_ofNat _
@[simp] theorem eval_pow (k : ℕ) : eval x (p^k)=eval x p^k := by
  induction k with
  | zero => change eval x 1=_; simp
  | succ k ih => change eval x (p^k*p)=_; rw [eval_mul,ih,pow_succ]

end Poly
end FourCycles.Packing
