module

public import FourCycles.LeftJet
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Homogeneous rows of the left-wing sign tables (§7.2)

A batch stores denominator-cleared parameters for a horizontal
segment in η and a vertical segment in the relative shift r.
Each entry is checked by the sign-bit theorem in PackedPolynomial.
-/

namespace FourCycles.Source
open Packing
noncomputable section

structure Point (R : Type*) where
  M : R
  N : R
  a : R
  b : R
  r : R
  s : R
  e : R
  f : R

def Point.map (u : R → T) (p : Point R) : Point T :=
  ⟨u p.M,u p.N,u p.a,u p.b,u p.r,u p.s,u p.e,u p.f⟩

def Point.test (p : Point ℝ) (z : ℝ) := sign p.M p.N p.a p.b p.r (p.r-p.s) p.e p.f z

def Point.ok (p : Point ℝ) : Prop := ∀ z, 0 ≤ z → 0 < p.test z

theorem Point.good {p : Point ℝ} (h : p.ok) (hN : 0 < p.N) (hb : 0 < p.b)
    (hs : 0 < p.s) (hf : 0 < p.f) :
    Source.good (p.M/p.N) (p.a/p.b) (p.r/p.s) (p.e/p.f) :=
  good_of_sign hN hb hs hf rfl h

def Point.check (p : Point (Poly 4)) (large last : Bool) :=
  let z := Poly.var 3
  let weight := if large then (1+8*z)^8 else (1+5*z)^4
  let mark := if last then Poly.var 0 else 1
  weight*polySign p.M p.N p.a p.b p.r (p.r-p.s) p.e p.f z-mark

theorem eval_ite {n : ℕ} (u : Fin n → ℝ) (P : Prop) [Decidable P] (a b : Poly n) :
    Poly.eval u (if P then a else b) = if P then Poly.eval u a else Poly.eval u b := by
  split_ifs <;> rfl

theorem Point.sound {p : Point (Poly 4)} {large last : Bool} {k : ℕ}
    (h : Poly.Test k (p.check large last)) (u : Fin 4 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hv : last = true → 0 < u 0) : 0 < (p.map (Poly.eval u)).test (u 3) := by
  have he := Poly.sound h hu
  have hz := hu 3
  have h₁ : 0 < (if last then u 0 else (1:ℝ)) := by split_ifs with h; exact hv h; norm_num
  have h₂ : 0 ≤ (if large then (1+8*u 3)^8 else (1+5*u 3)^4) := by split_ifs <;> positivity
  apply pos_of_mul_pos_right _ h₂
  apply lt_of_lt_of_le h₁
  apply sub_nonneg.mp
  simpa only [Point.check,Point.map,Point.test,eval_ite,sign_eval,Poly.eval_sub,
    Poly.eval_add,Poly.eval_mul,Poly.eval_pow,Poly.eval_ofNat,Poly.eval_one,Poly.eval_var] using he

structure Band where
  lo : ℤ
  hi : ℤ
  base : ℤ
  last : Bool

def Band.M (b : Band) (x : ℝ) := (b.hi:ℝ)+(b.lo:ℝ)*x
def Band.N (b : Band) (x : ℝ) := (b.base:ℝ)*(1+x)
def Band.m (b : Band) (x : ℝ) := b.M x / b.N x
def Band.contains (b : Band) (m : ℝ) : Prop :=
  0 < (b.base:ℝ) ∧ b.lo < m*b.base ∧ m*b.base ≤ b.hi ∧ (b.last = true → m*b.base < b.hi)

theorem Band.param {b : Band} {m : ℝ} (hm : b.contains m) :
    ∃ s : ℝ, 0 ≤ s ∧ (b.last = true → 0 < s) ∧ 0 < b.N s ∧ b.m s = m := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm
  have he := sub_pos.mpr h₂
  let s := (b.hi-m*b.base)/(m*b.base-b.lo)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr h₃) he.le
  have hn : 0 < b.N s := by unfold N; positivity
  refine ⟨s,hs,fun h => div_pos (sub_pos.mpr (h₄ h)) he,hn,?_⟩
  rw [Band.m,div_eq_iff hn.ne']
  have hd : s*(m*b.base-b.lo)=b.hi-m*b.base := div_mul_cancel₀ _ he.ne'
  unfold N M
  linarith only [hd]

theorem vector_nonneg {s x y z : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∀ i : Fin 4, 0 ≤ ![s,x,y,z] i := by
  intro i
  fin_cases i <;> assumption

end
end FourCycles.Source
