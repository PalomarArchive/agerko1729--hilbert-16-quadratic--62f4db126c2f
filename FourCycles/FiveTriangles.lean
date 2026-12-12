module

public import FourCycles.PackedPolynomial
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The five triangles for the two force slopes (§§7.1 and 7.3)

The common vertex is (2,2) in the (6a,6b) plane.
Nonnegative barycentric weights cover the closed domain.
-/

noncomputable section
namespace FourCycles.Triangles

open Packing

section
variable {R : Type} [Add R] [Mul R] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 6]

def A (i : Fin 5) (u v w : R) :=
  match i.val with
  | 0 => 2*u+2*w
  | 1 => 2*u+2*v+3*w
  | 2 => 2*u+3*v+6*w
  | 3 => 2*u+6*v+4*w
  | _ => 2*u+4*v+3*w

def B (i : Fin 5) (u v w : R) :=
  match i.val with
  | 3 => 2*u+2*w
  | 4 => 2*u+2*v+3*w
  | _ => 2*u

end

theorem cover {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (hs : a+b ≤ 1) :
    ∃ (i : Fin 5) (u v w : ℝ), 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w = 1 ∧
      A i u v w = 6*a ∧ B i u v w = 6*b := by
  rcases le_total (3*a) 1 with h₁ | h₁
  · refine ⟨0,3*b,1-3*a,3*(a-b),?_,?_,?_,?_,?_,?_⟩ <;> (try simp [A,B]) <;> linarith
  rcases le_total (2*a+b) 1 with h₂ | h₂
  · refine ⟨1,3*b,3-6*a-3*b,6*a-2,?_,?_,?_,?_,?_,?_⟩ <;> (try simp [A,B]) <;> linarith
  rcases le_total (a+2*b) 1 with h₃ | h₃
  · refine ⟨2,3*b,2-2*a-4*b,2*a+b-1,?_,?_,?_,?_,?_,?_⟩ <;> (try simp [A,B]) <;> linarith
  rcases le_total (3*b) 1 with h₄ | h₄
  · refine ⟨3,3*(1-a-b),1-3*b,3*a+6*b-3,?_,?_,?_,?_,?_,?_⟩ <;> (try simp [A,B]) <;> linarith
  refine ⟨4,3*(1-a-b),3*(a-b),6*b-2,?_,?_,?_,?_,?_,?_⟩ <;> (try simp [A,B]) <;> linarith

@[simp] theorem eval_A {k : ℕ} (x : Fin k → ℝ) (i : Fin 5) (u v w : Poly k) :
    Poly.eval x (A i u v w) = A i (Poly.eval x u) (Poly.eval x v) (Poly.eval x w) := by
  fin_cases i <;> simp [A]

@[simp] theorem eval_B {k : ℕ} (x : Fin k → ℝ) (i : Fin 5) (u v w : Poly k) :
    Poly.eval x (B i u v w) = B i (Poly.eval x u) (Poly.eval x v) (Poly.eval x w) := by
  fin_cases i <;> simp [B]

section
variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ]
  [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 6]

def I (a b c M T : R) := a*(T*c+(2*M-T)*b)*(c-3*b)^2
def L (a b c M T : R) := 4*(T+M)*(a-b)^2*(c-a-b)*c
def S (a b c M T r : R) :=
  r*(T+r)*I a b c M T + T*(T+r)*I b a c M T - r*T*L a b c M T
end

private def test (i : Fin 5) :=
  let u := Poly.var (0 : Fin 5)
  let v := Poly.var 1
  let w := Poly.var 2
  let n := Poly.var 3
  let s := Poly.var 4
  S (A i u v w) (B i u v w) (6*(u+v+w)) (1+n) (2+n) (1+n+s)

private theorem tested (i : Fin 5) : Poly.Test 45 (test i) := by
  fin_cases i <;> decide +kernel

theorem middle {a b k r : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (hs : a+b ≤ 1)
    (hk : 1/2 ≤ k) (hk' : k < 1) (hr : k ≤ r) : 0 ≤ S a b 1 k 1 r := by
  obtain ⟨i,u,v,w,hu,hv,hw,hs',ha',hb'⟩ := cover hb ha hs
  let n := (2*k-1)/(1-k)
  have hn : 0 ≤ n := div_nonneg (by linarith) (sub_nonneg.mpr hk'.le)
  let s := (r-k)*(2+n)
  have hs₀ : 0 ≤ s := by unfold s; positivity
  have hk₀ : 1+n = k*(2+n) := by unfold n; field_simp [(sub_pos.mpr hk').ne']; ring
  have hr₀ : 1+n+s = r*(2+n) := by unfold s; rw [hk₀]; ring
  have hx : ∀ j : Fin 5, 0 ≤ ![u,v,w,n,s] j := by intro j; fin_cases j <;> simp <;> assumption
  have ht : 0 ≤ S (6*a) (6*b) 6 (1+n) (2+n) (1+n+s) := by
    simpa [test,S,I,L,ha',hb',hs'] using Poly.sound (tested i) hx
  rw [hr₀,hk₀] at ht
  have he (T : ℝ) : S (6*a) (6*b) 6 (k*T) T (r*T) = 6^4*T^3*S a b 1 k 1 r := by
    unfold S I L
    ring
  rw [he] at ht
  exact nonneg_of_mul_nonneg_right ht (by positivity)

end FourCycles.Triangles
