module

public import FourCycles.PackedPolynomial
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Reciprocal shell in Lemma 7.18

The argument uses a homogeneous version of the two polynomial
tests. The constant coefficient in b is removed as a square
after the substitution for c. The remaining nonnegative
coefficients are checked with integer arithmetic.
-/

noncomputable section
namespace FourCycles.LowShell
open Packing
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ]
  [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4]

def Vnum (h q U W K S A B D : R) := A*q*U*K-W*((S-q*h*B)*U*D-q^2*K*D)
def Nnum (h q U W K S A D V : R) := V+A*(U*S*D-h*q*W*D^2-q*U*K)

def raw (h A B b C D : R) :=
  let q := 1+h
  let P := 3+2*h
  let U := h*D+C
  let W := q*B+A
  let K := (W+b*B)*D+B*C
  let S := (q+1)*(W+b*B)+W*h
  let V := Vnum h q U W K S A B D
  let N := Nnum h q U W K S A D V
  P^2*U*V^2*B^2-4*W*N*(V*(P*(h*B*D+K)-S*D)-q*K*N)

def square (h A B t : R) :=
  let q := 1+h
  let P := 3+2*h
  let C := t*(B*q+A)
  let D := (1+t)*(B*q+(q+1)*A)
  (h*D+C)*q^2*((A+B)*D-C*B)^2*(2*A^2*D+A*B*C*P+(2*h+1)*A*B*D-q*B^2*D)^2

def test (h A B b t : R) :=
  let q := 1+h
  raw h A B b (t*(B*(q+b)+A)) ((1+t)*(B*(q+(q+1)*b)+(q+1)*A))-square h A B t
end

private theorem lo : Poly.Test 128
    (test (Poly.var (0 : Fin 4)) (Poly.var 1) (2*(1+Poly.var 1)) (Poly.var 2) (Poly.var 3)) := by
  decide +kernel

private theorem hi : Poly.Test 128
    (test (Poly.var (0 : Fin 4)) (1+Poly.var 1) 2 (Poly.var 2) (Poly.var 3)) := by
  decide +kernel

@[simp] private theorem eval_test {n : ℕ} (x : Fin n → ℝ) (h A B b t : Poly n) :
    Poly.eval x (test h A B b t) = test (Poly.eval x h) (Poly.eval x A) (Poly.eval x B)
      (Poly.eval x b) (Poly.eval x t) := by
  simp only [test,raw,square,Vnum,Nnum,Poly.eval_mul,Poly.eval_add,Poly.eval_sub,Poly.eval_pow,
    Poly.eval_one,Poly.eval_ofNat]

variable {h a b c : ℝ}

private theorem clearable (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : c*((1+h)+(2+h)*(a+b)) < 1+h+a+b) :
    ∃ A B C D, 0 < B ∧ 0 < D ∧ a = A/B ∧ c = C/D ∧ 0 ≤ raw h A B b C D := by
  let q := 1+h
  have hq : 0 < q := by unfold q; positivity
  let p := q+a+b
  let r := q+(q+1)*(a+b)
  have hv : 0 < p-c*r := by unfold p r q; linarith only [hd]
  have hr : 0 < r := by unfold r; positivity
  let t := c*r/(p-c*r)
  have ht : 0 < t := by unfold t; positivity
  have he : c*r*(1+t) = t*p := by unfold t; field_simp; ring
  have hx (s : ℝ) (hs : 0 ≤ s) : ∀ i : Fin 4, 0 ≤ ![h,s,b,t] i := by
    intro i; fin_cases i <;> simp <;> positivity
  obtain ⟨A,B,hB,hAB,hraw⟩ : ∃ A B, 0 < B ∧ a = A/B ∧ 0 ≤ test h A B b t := by
    rcases lt_or_ge (2*a) 1 with h₁ | h₁
    · let s := 2*a/(1-2*a)
      have hs : 0 < s := div_pos (by positivity) (sub_pos.mpr h₁)
      refine ⟨s,2*(1+s),by positivity,?_,?_⟩
      · apply (eq_div_iff (by positivity)).mpr
        unfold s
        field_simp [(sub_pos.mpr h₁).ne',show 1-a*2 ≠ 0 by linarith]
        ring
      simpa using Poly.sound lo (hx s hs.le)
    refine ⟨1+(2*a-1),2,by norm_num,by ring,?_⟩
    simpa using Poly.sound hi (hx (2*a-1) (sub_nonneg.mpr h₁))
  have hA := (eq_div_iff hB.ne').mp hAB
  have hA' : 0 < A := hA ▸ mul_pos ha hB
  let C := t*(B*(q+b)+A)
  let D := (1+t)*(B*(q+(q+1)*b)+(q+1)*A)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨A,B,C,D,hB,hD,hAB,(eq_div_iff hD.ne').mpr ?_,?_⟩
  · unfold C D
    rw [←hA]
    unfold p r at he
    linear_combination B*he
  have hsq : 0 ≤ square h A B t := by unfold square; positivity
  exact hsq.trans (sub_nonneg.mp hraw)

private theorem clear (h a b c B D : ℝ) :
    raw h (a*B) B b (c*D) D = B^6*D^5*raw h a 1 b c 1 := by
  let q := 1+h
  let U := h+c
  let W := q+a
  let K := W+b+c
  let S := (q+1)*(W+b)+W*h
  let V := Vnum h q U W K S a 1 1
  let N := Nnum h q U W K S a 1 V
  have hV : Vnum h q (U*D) (W*B) (K*B*D) (S*B) (a*B) B D = V*B^2*D^2 := by
    unfold V Vnum; ring
  have hN : Nnum h q (U*D) (W*B) (K*B*D) (S*B) (a*B) D (V*B^2*D^2) = N*B^2*D^2 := by
    unfold N Nnum; ring
  simp only [raw,mul_one,one_mul]
  rw [show h*D+c*D=U*D by unfold U; ring,
    show (1+h)*B+a*B=W*B by unfold W q; ring,
    show (W*B+b*B)*D+B*(c*D)=K*B*D by unfold K; ring,
    show (1+h+1)*(W*B+b*B)+W*B*h=S*B by unfold S q; ring]
  erw [hV,hN]
  change (3+2*h)^2*(U*D)*(V*B^2*D^2)^2*B^2-
    4*(W*B)*(N*B^2*D^2)*(V*B^2*D^2*((3+2*h)*(h*B*D+K*B*D)-S*B*D)-q*(K*B*D)*(N*B^2*D^2)) =
    B^6*D^5*((3+2*h)^2*U*V^2*1^2-4*W*N*(V*((3+2*h)*(h+K)-S)-q*K*N))
  ring

theorem sign {K z S T V u : ℝ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : c*((1+h)+(2+h)*(a+b)) < 1+h+a+b)
    (hK : h*K = 1+h+a+b+c) (hz : z = (1+h)/(h+c))
    (hS : (1+h)*h*K*S = (2+h)*(1+h+a+b)+(1+h+a)*h) (hT : T = (1+h+a)/((h+c)*K))
    (hV : V = a/(h+c)-T*(K*(S-z)-1)) (hv : 0 < V)
    (hu : u*V = V+(S-T-1)*a/(h+c)) :
    4*h*u*K*T*(3+2*h+(3+2*h-(1+h)*(u+S))*K) ≤ (3+2*h)^2 := by
  obtain ⟨A,B,C,D,hB,hD,he,hf,hg⟩ := clearable hh ha hb hc hd
  rw [←(eq_div_iff hB.ne').mp he,←(eq_div_iff hD.ne').mp hf,clear] at hg
  have hg' := nonneg_of_mul_nonneg_right hg (by positivity)
  let q := 1+h
  let P := 3+2*h
  let W := q+a
  let U := h+c
  let k := h*K
  let M := q*h*K*S
  let R := U^2*q*h*K
  have hK' : 0 < K := pos_of_mul_pos_right (hK.symm ▸ (by positivity)) hh.le
  have hU : 0 < U := add_pos hh hc
  have hq : 0 < q := by unfold q; positivity
  have hR : 0 < R := by unfold R; positivity
  have hV' : Vnum h q U W k M a 1 1 = R*V := by
    change V = a/U-T*(K*(S-z)-1) at hV
    change T = W/(U*K) at hT
    change z = q/U at hz
    rw [hV,hT,hz]
    unfold Vnum k M R
    field_simp
    ring
  have hN' : Nnum h q U W k M a 1 (R*V) = R*V*u := by
    have ht := hT
    change T = W/(U*K) at ht
    change u*V = V+(S-T-1)*a/U at hu
    rw [show R*V*u=R*(u*V) by ring,hu,ht]
    unfold Nnum k M R
    field_simp
  have he' : raw h a 1 b c 1 =
      U*(R*V)^2*(P^2-4*h*u*K*T*(P+(P-q*(u+S))*K)) := by
    simp only [raw,mul_one,one_mul,one_pow]
    rw [show 1+h+1=2+h by ring,←hS,←hK]
    erw [hV',hN']
    change P^2*U*(R*V)^2-4*W*(R*V*u)*(R*V*(P*(h+k)-M)-q*k*(R*V*u)) = _
    change T = W/(U*K) at hT
    rw [hT]
    unfold k M
    field_simp
    ring
  rw [he'] at hg'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hg' (by positivity))

end FourCycles.LowShell
