module

public import FourCycles.FiveTriangles

@[expose] public section

/-! # The two homogeneous tests at large negative indices (§7.3) -/

noncomputable section
namespace FourCycles.Triangles
open Packing

section
variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ]
  [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 6]

def E (a b c k : R) :=
  let h := k*(a-b)
  let x := a*(c+(2*k-1)*b)
  c^2*(c-3*b)^2*h^2 + c*(I a b c k 1 + I b a c k 1-L a b c k 1)*h + I b a c k 1*x

def F (a b c k : R) :=
  2*I a b c k 1 + c*k*(a-b)*(c-3*b)^2 + I b a c k 1 - L a b c k 1

end

private def highTest (i : Fin 5) (p : Poly 4 → Poly 4 → Poly 4 → Poly 4 → Poly 4) :=
  let u := Poly.var (0 : Fin 4)
  let v := Poly.var 1
  let w := Poly.var 2
  p (A i u v w) (B i u v w) (6*(u+v+w)) (1+Poly.var 3)

private theorem high_checked (i : Fin 5) :
    Poly.Test 56 (highTest i E) ∧ Poly.Test 56 (highTest i F) := by
  fin_cases i <;> decide +kernel

theorem high {a b k : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (hs : a+b ≤ 1) (hk : 1 ≤ k) :
    0 ≤ E a b 1 k ∧ 0 ≤ F a b 1 k := by
  obtain ⟨i,u,v,w,hu,hv,hw,hs',ha',hb'⟩ := cover hb ha hs
  have hx : ∀ j : Fin 4, 0 ≤ ![u,v,w,k-1] j := by intro j; fin_cases j <;> simp <;> assumption
  have hE : 0 ≤ E (6*a) (6*b) 6 k := by
    simpa [highTest,E,I,L,ha',hb',hs'] using Poly.sound (high_checked i).1 hx
  have hF : 0 ≤ F (6*a) (6*b) 6 k := by
    simpa [highTest,F,I,L,ha',hb',hs'] using Poly.sound (high_checked i).2 hx
  rw [show E (6*a) (6*b) 6 k = 6^6*E a b 1 k by unfold E I L; ring] at hE
  rw [show F (6*a) (6*b) 6 k = 6^4*F a b 1 k by unfold F I L; ring] at hF
  exact ⟨nonneg_of_mul_nonneg_right hE (by norm_num),nonneg_of_mul_nonneg_right hF (by norm_num)⟩

theorem large {a b k r : ℝ} (hb : 0 < b) (ha : b < a) (hs : a+b < 1)
    (hk : 1 < k) (hr : 1 ≤ r)
    (h₁ : (1+k)*(a-b) ≤ (1+r)*a*(1+(2*k-1)*b))
    (h₂ : 1/4 < a → k*(a-b) ≤ r*a*(1+(2*k-1)*b)) : 0 ≤ S a b 1 k 1 r := by
  have ha' := hb.trans ha
  have hk' : 0 < 2*k-1 := by linarith
  have hi : 0 ≤ I a b 1 k 1 := by unfold I; positivity
  have hj : 0 ≤ I b a 1 k 1 := by unfold I; positivity
  let X := a*(1+(2*k-1)*b)
  have hx : 0 < X := by unfold X; positivity
  rcases le_or_gt a (1/4) with h | h
  · have ht : 4*(a-b)*(1-a-b) ≤ (1-3*b)^2 := by
      nlinarith only [h,sq_nonneg (b-1/5),sq_nonneg (a-1/4)]
    have hm := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (1-3*b))
    have hn := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1+k)*(a-b))
    have hl : L a b 1 k 1 ≤ (1+r)*I a b 1 k 1 := by unfold L I; linarith only [hm,hn]
    unfold S
    linarith only [mul_le_mul_of_nonneg_left hl (zero_le_one.trans hr),
      mul_nonneg (by positivity : 0 ≤ 1+r) hj]
  have ht : 0 ≤ r*X-k*(a-b) := by unfold X; linarith only [h₂ h]
  obtain ⟨he,hf⟩ := high hb.le ha.le hs.le hk.le
  have heq : X*S a b 1 k 1 r = E a b 1 k +
      (r*X-k*(a-b))*(F a b 1 k+(r-1)*I a b 1 k 1) := by
    unfold S E F X I L
    ring
  apply nonneg_of_mul_nonneg_right _ hx
  rw [heq]
  positivity

end FourCycles.Triangles
