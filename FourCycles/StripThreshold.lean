module

public import FourCycles.StripSecant

@[expose] public section

/-!
# Exponential estimates on the narrow strip (§7.2)

Small pole secant implies n > 150. Two bounds on the positive
quadratic root then force the logarithmic separation past the
threshold 24 / (5 (m + 2)).
-/

namespace FourCycles.SinhPair
open Real
noncomputable section

theorem exp_upper48 : exp (24/5) < 122 := by
  have hu := exp_bound' (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num) (by norm_num : 0 < 7)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  have hv := pow_le_pow_left₀ (exp_pos (4/5)).le hu 6
  rw [← exp_nat_mul] at hv
  norm_num at hv
  linarith only [hv]

theorem exp_lower72 : 39/5 < exp (72/35) := by
  have hu := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 72/35) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  linarith only [hu]

theorem exp_lower24 : 11 < exp (12/5) := by
  have hu := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 12/5) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  linarith only [hu]

theorem exp_lower6 : 396 < exp (6) := by
  have hu := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 6) 13
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  linarith only [hu]

variable {m A x y : ℝ}

def B (m A : ℝ) := m*(A-1)
def C (m A : ℝ) := m*A/(m+2)

structure Strip (m A : ℝ) : Prop where
  lower : 3/2 < m
  upper : m < 2
  left : (7*m-4)/5 ≤ A
  right : A < 2

namespace Strip
variable (s : Strip m A)
include s

theorem A_lower : 13/10 < A := by linarith only [s.lower,s.left]
theorem m_pos : 0 < m := by linarith only [s.lower]
theorem B_pos : 0 < B m A := mul_pos s.m_pos (by linarith only [s.A_lower])
theorem B_lt : B m A < 2 := by
  unfold B; linarith only [s.upper,mul_lt_mul_of_pos_left s.right s.m_pos]
theorem C_pos : 0 < C m A := by
  have := s.m_pos
  have hs : 0 < A := by linarith only [s.A_lower]
  unfold C; positivity
theorem C_lt : C m A < 1 := by
  rw [C,div_lt_one (by linarith only [s.m_pos])]
  linarith only [s.upper,mul_lt_mul_of_pos_left s.right s.m_pos]

end Strip

theorem Root.scale_eq (h : Root m A x y) :
    let v := exp (m*x)
    let u := y/exp x
    (v^2-1)*u^2 = B m A*v*(1-(exp x)⁻¹^2)*u+C m A*(v^2-(exp x)⁻¹^4) := by
  have he := h.quadratic
  have hs := sinh_pos_iff.mpr h.x_pos
  change sinh (m*x)/sinh x*y^2 = B m A*y+C m A*(sinh ((m+2)*x)/sinh x) at he
  field_simp at he
  rw [show x*(m+2)=m*x+x+x by ring] at he
  simp only [sinh_eq,exp_neg,exp_add] at he
  dsimp only
  field_simp at he ⊢
  linarith only [he]

theorem Root.y_bound (h : Root m A x y) (s : Strip m A) {K : ℝ} (hK : 0 < K)
    (he : 2*exp (m*x)*K+(exp (m*x))^2 ≤ ((exp (m*x))^2-1)*K^2) :
    y < K*exp x := by
  let u := y/exp x
  let v := exp (m*x)
  have hu : 0 < u := div_pos h.y_pos (exp_pos _)
  have hv : 0 < v := exp_pos _
  have hh : (v^2-1)*u^2 < 2*v*u+v^2 := by
    have hb := s.B_pos
    have hc := s.C_pos
    linarith only [h.scale_eq,mul_lt_mul_of_pos_right s.B_lt (mul_pos hv hu),
      mul_lt_mul_of_pos_right s.C_lt (sq_pos_of_pos hv),
      show 0 ≤ B m A*v*u*(exp x)⁻¹^2 by positivity,show 0 ≤ C m A*(exp x)⁻¹^4 by positivity]
  have hz : 0 < (v^2-1)*K-2*v := by
    apply pos_of_mul_pos_left _ hK.le
    linarith only [he,sq_pos_of_pos hv]
  have hw : 0 < v^2-1 := by
    apply pos_of_mul_pos_left _ hK.le
    linarith only [hz,hv]
  apply (div_lt_iff₀ (exp_pos x)).mp
  change u < K
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (v^2-1)*(K+u)-2*v by
    linarith only [hz,mul_pos hw hu])
  linarith only [he,hh]

theorem Root.x_bound (h : Root m A x y) (s : Strip m A) {l n : ℝ}
    (hl : l < A) (hn : 150 < n) (hL : l=y/(exp (m*x)*exp x))
    (hN : n=y*(exp (m*x)*exp x)) : 24/5 < (m+2)*x := by
  let v := exp (m*x)
  let u := exp x
  have hv : 0 < v := exp_pos _
  have hu : 0 < u := exp_pos _
  have hpx : 3/2*x ≤ m*x := mul_le_mul_of_nonneg_right s.lower.le h.x_pos.le
  have h₁ : 75 ≤ exp (2*(m+1)*x) := by
    have he : n = l*exp (2*(m+1)*x) := by
      rw [hL,hN,show 2*(m+1)*x=(m*x+x)+(m*x+x) by ring,exp_add,exp_add]
      field_simp
    linarith only [hn,he,mul_le_mul_of_nonneg_right (hl.trans s.right).le (exp_pos (2*(m+1)*x)).le]
  have h₃ : 3 ≤ v := by
    by_contra! hc
    have he : exp (2*(m+1)*x)^3 ≤ v^10 := by
      unfold v
      rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
      norm_num; linarith only [hpx]
    linarith only [he,pow_le_pow_left₀ (by norm_num) h₁ 3,pow_le_pow_left₀ hv.le hc.le 10]
  have H {K : ℝ} (hK : 0 < K) (he : 2*v*K+v^2 ≤ (v^2-1)*K^2) :
      n < K*exp ((m+2)*x) := by
    rw [hN,show (m+2)*x=m*x+x+x by ring,exp_add,exp_add]
    linarith only [mul_lt_mul_of_pos_right (h.y_bound s hK he) (mul_pos hv hu)]
  have h₂ : 75 ≤ exp ((m+2)*x) := by
    have he := H (show (0:ℝ) < 2 by norm_num) (by nlinarith only [h₃])
    linarith only [he,hn]
  have h₆ : 6 ≤ v := by
    by_contra! hc
    have he : exp ((m+2)*x)^3 ≤ v^7 := by
      unfold v
      rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
      norm_num; linarith only [hpx]
    linarith only [he,pow_le_pow_left₀ (by norm_num) h₂ 3,pow_le_pow_left₀ hv.le hc.le 7]
  have he := H (show (0:ℝ) < 121/100 by norm_num) (by nlinarith only [h₆])
  apply exp_lt_exp.mp
  linarith only [exp_upper48,he,hn]

theorem Strip.enough (s : Strip m A) (hx : 0 < x) (ht : 24/5 < (m+2)*x) :
    6/5 < x ∧ 39/5 < exp (m*x) := by
  refine ⟨by linarith only [ht,mul_lt_mul_of_pos_right s.upper hx],exp_lower72.trans ?_⟩
  apply exp_lt_exp.mpr
  linarith only [ht,mul_lt_mul_of_pos_right s.lower hx]

theorem Root.l_bound (h : Root m A x y) (s : Strip m A) (ht : 24/5 < (m+2)*x)
    {l : ℝ} (he : l=y/(exp (m*x)*exp x)) : l < 3/20 := by
  have hs := (s.enough h.x_pos ht).2
  have hy := h.y_bound s (by norm_num : (0:ℝ) < 23/20) (by nlinarith only [hs])
  rw [he,div_lt_iff₀ (by positivity)]
  linarith only [hy,mul_lt_mul_of_pos_right hs (exp_pos x),exp_pos x]

theorem g_lt_one (hx : 0 < x) : g x ≤ 1 := by
  have hs := sinh_pos_iff.mpr hx
  have he : 2*(cosh x-sinh x)*sinh x = 1-exp (-2*x) := by
    rw [cosh_eq,sinh_eq,show -2*x= -x+ -x by ring,exp_add,exp_neg]
    field_simp; ring
  unfold g H
  field_simp
  linarith only [he,add_one_le_exp (-2*x)]

theorem a_lipschitz {u v : ℝ} (hx : 0 < x) (hu : 0 < u) (huv : u ≤ v) :
    a x v-a x u ≤ (v-u)*x := by
  have hh := a_upper hx hu.le huv le_rfl
  have hd := mul_le_mul_of_nonneg_left (g_lt_one (mul_pos (hu.trans_le huv) hx)) hx.le
  unfold ad at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr huv)]

theorem a_linear (hx : 0 < x) (hm : 0 < m) : m*x < a x m := by
  have ht := mul_pos hm hx
  have hc : sinh (m*x) < cosh (m*x) := (div_lt_one (cosh_pos _)).mp (angle_lt_one _)
  rw [a_eq hm,G]
  exact lt_mul_of_one_lt_right ht ((one_lt_div (sinh_pos_iff.mpr ht)).mpr hc)

theorem Root.y_rate_lower (h : Root m A x y) (s : Strip m A) (ht : 24/5 < (m+2)*x) :
    7/10*x < rateY m A x y := by
  have hm := h.m_pos
  have hx := h.x_pos
  have he := (s.enough hx ht).2
  have hv : 39/10 < cosh (m*x) := by rw [cosh_eq]; linarith only [he,exp_pos (-(m*x))]
  have h₁ : ratio m A x y ≤ 5/39 := by
    have hu := c_bound hm s.upper h.A_pos s.right.le hx h.y_pos h.quadratic
    have hc : 0 < c m A y := mul_pos s.B_pos h.y_pos
    rw [ratio,div_le_iff₀ h.denom]
    linarith only [hu,mul_lt_mul_of_pos_left hv hc,hc]
  have h₂ : delta x m ≤ 4*x := by
    unfold delta
    linarith only [a_lipschitz hx zero_lt_one (show 1 ≤ m+2 by linarith),
      a_lipschitz hx zero_lt_one (show 1 ≤ m by linarith only [s.lower]),
      mul_lt_mul_of_pos_right s.upper hx]
  have h₃ : a x m ≤ m*x+x/14 := by
    have he' : 57 ≤ exp (2*(m*x)) := by
      rw [show 2*(m*x)=m*x+m*x by ring,exp_add]
      nlinarith only [he]
    have hmx := mul_pos hm hx
    have hu := H_exp hmx
    have hw : H (m*x)-1 ≤ 1/28 := by
      apply le_of_mul_le_mul_right _ (show 0 < exp (2*(m*x))-1 by linarith)
      linarith only [hu,he']
    rw [a_eq hm,G]
    linarith only [mul_le_mul_of_nonneg_left hw hmx.le,mul_lt_mul_of_pos_right s.upper hx]
  unfold rateY
  linarith only [a_linear hx (show 0 < m+2 by positivity),h₃,hx,
    mul_le_mul h₁ h₂ (delta_pos hx hm).le (by norm_num)]

theorem denominator_fast {l n a : ℝ} (hx : 0 < x) (hm : 3/2 < m)
    (hl : 0 < l) (hl' : l < 3/20) (hn : 150 < n) (ha : 7/10*x < a) :
    29/10*x*((1+l)*(1+n)) < (a+(m+1)*x)*n*(1+l)+(a-(m+1)*x)*l*(1+n) := by
  have hn' : 0 < n := by linarith
  have h₁ : 0 < (3/10-3/2*l)*n-29/10-47/10*l := by
    linarith only [hn,hl',mul_lt_mul_of_pos_right hl' (show 0 < n by linarith)]
  linarith only [mul_lt_mul_of_pos_right ha (show 0 < n+l+2*l*n by positivity),
    mul_lt_mul_of_pos_right hm (mul_pos hx (show 0 < n-l by linarith)),mul_pos h₁ hx]

end
end FourCycles.SinhPair
