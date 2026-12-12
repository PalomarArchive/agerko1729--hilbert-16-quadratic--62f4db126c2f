module

public import FourCycles.StripThreshold

@[expose] public section

/-! # Exponential ratio bounds for the strip numerator (§7.2) -/

namespace FourCycles.SinhPair
open Real
noncomputable section
variable {u v x m A : ℝ}

def fraction (u v x : ℝ) := sinh (u*x)/sinh (v*x)

theorem fraction_pos (hx : 0 < x) (hu : 0 < u) (hv : 0 < v) :
    0 < fraction u v x := div_pos (sinh_pos_iff.mpr (mul_pos hu hx))
      (sinh_pos_iff.mpr (mul_pos hv hx))

theorem fraction_deriv (hx : 0 < x) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fraction u v) (fraction u v x*(a x u-a x v)/x) x := by
  have hs := sinh_pos_iff.mpr (mul_pos hu hx)
  have ht := sinh_pos_iff.mpr (mul_pos hv hx)
  have h₁ := (hasDerivAt_sinh (u*x)).comp x ((hasDerivAt_id x).const_mul u)
  have h₂ := (hasDerivAt_sinh (v*x)).comp x ((hasDerivAt_id x).const_mul v)
  convert! h₁.div h₂ ht.ne' using 1
  rw [a_eq hu,a_eq hv]
  simp only [fraction,G,H,Function.comp_apply,mul_one]
  field_simp

theorem fraction_rates (hx : 0 < x) (hu : 0 < u) (huv : u < v) :
    0 < -deriv (fraction u v) x ∧
    -deriv (fraction u v) x ≤ (v-u)*fraction u v x := by
  have hv := hu.trans huv
  have hf := fraction_pos hx hu hv
  rw [(fraction_deriv hx hu hv).deriv,← neg_div,← mul_neg,neg_sub]
  refine ⟨div_pos (mul_pos hf (sub_pos.mpr (a_mono hx hu.le hv.le huv))) hx,?_⟩
  rw [div_le_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_left (a_lipschitz hx hu huv.le) hf.le]

theorem fraction_scale (hx : 0 < x) (hv : 0 < v) :
    fraction u v x*exp ((v-u)*x)*(1-exp (-(2*(v*x)))) = 1-exp (-(2*(u*x))) := by
  have hh := sinh_pos_iff.mpr (mul_pos hv hx)
  unfold fraction
  rw [sub_mul,exp_sub,show 2*(v*x)=v*x+v*x by ring,show 2*(u*x)=u*x+u*x by ring]
  simp only [exp_neg,exp_add]
  field_simp
  simp only [sinh_eq,exp_neg]
  field_simp

theorem fraction_bound (hx : 0 < x) (hu : 0 < u) (huv : u < v) :
    fraction u v x*exp ((v-u)*x) < 1 := by
  have hv := hu.trans huv
  have h₁ := mul_lt_mul_of_pos_right huv hx
  have h₂ : exp (-(2*(v*x))) < exp (-(2*(u*x))) := exp_lt_exp.mpr (by linarith)
  have h₃ : 0 ≤ 1-exp (-(2*(v*x))) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (by linarith only [mul_pos hv hx]))
  apply lt_of_mul_lt_mul_right _ h₃
  rw [fraction_scale hx hv,one_mul]
  linarith only [h₂]

theorem Strip.fraction_two (s : Strip m A) (hx : 6/5 < x) :
    fraction (m+2) (m+4) x ≤ 1/11 := by
  have hm := s.m_pos
  have hx₀ : 0 < x := by linarith
  have hu : 0 < m+2 := by positivity
  have hv : m+2 < m+4 := by linarith
  have he : 11 ≤ exp ((m+4-(m+2))*x) :=
    exp_lower24.le.trans (exp_le_exp.mpr (by linarith only [hx]))
  linarith only [fraction_bound hx₀ hu hv,
    mul_le_mul_of_nonneg_left he (fraction_pos hx₀ hu (hu.trans hv)).le]

theorem Strip.fraction_small (s : Strip m A) (hx : 6/5 < x) :
    B m A*fraction (2-m) (m+4) x ≤ (2-m)/80 := by
  have hx₀ : 0 < x := by linarith
  have hd := sub_pos.mpr s.upper
  have hm := s.m_pos
  have hv : 0 < m+4 := by positivity
  have hf := fraction_pos hx₀ hd hv
  have h₁ : 330*x ≤ exp ((m+4-(2-m))*x) := by
    have he := add_one_le_exp (5*x-6)
    rw [exp_sub,le_div_iff₀ (exp_pos _)] at he
    apply le_trans _ (show exp (5*x) ≤ exp ((m+4-(2-m))*x) from
      exp_le_exp.mpr (by linarith only [mul_lt_mul_of_pos_right s.lower hx₀]))
    linarith only [he,hx,mul_le_mul_of_nonneg_left exp_lower6.le (show 0 ≤ 5*x-5 by linarith)]
  have h₂ : 99/100 ≤ 1-exp (-(2*((m+4)*x))) := by
    have he : 100 ≤ exp (2*((m+4)*x)) := by
      have hh := exp_le_exp.mpr (show 6 ≤ 2*((m+4)*x) by linarith only [hx,mul_pos hm hx₀])
      linarith only [hh,exp_lower6]
    rw [exp_neg,← one_div]
    linarith only [one_div_le_one_div_of_le (by norm_num) he]
  have he := mul_le_mul h₁ h₂ (by norm_num) (exp_pos _).le
  have hw : 160*fraction (2-m) (m+4) x ≤ 2-m := by
    apply le_of_mul_le_mul_right _ hx₀
    linarith only [mul_le_mul_of_nonneg_left he hf.le,mul_pos hx₀ hf,
      fraction_scale (u := 2-m) hx₀ hv,add_one_le_exp (-(2*((2-m)*x)))]
  linarith only [hw,mul_le_mul_of_nonneg_right s.B_lt.le hf.le]

def Taylor (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24
def poly (m : ℝ) := Taylor (48*(2-m)/(5*(m+2)))
def beta (m : ℝ) := (5+7*m)/(5*(m+2))
def margin (m : ℝ) := (1-1/poly m)/(2-m)-beta m*(1+m/11)-1/80
def cost (m : ℝ) := 2/poly m+2*m*beta m/11+6/80

theorem Taylor_bound (hx : 0 ≤ x) : Taylor x ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h

namespace Strip
variable (s : Strip m A)
include s

theorem beta_pos : 0 < beta m := by have := s.m_pos; unfold beta; positivity
theorem poly_pos : 0 < poly m := by
  have := s.m_pos
  have := sub_pos.mpr s.upper
  unfold poly Taylor
  positivity

theorem C_low : 1-C m A ≤ (2-m)*beta m := by
  have hm := s.m_pos
  unfold C beta
  field_simp
  linarith only [mul_le_mul_of_nonneg_left s.left hm.le]

theorem fraction_triple (hx : 0 < x) (ht : 24/5 < (m+2)*x) :
    fraction (3*m) (m+4) x ≤ 1/poly m := by
  have hm := s.m_pos
  have hd := sub_pos.mpr s.upper
  have hu : 0 < 3*m := by positivity
  have hv : 3*m < m+4 := by linarith
  have he : poly m ≤ exp ((m+4-3*m)*x) := by
    refine (Taylor_bound (by positivity : 0 ≤ 48*(2-m)/(5*(m+2)))).trans (exp_le_exp.mpr ?_)
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left ht hd]
  rw [le_div_iff₀ s.poly_pos]
  exact (mul_le_mul_of_nonneg_left he (fraction_pos hx hu (hu.trans hv)).le).trans
    (fraction_bound hx hu hv).le

/-- Send the strip interval to a positive ray before expanding the polynomial. -/
theorem margin_gt : cost m < (29/10-2*(2-m))*margin m := by
  let u := (m-3/2)/(2-m)
  have hu : 0 < u := div_pos (sub_pos.mpr s.lower) (sub_pos.mpr s.upper)
  have he : m = (3+4*u)/(2+2*u) := by
    rw [eq_div_iff (by positivity)]
    linarith only [show u*(2-m)=m-3/2 from div_mul_cancel₀ _ (sub_pos.mpr s.upper).ne']
  have hd : 2-m = 1/(2+2*u) := by rw [he]; field_simp; ring
  have hb : beta m = (31+38*u)/(5*(7+8*u)) := by rw [beta,he]; field_simp; ring
  have hp : poly m = Taylor (48/(5*(7+8*u))) := by
    rw [poly,hd,he]
    congr 1
    field_simp; ring
  rw [cost,margin,hb,hp,hd,he,← sub_pos]
  unfold Taylor
  field_simp
  ring_nf
  positivity

theorem margin_pos : 0 < margin m := by
  have ht := s.m_pos
  have hp := s.poly_pos
  have hb := s.beta_pos
  have hc : 0 < cost m := by unfold cost; positivity
  exact pos_of_mul_pos_right (hc.trans s.margin_gt) (by linarith only [s.lower])

end Strip

end
end FourCycles.SinhPair
