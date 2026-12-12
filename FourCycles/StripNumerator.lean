module

public import FourCycles.StripFraction

@[expose] public section

/-! # The hyperbolic numerator of the divided secant (§7.2) -/

namespace FourCycles.SinhPair
open Real Filter
open scoped Topology
noncomputable section
variable {m A x y : ℝ}

def stripZ (m A x : ℝ) :=
  C m A - fraction (3*m) (m+4) x - m*(1-C m A)*fraction (m+2) (m+4) x +
    (3+2*m)*(1-C m A)*fraction m (m+4) x - B m A*fraction (2-m) (m+4) x

theorem Strip.Z_bound (s : Strip m A) (hx : 0 < x) (ht : 24/5 < (m+2)*x) :
    (2-m)*margin m ≤ stripZ m A x := by
  have hm := s.m_pos
  have hd := sub_pos.mpr s.upper
  have hx' := (s.enough hx ht).1
  have hc := sub_pos.mpr s.C_lt
  have h₁ := s.fraction_triple hx ht
  have h₂ := mul_le_mul_of_nonneg_left (s.fraction_two hx') (mul_nonneg hm.le hc.le)
  have h₃ : 0 ≤ (3+2*m)*(1-C m A)*fraction m (m+4) x :=
    mul_nonneg (by positivity) (fraction_pos hx hm (by positivity)).le
  have h₄ := s.fraction_small hx'
  have h₅ := mul_le_mul_of_nonneg_right s.C_low (show 0 ≤ 1+m/11 by positivity)
  unfold margin stripZ
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hd.ne']
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem Strip.Z_rate (s : Strip m A) (hx : 0 < x) (ht : 24/5 < (m+2)*x) :
    ∃ d, d ≤ (2-m)*cost m ∧ HasDerivAt (stripZ m A) d x := by
  have hm := s.m_pos
  have hd := sub_pos.mpr s.upper
  have hx' := (s.enough hx ht).1
  have hc := sub_pos.mpr s.C_lt
  have hu : 0 < 3*m := by positivity
  have hv : 0 < m+2 := by positivity
  have hw : 0 < m+4 := by positivity
  have he {j : ℝ} (hj : 0 < j) := (fraction_deriv hx hj hw).differentiableAt.hasDerivAt
  have hder := ((((hasDerivAt_const x (C m A)).sub (he hu)).sub
    ((he hv).const_mul (m*(1-C m A)))).add
    ((he hm).const_mul ((3+2*m)*(1-C m A)))).sub ((he hd).const_mul (B m A))
  refine ⟨_,?_,hder⟩
  have h₁ : -deriv (fraction (3*m) (m+4)) x ≤ 2*(2-m)*(1/poly m) := by
    linarith only [(fraction_rates hx hu (show 3*m < m+4 by linarith)).2,
      mul_le_mul_of_nonneg_left (s.fraction_triple hx ht) hd.le]
  have h₂ : -deriv (fraction (m+2) (m+4)) x ≤ 2/11 := by
    linarith only [(fraction_rates hx hv (show m+2 < m+4 by linarith)).2,s.fraction_two hx']
  have h₃ := (fraction_rates hx hm (show m < m+4 by linarith)).1
  have h₄ : -deriv (fraction (2-m) (m+4)) x ≤ 6*fraction (2-m) (m+4) x := by
    linarith only [(fraction_rates hx hd (show 2-m < m+4 by linarith)).2,
      mul_nonneg hd.le (fraction_pos hx hd hw).le]
  unfold cost
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_pos hm hc).le,
    mul_nonneg (show 0 ≤ (3+2*m)*(1-C m A) by positivity) h₃.le,
    mul_le_mul_of_nonneg_left h₄ s.B_pos.le,s.fraction_small hx',
    mul_le_mul_of_nonneg_left s.C_low hm.le]

theorem Strip.Z_positive (s : Strip m A) (hx : 0 < x) (ht : 24/5 < (m+2)*x) :
    0 < stripZ m A x ∧ deriv (stripZ m A) x < (29/10-2*(2-m))*stripZ m A x := by
  obtain ⟨d,hd,he⟩ := s.Z_rate hx ht
  have hu := s.Z_bound hx ht
  have hv := sub_pos.mpr s.upper
  refine ⟨(mul_pos hv s.margin_pos).trans_le hu,?_⟩
  rw [he.deriv]
  linarith only [hd,mul_lt_mul_of_pos_left s.margin_gt hv,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 29/10-2*(2-m) by linarith only [s.lower])]

def stripP (m A x : ℝ) := b m A x/R m x^3+B m A/R m x^2-1
def stripMul (m x : ℝ) := 4*sinh (m*x)^3/sinh ((m+4)*x)

theorem stripMul_pos (hm : 0 < m) (hx : 0 < x) : 0 < stripMul m x := by
  have := sinh_pos_iff.mpr (mul_pos hm hx)
  have := sinh_pos_iff.mpr (show 0 < (m+4)*x by positivity)
  unfold stripMul; positivity

private theorem shift_id (u v : ℝ) :
    4*sinh u*sinh v^2 = sinh (u+2*v)+sinh (u-2*v)-2*sinh u := by
  rw [sinh_add,sinh_sub,cosh_two_mul]
  linear_combination -2*sinh u*cosh_sq_sub_sinh_sq v

private theorem triple_id (u : ℝ) : 4*sinh u^3 = sinh (3*u)-3*sinh u := by
  have hh := shift_id u u
  rw [show u+2*u=3*u by ring,show u-2*u= -u by ring,sinh_neg] at hh
  linarith only [hh]

theorem strip_expand (hm : 0 < m) (hx : 0 < x) : stripZ m A x = stripMul m x*stripP m A x := by
  have hv := sinh_pos_iff.mpr hx
  have hs := sinh_pos_iff.mpr (mul_pos hm hx)
  have ht := sinh_pos_iff.mpr (show 0 < (m+4)*x by positivity)
  have hB : B m A = (m+2)*C m A-m := by unfold B C; field_simp
  have hh : stripMul m x*stripP m A x =
      (C m A*(4*sinh ((m+2)*x)*sinh x^2) + B m A*(4*sinh (m*x)*sinh x^2)
        - 4*sinh (m*x)^3)/sinh ((m+4)*x) := by
    unfold stripMul stripP b C R
    field_simp
  rw [hh,shift_id,shift_id,triple_id,show (m+2)*x+2*x=(m+4)*x by ring,
    show (m+2)*x-2*x=m*x by ring,show m*x+2*x=(m+2)*x by ring,
    show m*x-2*x= -((2-m)*x) by ring,sinh_neg,← mul_assoc 3 m x]
  unfold stripZ fraction
  rw [hB]
  field_simp; ring

theorem stripMul_deriv (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (stripMul m) (stripMul m x*(3*a x m-a x (m+4))/x) x := by
  have hu : 0 < m+4 := by positivity
  have hs := sinh_pos_iff.mpr (mul_pos hm hx)
  have ht := sinh_pos_iff.mpr (mul_pos hu hx)
  have h₁ := (hasDerivAt_sinh (m*x)).comp x ((hasDerivAt_id x).const_mul m)
  have h₂ := (hasDerivAt_sinh ((m+4)*x)).comp x ((hasDerivAt_id x).const_mul (m+4))
  convert! ((h₁.pow 3).const_mul 4).div h₂ ht.ne' using 1
  rw [a_eq hm,a_eq hu]
  simp only [stripMul,G,H,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,Function.comp_apply,mul_one]
  field_simp

theorem stripP_deriv (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (stripP m A)
      ((b m A x*(r (m+2) x-3*r m x)/R m x^3-2*B m A*r m x/R m x^2)/x) x := by
  have hs := R_pos hm hx
  have hu : 0 < m+2 := by positivity
  have h₁ := R_deriv hm hx
  have h₂ := (R_deriv hu hx).const_mul (C m A)
  convert! ((h₂.div (h₁.pow 3) (pow_ne_zero _ hs.ne')).add
    ((hasDerivAt_const x (B m A)).div (h₁.pow 2) (pow_ne_zero _ hs.ne'))).sub_const 1 using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,b,C]
  field_simp; ring

theorem Strip.P_rate (s : Strip m A) (hx : 0 < x) (ht : 24/5 < (m+2)*x) :
    0 < stripP m A x ∧ deriv (stripP m A) x < 29/10*stripP m A x := by
  have hm := s.m_pos
  obtain ⟨hp,hq⟩ := s.Z_positive hx ht
  rw [strip_expand hm hx] at hp hq
  have ht' := stripMul_pos hm hx
  have hu := pos_of_mul_pos_right hp ht'.le
  refine ⟨hu,?_⟩
  have he : deriv (stripZ m A) x =
      stripMul m x*(3*a x m-a x (m+4))/x*stripP m A x + stripMul m x*deriv (stripP m A) x :=
    (((stripMul_deriv hm hx).mul (stripP_deriv hm hx).differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (by filter_upwards [eventually_gt_nhds hx] with t ht; exact strip_expand hm ht)).deriv
  have hv : -2*(2-m)*stripMul m x ≤ stripMul m x*(3*a x m-a x (m+4))/x := by
    have hh : -2*(2-m)*x ≤ 3*a x m-a x (m+4) := by
      linarith only [a_lipschitz hx hm (show m ≤ m+4 by linarith),a_linear hx hm]
    rw [le_div_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_left hh ht'.le]
  rw [he] at hq
  apply lt_of_mul_lt_mul_left _ ht'.le
  linarith only [hq,mul_le_mul_of_nonneg_right hv hu.le]

theorem Root.numerator_slow (h : Root m A x y) (s : Strip m A) (ht : 24/5 < (m+2)*x) :
    let z := y/R m x
    1 < z ∧ (rateY m A x y-r m x)*z < 29/10*x*(z-1) := by
  let z := y/R m x
  let f := B m A/R m x^2
  let j := b m A x/R m x^3
  let u := (rateY m A x y-r m x)*z
  have hx := h.x_pos
  have hm := s.m_pos
  have hR := R_pos hm hx
  have hz : 0 < z := div_pos h.y_pos hR
  have hf : 0 < f := div_pos s.B_pos (sq_pos_of_pos hR)
  have hj : 0 < j := div_pos (b_pos hm h.A_pos hx) (pow_pos hR _)
  have hr : 0 < r m x := sub_pos.mpr (G_mono hx (mul_pos hm hx)
    (lt_mul_of_one_lt_left hx (by linarith only [s.lower])))
  have he : z^2 = f*z+j := by
    unfold z f j; field_simp
    have hh := h.quadratic
    unfold c at hh
    unfold B
    linarith only [hh]
  have hv : 0 < z-f := by
    apply pos_of_mul_pos_left _ hz.le
    linarith only [he,hj]
  have hP : stripP m A x = (z-1)*(1+z-f) := by
    change j+f-1=_
    linarith only [he]
  obtain ⟨hpos,hder⟩ := s.P_rate hx ht
  rw [hP] at hpos hder
  have hden : 0 < 1+z-f := by linarith
  have h₁ := pos_of_mul_pos_left hpos hden.le
  have hY : rateY m A x y*(2*j+f*z)=j*r (m+2) x-(j+f*z)*r m x := by
    unfold j f z
    field_simp
    unfold B
    have hg := h.rate_eq
    unfold c at hg
    linarith only [hg]
  have h₂ : u*(2*z-f) = j*(r (m+2) x-3*r m x)-2*f*z*r m x := by
    unfold u
    linear_combination hY+2*(rateY m A x y-r m x)*he
  have h₃ : deriv (stripP m A) x*x = u*(2*z-f)+2*f*r m x*(z-1) := by
    rw [(stripP_deriv hm hx).deriv,div_mul_cancel₀ _ hx.ne',h₂]
    unfold j f; ring
  refine ⟨sub_pos.mp h₁,?_⟩
  change u < 29/10*x*(z-1)
  rcases le_or_gt u 0 with hu | hu
  · exact hu.trans_lt (by positivity)
  apply lt_of_mul_lt_mul_right _ hden.le
  linarith only [mul_lt_mul_of_pos_right hder hx,h₃,mul_pos h₁ hu,mul_pos (mul_pos hf hr) h₁]

end
end FourCycles.SinhPair
