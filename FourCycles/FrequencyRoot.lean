module

public import FourCycles.FrequencyBounds

@[expose] public section

/-!
# Bounds on the logarithmic derivative of the paired geometric mean (§7.2)
-/

namespace FourCycles.SinhPair
open Real Set
noncomputable section
variable {m x A y : ℝ}

theorem angle_exp (x : ℝ) : (1-angle x)*(exp (2*x)-1) = 2*angle x := by
  unfold angle
  rw [cosh_eq,sinh_eq,show 2*x=x+x by ring,exp_add,exp_neg]
  have := exp_pos x
  field_simp; ring

theorem H_exp (hx : 0 < x) : (H x-1)*(exp (2*x)-1) = 2 := by
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have he := angle_exp x
  unfold angle at he
  unfold H
  field_simp at he ⊢
  linarith only [he]

theorem exp_upper (hx : 0 < x) (hm : 0 < m) (hm' : m < 1) :
    exp (m*x)-1 < m*(exp x-1) := by
  let f := fun t => m*exp t - exp (m*t)
  have hf : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold f; fun_prop)
    rw [interior_Ici]
    intro t ht
    have he : HasDerivAt f (m*(exp t-exp (m*t))) t := by
      convert! ((hasDerivAt_exp t).const_mul m).sub
        ((hasDerivAt_exp (m*t)).comp t ((hasDerivAt_id t).const_mul m)) using 1
      ring
    rw [he.deriv]
    exact mul_pos hm (sub_pos.mpr (exp_lt_exp.mpr (mul_lt_of_lt_one_left ht hm')))
  have he := hf (show (0:ℝ) ≤ 0 from le_rfl) hx.le hx
  simp only [f,mul_zero,exp_zero,mul_one] at he
  linarith only [he]

theorem angle_upper (hx : 0 < x) (hm : 0 < m) (hm' : m < 1) :
    angle (m*x)*H x ≤ zmax m (angle (m*x)) := by
  have he := exp_upper (show 0 < 2*x by positivity) hm hm'
  rw [show m*(2*x)=2*(m*x) by ring] at he
  have hr := mul_lt_mul_of_pos_left he (sub_pos.mpr (angle_lt_one (m*x)))
  rw [angle_exp] at hr
  have hu : 0 < exp (2*x)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hv : angle (m*x)*((H x-1)*(exp (2*x)-1)) = angle (m*x)*2 := by rw [H_exp hx]
  unfold zmax
  apply le_of_mul_le_mul_right _ hu
  linarith only [hv,hr]

theorem angle_product (hx : 0 < x) (hm : 0 < m) (hm' : m < 1) :
    (1-(angle (m*x))^2)*R m x*R (m+2) x ≤ numerator m (angle (m*x)) := by
  let z := angle (m*x)*H x
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos (m*x)
  have hz : 0 ≤ z := (mul_pos (angle_pos (mul_pos hm hx)) (div_pos (cosh_pos _) hs)).le
  have hv : 1-(angle (m*x))^2 = 1/(cosh (m*x))^2 := by
    unfold angle
    field_simp
    exact cosh_sq_sub_sinh_sq _
  have he : (1-(angle (m*x))^2)*R m x*R (m+2) x = z^2+2*z+(angle (m*x))^2 := by
    rw [hv]
    unfold z angle H R
    rw [show (m+2)*x=m*x+2*x by ring,sinh_add,cosh_two_mul,sinh_two_mul]
    field_simp; ring
  have hu : z ≤ zmax m (angle (m*x)) := angle_upper hx hm hm'
  rw [he,numerator]
  linarith only [hu,pow_le_pow_left₀ hz hu 2]

def ratio (m A x y : ℝ) := c m A y / (2*b m A x+c m A y)

structure Root (m A x y : ℝ) : Prop where
  x_pos : 0 < x
  y_pos : 0 < y
  m_pos : 0 < m
  m_lt : m < 2
  A_pos : 0 < A
  quadratic : R m x*y^2 = c m A y + b m A x

namespace Root
variable (h : Root m A x y)
include h

theorem denom : 0 < 2*b m A x+c m A y := by
  linarith only [h.quadratic,b_pos h.m_pos h.A_pos h.x_pos,
    mul_pos (R_pos h.m_pos h.x_pos) (sq_pos_of_pos h.y_pos)]

theorem identity :
    (1-(ratio m A x y)^2)*m*(m+2)*(1-A)^2 =
      4*A*R m x*R (m+2) x*(ratio m A x y)^2 := by
  have hd := h.denom
  have hm := h.m_pos
  have hh : (2*b m A x+c m A y)^2-(c m A y)^2 = 4*b m A x*R m x*y^2 := by
    linear_combination -4*b m A x*h.quadratic
  unfold ratio
  field_simp
  rw [hh]
  unfold b c
  field_simp; ring

theorem suppression (hm : m < 1) (hA : A < 1) :
    Suppression m A (angle (m*x)) (-ratio m A x y) := by
  have hc : c m A y < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.m_pos (sub_neg.mpr hA)) h.y_pos
  refine ⟨neg_pos.mpr (div_neg_of_neg_of_pos hc h.denom),?_⟩
  have ht := h.m_pos
  have hv := h.A_pos
  have hd := sub_pos.mpr hA
  let r := angle (m*x)
  let u := ratio m A x y
  have he : (1-r^2)*((1-u^2)*m*(m+2)*(1-A)^2) =
      (1-r^2)*(4*A*R m x*R (m+2) x*u^2) := by rw [h.identity]
  have hg := mul_le_mul_of_nonneg_right (angle_product h.x_pos ht hm)
    (show 0 ≤ 4*A*u^2 by positivity)
  change 1-r^2 ≤ (-u)^2*(1-r^2+coefficient m A*numerator m r)
  unfold coefficient
  field_simp
  linarith only [he,hg]

theorem ratio_nonpos (ha : A ≤ 1) : ratio m A x y ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos h.m_pos.le (sub_nonpos.mpr ha)) h.y_pos.le) h.denom.le

theorem ratio_le {M : ℝ} (hM : 1 ≤ M) (ha : A ≤ M) :
    ratio m A x y ≤ (M-1)/(M+1) := by
  have hM' : 0 < M+1 := by linarith
  rcases le_or_gt A 1 with hlo|hhi
  · exact (h.ratio_nonpos hlo).trans (div_nonneg (sub_nonneg.mpr hM) hM'.le)
  have hm := h.m_pos
  let u := ratio m A x y
  have hr : m*(m+2) ≤ R m x * R (m+2) x := by
    have hv : 2 ≤ cosh (m*x)*(1+cosh (m*x)) := by nlinarith only [one_le_cosh (m*x)]
    linarith only [R_product hm h.m_lt h.x_pos,
      mul_le_mul_of_nonneg_left hv (show 0 ≤ m*(m+2) by positivity)]
  have he : (u*(1+A))^2 ≤ (1-A)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < m*(m+2) by positivity)
    linarith only [h.identity,mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*A*u^2 by positivity)]
  have hu : u*(1+A) ≤ A-1 := by nlinarith only [he,hhi]
  calc
    u ≤ (A-1)/(A+1) := (le_div_iff₀ (by linarith)).mpr (by linarith only [hu])
    _ ≤ (M-1)/(M+1) := (div_le_div_iff₀ (by linarith) hM').mpr (by linarith only [ha])

theorem positive₂ (ha : A ≤ m) : 0 < test₂ x m (ratio m A x y) := by
  rcases le_or_gt 1 m with ht|ht
  · exact (test₂_top h.x_pos ht h.m_lt).trans_le (test₂_dec h.x_pos h.m_pos (h.ratio_le ht ha))
  rcases le_or_gt (1/2) m with hu|hu
  · exact (test₂_mid h.x_pos hu ht).trans_le (test₂_dec h.x_pos h.m_pos (h.ratio_nonpos (ha.trans ht.le)))
  exact positive₂_small h.x_pos h.m_pos hu h.A_pos ha (h.suppression ht (ha.trans_lt ht))

theorem positive₁ (ha : Narrow m A) : 0 < test₁ x m (ratio m A x y) := by
  have hm := h.m_pos
  have hm' := h.m_lt
  let M := 2*(1+2*m)/(3+m)
  have hA : A ≤ M := (le_div_iff₀ (by positivity)).mpr ha.radius.le
  have hM : M ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rcases le_or_gt 1 m with ht | ht
  · have hh := h.ratio_le (by norm_num : (1:ℝ) ≤ 2) (hA.trans hM)
    norm_num at hh
    exact (test₁_top h.x_pos ht hm').trans_le (test₁_dec h.x_pos hm hh)
  rcases le_or_gt (1/2) m with hu | hu
  · have hM' : 1 ≤ M := (le_div_iff₀ (by positivity)).mpr (by linarith)
    let v := (3*m-1)/(5*(m+1))
    have hv : 0 ≤ v := div_nonneg (by linarith) (by positivity)
    have hv' : v ≤ 1/3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have he : (M-1)/(M+1) = v := by unfold M v; field_simp; ring
    have hh := (h.ratio_le hM' hA).trans_eq he
    have hg : (1+3*v)*(2-2*m) ≤ 3*(1-v)*m := by
      unfold v; field_simp
      linarith only [hu,sq_nonneg (m-1/2)]
    exact (test₁_mid h.x_pos hu ht hv hv' hg).trans_le (test₁_dec h.x_pos hm hh)
  have hv : A < 1 := by linarith only [hu,ha.below_two]
  rcases le_or_gt (2/5) m with hw | hw
  · exact (test₁_half h.x_pos hw hu).trans_le (test₁_dec h.x_pos hm (h.ratio_nonpos hv.le))
  exact positive₁_small h.x_pos hw ha (h.suppression ht hv)

end Root

end
end FourCycles.SinhPair
