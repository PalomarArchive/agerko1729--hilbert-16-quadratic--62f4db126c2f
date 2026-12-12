module

public import FourCycles.SquaredFrequency

@[expose] public section

/-!
# Sharp growth bounds as m approaches 2 (§7.2)

At m = A = 2 the first moment is constant. A Lipschitz estimate
for the root coefficient gives a uniform bound on its variation
from that endpoint.
-/

namespace FourCycles.SinhPair
open Real Set Filter
open scoped Topology
noncomputable section
variable {m x A y : ℝ}

def scaleQ (x m : ℝ) := 8*R m x*R (m+2) x/(m*(m+2))
def endpoint (x m : ℝ) := 1/sqrt (1+scaleQ x m)

theorem scaleQ_pos (hx : 0 < x) (hm : 0 < m) : 0 < scaleQ x m := by
  have := R_pos hm hx
  have := R_pos (show 0 < m+2 by positivity) hx
  unfold scaleQ; positivity

theorem endpoint_pos (hx : 0 < x) (hm : 0 < m) : 0 < endpoint x m := by
  have := scaleQ_pos hx hm
  unfold endpoint; positivity

theorem endpoint_eq (hx : 0 < x) (hm : 0 < m) :
    (1+scaleQ x m)*(endpoint x m)^2 = 1 := by
  have := scaleQ_pos hx hm
  rw [endpoint,div_pow,sq_sqrt (by positivity)]
  field_simp

theorem Root.ratio_endpoint (h : Root m A x y) (hA : A ≤ 2) :
    ratio m A x y ≤ endpoint x m := by
  have he := endpoint_pos h.x_pos h.m_pos
  rcases le_or_gt A 1 with ha|ha
  · exact (h.ratio_nonpos ha).trans he.le
  let u := ratio m A x y
  let Q := scaleQ x m
  have hm := h.m_pos
  have hQ : 0 < Q := scaleQ_pos h.x_pos hm
  have h₁ : 2*(1-A)^2 ≤ A := by
    linarith only [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ 2*A-1 by linarith)]
  have h₂ : 2*(1-u^2)*(1-A)^2 = Q*A*u^2 := by
    unfold Q scaleQ
    field_simp
    linarith only [h.identity]
  have h₃ : (1+Q)*u^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne))
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hQ.le (sq_nonneg u))]
  have h₄ := le_of_mul_le_mul_left (h₃.trans_eq (endpoint_eq h.x_pos hm).symm)
    (show 0 < 1+Q by positivity)
  nlinarith only [he,h₄]

theorem endpoint_small (hx : 0 < x) (hm : 1 ≤ m) (hm' : m < 2) :
    x*endpoint x m < 1 := by
  have hm₀ : 0 < m := by linarith
  have he := endpoint_pos hx hm₀
  have hc := cosh_pos (m*x)
  have hs := sinh_pos_iff.mpr (mul_pos hm₀ hx)
  have hl : x < cosh (m*x) := by
    have hv : sinh (m*x) < cosh (m*x) := (div_lt_one hc).mp (angle_lt_one (m*x))
    linarith only [hv,self_lt_sinh_iff.mpr (mul_pos hm₀ hx),mul_le_mul_of_nonneg_right hm hx.le]
  have hQ : cosh (m*x)^2 < scaleQ x m := by
    rw [scaleQ,lt_div_iff₀ (by positivity)]
    linarith only [R_product hm₀ hm' hx,mul_nonneg (show 0 ≤ m*(m+2) by positivity)
      (show 0 ≤ 4*cosh (m*x)+3*cosh (m*x)^2 by positivity)]
  have hh : (cosh (m*x)*endpoint x m)^2 ≤ 1 := by
    linarith only [endpoint_eq hx hm₀,mul_le_mul_of_nonneg_right hQ.le (sq_nonneg (endpoint x m)),
      sq_nonneg (endpoint x m)]
  have hu : cosh (m*x)*endpoint x m ≤ 1 := by nlinarith only [hh]
  exact (mul_lt_mul_of_pos_right hl he).trans_le hu

theorem L_bound (hx : 0 < x) : L x ≤ 1 := by
  have he := H_exp hx
  have hh := add_one_le_exp (2*x)
  have hv : 0 < H x-1 := pos_of_mul_pos_left (by rw [he]; norm_num) (by linarith : 0 ≤ exp (2*x)-1)
  unfold L
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hx]
  linarith only [he,mul_le_mul_of_nonneg_left hh hv.le]

theorem scaleQ_deriv (hx : 0 < x) (hm : 0 < m) :
    HasDerivAt (scaleQ x) (scaleQ x m*x*(L (m*x)+L ((m+2)*x))) m := by
  have hu {z : ℝ} (hz : 0 < z) : HasDerivAt (fun t => R t x) (x*cosh (z*x)/sinh x) z := by
    convert! ((hasDerivAt_sinh (z*x)).comp z ((hasDerivAt_id z).mul_const x)).div_const (sinh x) using 1
    ring
  have ht := (hasDerivAt_id m).add_const 2
  have hv := (hu (by positivity : 0 < m+2)).comp m ht
  have he := (((hu hm).const_mul 8).mul hv).div ((hasDerivAt_id m).mul ht)
    (show m*(m+2) ≠ 0 by positivity)
  have hs := sinh_pos_iff.mpr hx
  have hs₁ := sinh_pos_iff.mpr (mul_pos hm hx)
  have hs₂ := sinh_pos_iff.mpr (show 0 < (m+2)*x by positivity)
  convert! he using 1
  simp only [scaleQ,L,H,R,Pi.mul_apply,Function.comp_apply,id_eq]
  field_simp; ring

theorem endpoint_diff (hx : 0 < x) (hm : 0 < m) : DifferentiableAt ℝ (endpoint x) m := by
  have ht := scaleQ_pos hx hm
  have he := ((scaleQ_deriv hx hm).const_add 1).sqrt (by positivity)
  exact ((hasDerivAt_const m 1).div he (by positivity)).differentiableAt

theorem endpoint_rate (hx : 0 < x) (hm : 1 ≤ m) (hm' : m < 2) :
    -1 < deriv (endpoint x) m := by
  have hm₀ : 0 < m := by linarith
  have ht := scaleQ_pos hx hm₀
  have hv := endpoint_pos hx hm₀
  have hd := ((scaleQ_deriv hx hm₀).const_add 1).mul ((endpoint_diff hx hm₀).hasDerivAt.pow 2)
  have he := hd.unique ((hasDerivAt_const m (1:ℝ)).congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds hm₀] with y hy
    exact endpoint_eq hx hy))
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  have he' : 2*(1+scaleQ x m)*deriv (endpoint x) m =
      -scaleQ x m*(x*endpoint x m)*(L (m*x)+L ((m+2)*x)) := by
    apply mul_right_cancel₀ hv.ne'
    linarith only [he]
  have hL : L (m*x)+L ((m+2)*x) ≤ 2 := by
    linarith only [L_bound (mul_pos hm₀ hx),L_bound (show 0 < (m+2)*x by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(1+scaleQ x m) by positivity)
  linarith only [he',mul_le_mul_of_nonneg_left hL (show 0 ≤ scaleQ x m*(x*endpoint x m) by positivity),
    mul_lt_mul_of_pos_left (endpoint_small hx hm hm') ht]

theorem endpoint_le (hx : 0 < x) (hm : 1 ≤ m) (hm' : m < 2) :
    endpoint x m ≤ endpoint x 2 + (2-m) := by
  have hm₀ : 0 < m := by linarith
  have hd {y : ℝ} (hy : 0 < y) := (endpoint_diff hx hy).hasDerivAt.add (hasDerivAt_id y)
  have hh := Excursion.rises hm' (fun z hz => (hd (hm₀.trans_le hz.1)).continuousAt.continuousWithinAt) (by
    intro t ht
    rw [(hd (hm₀.trans ht.1)).deriv]
    linarith only [endpoint_rate hx (hm.trans ht.1.le) ht.2])
  change endpoint x m + m < endpoint x 2+2 at hh
  linarith only [hh]

theorem endpoint_two (hx : 0 < x) : endpoint x 2 = 1/(1+2*cosh (2*x)) := by
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos (2*x)
  have hd : 1+cosh (2*x)=2*cosh x^2 := by linarith only [cosh_two_mul x,cosh_sq_sub_sinh_sq x]
  have he : 1+scaleQ x 2 = (1+2*cosh (2*x))^2 := by
    unfold scaleQ R
    rw [show (2+2)*x=2*(2*x) by ring,sinh_two_mul (2*x),sinh_two_mul x]
    field_simp
    linear_combination -8*cosh (2*x)*hd
  rw [endpoint,he,sqrt_sq (by positivity)]

theorem constant_two (hx : 0 < x) :
    a x 4-3*a x 2+2*a x 1-endpoint x 2*delta x 2 = 0 := by
  have h := growth_eq (show 0 < 2*x by positivity)
  rw [show 2*(2*x)=4*x by ring,show 2*x/2=x by ring] at h
  rw [endpoint_two hx,delta,show (2:ℝ)+2=4 by norm_num,
    a_eq (show (0:ℝ) < 4 by norm_num),a_eq (show (0:ℝ) < 2 by norm_num),a_eq zero_lt_one,one_mul]
  have hc := cosh_pos (2*x)
  field_simp at h ⊢
  linarith only [h]

theorem Root.strong_rate (h : Root m A x y) (hA : A ≤ 2) (hm : 5/3 ≤ m) :
    0 < rateE m A x y ∧ -rateW m A x y ≤ 3*(2-m)*rateE m A x y := by
  have hx := h.x_pos
  have hm' := h.m_lt
  have hm₀ := h.m_pos
  have hm₁ : 1 ≤ m := by linarith
  have hd := delta_pos hx hm₀
  have hu := h.ratio_le (show (1:ℝ) ≤ 2 by norm_num) hA
  norm_num at hu
  have ht : (0:ℝ) < 4 := by norm_num
  have hf := ad_pos hx ht
  have hY : 5/36*ad x 4 ≤ rateY m A x y := by
    have hv := mul_le_mul_of_nonneg_right hu hd.le
    have hw := ad_lower hx hm₀ (by linarith)
    unfold rateY delta
    unfold delta at hv
    linarith only [hv,hw,mul_le_mul_of_nonneg_right hm hf.le,
      a_lower hx hm₀ le_rfl (show m < m+2 by linarith),
      a_upper hx zero_le_one hm₁ le_rfl,mul_nonneg (sub_nonneg.mpr hm'.le) (ad_pos hx hm₀).le]
  have hE : 7/6*ad x 4 ≤ rateE m A x y := by
    have hv : 16/9 ≤ m^2-1 := by nlinarith only [hm]
    unfold rateE
    linarith only [hY,a_growth hx hm₁ hm'.le,mul_le_mul_of_nonneg_right hv hf.le]
  have hW : -rateW m A x y ≤ 7/2*(2-m)*ad x 4 := by
    have h₁ := (a_mono hx).monotoneOn hm₀.le (by norm_num : (0:ℝ) ≤ 2) hm'.le
    have h₂ := (a_mono hx).monotoneOn (show 0 ≤ m+2 by linarith) ht.le (show m+2 ≤ 4 by linarith)
    have h₃ : delta x m ≤ delta x 2 := by
      unfold delta; rw [show (2:ℝ)+2=4 by norm_num]
      linarith only [h₁,h₂]
    have h₄ : delta x 2 ≤ 4*ad x 4 := by
      unfold delta; rw [show (2:ℝ)+2=4 by norm_num]
      linarith only [a_upper hx zero_le_one (show (1:ℝ) ≤ 4 by norm_num) le_rfl,
        a_upper hx zero_le_one (show (1:ℝ) ≤ 2 by norm_num) (show (2:ℝ) ≤ 4 by norm_num)]
    have hu' := (h.ratio_endpoint hA).trans (endpoint_le hx hm₁ hm')
    have hp := endpoint_pos hx (show (0:ℝ) < 2 by norm_num)
    have h₅ : ratio m A x y*delta x m ≤ endpoint x 2*delta x 2+(2-m)*(4*ad x 4) := by
      linarith only [mul_le_mul_of_nonneg_left h₃ hp.le,
        mul_le_mul_of_nonneg_left (h₃.trans h₄) (sub_nonneg.mpr hm'.le),
        mul_le_mul_of_nonneg_right hu' hd.le]
    unfold rateW rateY
    rw [abs_of_nonneg (sub_nonneg.mpr hm₁)]
    linarith only [constant_two hx,h₁,h₅,
      a_upper hx (sub_nonneg.mpr hm₁) (show m-1 ≤ 1 by linarith) (show (1:ℝ) ≤ 4 by norm_num),
      a_upper hx (show 0 ≤ m+2 by linarith) (show m+2 ≤ 4 by linarith) le_rfl]
  exact ⟨by linarith only [hE,hf],by
    linarith only [hW,mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hm'.le)]⟩

end
end FourCycles.SinhPair
