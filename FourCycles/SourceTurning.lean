module

public import FourCycles.SignedTurning

@[expose] public section

/-! # Negative curvature beyond the turning pole (Lemma 10.6) -/

noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)
include s

theorem far_negative {y : ℝ} (hy : p.A < y) (hq : p.q < 0) (hb : p.k*p.A+p.q*y ≤ 0)
    (hw : 0 ≤ W p y) (hs : slope p y ≤ p.γ) : C2 p y < 0 := by
  have hA := s.h.reg.1
  have hpos := hA.trans hy
  have hd := sub_pos.mpr hy
  have hU := U_right p hpos hy
  have hh := s.pole_far hy hq hb
  have hY : 0 < smooth p y := by
    rw [s.force_eq hpos hy.ne'] at hw
    apply pos_of_mul_pos_right _ (S_pos p hpos).le
    linarith only [hw,mul_pos_of_neg_of_neg (s.h.gamma hq) hh.2]
  have hG : G p y ≤ 0 := by
    rw [slope_eq p hpos hy.ne'] at hs
    exact nonpos_of_mul_nonpos_right (by linarith only [hs]) hU
  have hge := G_eq p hpos hy.ne'
  have hX : 0 < X p y := pos_of_mul_pos_right (by linarith only [hge,hG,mul_pos s.h.hk hY]) hpos.le
  have hE : Gd p y ≤ (p.q-2/(1+y))*X p y := by
    have h := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg s.α (sq_nonneg (y-p.A)))
      (show 0 ≤ 2*p.A/(y-p.A)+2/(1+y) by positivity)
    unfold Gd rd bd X
    simp only [div_eq_mul_inv] at *
    linarith only [h]
  apply div_neg_of_neg_of_pos _ (heightD_right p hpos hy)
  rcases le_or_gt 0 (Ud p y) with h | h
  · have hg' : Gd p y < 0 := hE.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr (hq.trans (by positivity))) hX)
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos h hG) (mul_neg_of_pos_of_neg hU hg')
  have hcoef : U p y*(p.q-2/(1+y))-y*Ud p y < 0 := by
    have he : U p y*(p.q-2/(1+y))-y*Ud p y =
        y^2*(y*(p.k*p.A+p.q*y)+(p.q-3)*y+(4-p.q)*p.A)/((y-p.A)*(1+y))^2 := by
      unfold U Ud Params.k
      field_simp
      ring
    have ht : y*(p.k*p.A+p.q*y)+(p.q-3)*y+(4-p.q)*p.A < 0 := by
      linarith only [hA,hh.1,mul_nonpos_of_nonneg_of_nonpos hpos.le hb,mul_neg_of_neg_of_pos hq hd]
    rw [he]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hpos) ht) (by positivity)
  rw [hge]
  linarith only [mul_neg_of_neg_of_pos hcoef hX,mul_neg_of_neg_of_pos h (mul_pos s.h.hk hY),
    mul_le_mul_of_nonneg_left hE hU.le]

theorem large_falls {y : ℝ} (hy : p.A < y) (hq : p.q < 0) (hA : 1 ≤ p.A) : Gd p y < 0 := by
  rcases le_or_gt 0 (p.k*p.A+p.q*y) with h | h
  · exact s.near_falls hy hq h
  have hh := (s.pole_far hy hq h.le).1
  have h₃ : 3 < y := by linarith
  have hp : 0 < y := by linarith
  have hd := sub_pos.mpr hy
  have hP : 0 < 1+2*p.q := by linarith [s.h.lo]
  have hr : rd p y < p.q/y^2 := by
    have he : rd p y = (p.q*(1+y)-2)/(1+y)^3 := by unfold rd;field_simp
    rw [he,div_lt_div_iff₀ (by positivity) (sq_pos_of_pos hp)]
    linarith only [mul_pos hP (show 0 < (1+y)*(1+2*y) by positivity),
      mul_pos (show 0 < y-3 by linarith) hp,h₃]
  have ht : p.q/y^2 < bd p y := by
    have he : bd p y = (p.q*(y-p.A)+2*p.A)/(y-p.A)^3 := by unfold bd;field_simp
    rw [he,div_lt_div_iff₀ (sq_pos_of_pos hp) (by positivity)]
    have hA' := s.h.reg.1
    have hpt := mul_pos hd (show 0 < 2*y-p.A by linarith)
    have hh' : 0 < p.q*(y-p.A)*(2*y-p.A)+2*y^2 := by
      linarith only [mul_pos (show 0 < 1+p.q by linarith) hpt,mul_pos hA' (show 0 < 3*y-p.A by linarith)]
    linarith only [mul_pos hA' hh']
  unfold Gd
  linarith only [mul_lt_mul_of_pos_left hr s.hβ,mul_le_mul_of_nonpos_left ht.le s.α,
    mul_neg_of_pos_of_neg (show 0 < p.β+p.α by linarith [s.sum]) (div_neg_of_neg_of_pos hq (sq_pos_of_pos hp))]

theorem positive_part {y : ℝ} (hy : p.A < y) (hq : p.q < 0) (hA : 1 ≤ p.A)
    (hs : p.γ ≤ slope p y) : C2 p y < 0 := by
  have hp := s.h.reg.1.trans hy
  have hu := U_right p hp hy
  rw [slope_eq p hp hy.ne'] at hs
  have hg : 0 ≤ G p y := nonneg_of_mul_nonneg_right (by linarith only [hs]) hu
  exact div_neg_of_neg_of_pos (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonpos_of_nonneg (Ud_neg p hp hy.ne' (.inr hA)).le hg)
    (mul_neg_of_pos_of_neg hu (s.large_falls hy hq hA))) (heightD_right p hp hy)

end FourCycles.Saddle.CommonSource
