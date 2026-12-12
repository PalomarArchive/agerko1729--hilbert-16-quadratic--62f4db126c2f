module

public import FourCycles.StableLogarithmic

@[expose] public section

/-! # Concavity and convexity of reciprocal slope powers (§9) -/

namespace FourCycles.One.Stable.Power
open Set
noncomputable section
set_option maxHeartbeats 1000000

variable {a b c x y e : ℝ} {p : Params}

def free (c x : ℝ) := x^2*(c-x)/(1+x)^3
def freeJ (c x : ℝ) := 2-3*Z x (-1)+Z x c

theorem free_eq (ha : x ≠ a) : ζ a a c x = free c x := by
  unfold ζ free
  rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha)]
  ring

theorem freeJ_eq (a c x : ℝ) : J a a c x = freeJ c x := by unfold J freeJ;ring

theorem freeJ_sign (hx : 0 < x) (hc : x < c) :
    freeJ c x = (ξ c-x)*(3+c)/((1+x)*(c-x)) := by
  have hh := hx.trans hc
  have hxc := sub_pos.mpr hc
  unfold freeJ Z ξ
  rw [show x - -1 = 1+x by ring,show x-c=-(c-x) by ring]
  field_simp;ring

theorem free_rise (hc : 0 < c) : StrictMonoOn (free c) (Ioc 0 (ξ c)) := by
  have hξ : ξ c < c := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have h (x : ℝ) (hx : 0 < x) : HasDerivAt (free c) (x*(2*c-(3+c)*x)/(1+x)^4) x := by
    have d := hasDerivAt_id' x
    convert! ((d.pow 2).mul (d.const_sub c)).div ((d.const_add 1).pow 3)
      (by change (1+x)^3 ≠ 0;positivity) using 1
    simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
    field_simp;ring
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun _ hx => (h _ hx.1).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro x hx
  rw [(h x hx.1).deriv]
  have hh : x*(3+c) < 2*c := (lt_div_iff₀ (by positivity)).mp hx.2
  have := hx.1
  have : 0 < 2*c-(3+c)*x := by linarith
  positivity

structure Rows (p : Params) (b c e : ℝ) : Prop where
  H : p.saddleRange
  sorted : p.A ≤ b
  sep : b < c
  pos : 0 < e
  left : ∀ x ∈ Ioo 0 p.A, 0 < J p.A b c x ∧ testSign p.A b c x p.q e < 0
  right : ∀ x ∈ Ioo (max b (ξ c)) c, 0 < testSign p.A b c x p.q e

theorem Range.rows (h : Range p b c) (hs : p.A ≤ b) : Rows p b c (power (index p) b) := by
  have w := h.shape hs
  refine ⟨h.H,hs,h.bc,w.exponent,fun x hx => ?_,fun x hx => ?_⟩
  · rw [h.eqn];exact w.left hx
  rw [h.eqn];exact w.right hx

theorem Range.freeRows (h : Range p b c) (hs : b ≤ p.A) : ∃ e, Rows p p.A c e := by
  obtain ⟨m,hm,w⟩ := h.virtual hs
  have hq : 1/(1+m) ≤ p.q := by
    rw [h.eqn]
    exact one_div_le_one_div_of_le (by linarith [h.pos]) (by linarith)
  refine ⟨power m p.A,h.H,le_rfl,h.ac,w.exponent,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨h₁,h₂⟩ := w.left hx
    refine ⟨h₁,lt_of_le_of_lt ?_ h₂⟩
    unfold testSign
    linarith only [mul_le_mul_of_nonneg_right hq h₁.le]
  have h₁ := w.right hx
  have h₀ := h.H.1.trans ((le_max_left _ _).trans_lt hx.1)
  have hC := h₀.trans hx.2
  have hj : J p.A p.A c x < 0 := by
    rw [freeJ_eq,freeJ_sign h₀ hx.2]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ((le_max_right _ _).trans_lt hx.1))
      (by positivity)) (mul_pos (by positivity) (sub_pos.mpr hx.2))
  apply h₁.trans_le
  unfold testSign
  linarith only [mul_le_mul_of_nonpos_right hq hj.le]

namespace Rows
variable (w : Rows p b c e)
include w

theorem zleft (hx : x ∈ Ioo 0 p.A) : 0 < ζ p.A b c x :=
  positive_left hx (hx.2.trans_le w.sorted) ((hx.2.trans_le w.sorted).trans w.sep)

theorem zright (hx : x ∈ Ioo b c) : 0 < ζ p.A b c x :=
  positive_right (w.H.1.trans (w.sorted.trans_lt hx.1)) (w.sorted.trans_lt hx.1) hx.1 hx.2

theorem positive (hx : x ∈ Ioo 0 p.A) : 0 < dpow p b c e x := by
  rw [dpow,rate_left p hx.1]
  have hh := mul_pos (mul_pos (mul_pos w.pos (Real.rpow_pos_of_pos (w.zleft hx) (-e)))
    (w.left x hx).1) (Third.L_pos p hx)
  unfold powζ;linarith only [hh]

theorem early (hx : x ∈ Ioo b c) (h : x ≤ ξ c) : dpow p b c e x ≤ 0 := by
  have ha := w.sorted.trans_lt hx.1
  have h₀ := w.H.1.trans ha
  have hc := h₀.trans hx.2
  have he : 0 ≤ freeJ c x := by
    rw [freeJ_sign h₀ hx.2]
    have := sub_nonneg.mpr h
    have := sub_pos.mpr hx.2
    positivity
  have h₁ : Z x p.A ≤ Z x b := div_le_div_of_nonneg_left h₀.le (sub_pos.mpr hx.1)
    (sub_le_sub_left w.sorted _)
  have hj : 0 ≤ J p.A b c x := by unfold freeJ at he;unfold J;linarith only [he,h₁]
  rw [dpow,rate_right p h₀]
  have hh := mul_nonneg (mul_nonneg (mul_nonneg w.pos.le (Real.rpow_pos_of_pos (w.zright hx) (-e)).le)
    hj) (Third.R_pos p w.H.1 ha).le
  unfold powζ;linarith only [hh]

theorem concave : StrictMonoOn (dpow p b c e) (Ioo 0 p.A) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 p.A) := dpow_d (e := e) hx.1 hx.2.ne
    (hx.2.trans_le w.sorted).ne ((hx.2.trans_le w.sorted).trans w.sep).ne (w.zleft hx)
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro x hx
  rw [(hd _ hx).deriv,rate_left p hx.1]
  exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos w.pos (Real.rpow_pos_of_pos (w.zleft hx) _)) (neg_neg_of_pos (Third.L_pos p hx)))
    (w.left x hx).2) hx.1

theorem convex : StrictMonoOn (dpow p b c e) (Ioo (max b (ξ c)) c) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (max b (ξ c)) c) := dpow_d (e := e)
    (w.H.1.trans (w.sorted.trans_lt ((le_max_left _ _).trans_lt hx.1)))
    (w.sorted.trans_lt ((le_max_left _ _).trans_lt hx.1)).ne'
    ((le_max_left _ _).trans_lt hx.1).ne' hx.2.ne (w.zright ⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩)
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro x hx
  have hr := (le_max_left b (ξ c)).trans_lt hx.1
  have ha := w.sorted.trans_lt hr
  have h₀ := w.H.1.trans ha
  rw [(hd _ hx).deriv,rate_right p h₀]
  exact div_pos (mul_pos (mul_pos (mul_pos w.pos (Real.rpow_pos_of_pos (w.zright ⟨hr,hx.2⟩) _))
    (Third.R_pos p w.H.1 ha)) (w.right x hx)) h₀

end Rows

end
end FourCycles.One.Stable.Power
