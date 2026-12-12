module

public import FourCycles.ResponseCompare

@[expose] public section

/-! # Spatial derivatives and the decreasing sector of the first response -/

namespace FourCycles.Response.Order
open Set Real
noncomputable section

def left (v : ℝ) := (1-3*v)/(1+v)^3
def right (v : ℝ) := (1+3*v)/(1-v)^3
def Bz (t v : ℝ) := 2*(exp (t/2)*left v + exp (-t/2)*right v)
def K (t v : ℝ) := 2*v^2*Bz t v

variable {t v : ℝ}

theorem B_deriv (t : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : HasDerivAt (B t) (Bz t v) v := by
  have hp := hv.1
  have hq := sub_pos.mpr hv.2
  have hd := hasDerivAt_id v
  have hl := hd.const_add 1
  have hr := hd.const_sub 1
  apply ((hd.const_mul 2).mul
    (((hr.const_mul (exp (t/2))).div (hl.pow 2) (by dsimp; positivity)).add
      ((hl.const_mul (exp (-t/2))).div (hr.pow 2) (by dsimp; positivity)))).congr_deriv
  dsimp [Bz,left,right]; field_simp; ring

theorem velocity_deriv (t T : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (velocity t T) (-(T+K t v)/(2*v^2)) v := by
  have hp := hv.1
  apply (((hasDerivAt_const v T).div ((hasDerivAt_id v).const_mul 2)
    (by dsimp; positivity)).sub (B_deriv t hv)).congr_deriv
  dsimp [K]; field_simp; ring

theorem decreasing (t T : ℝ) {s : Set ℝ} (hc : Convex ℝ s) (hs : s ⊆ Ioo 0 1)
    (hK : ∀ v ∈ s, 0 < T+K t v) : StrictAntiOn (velocity t T) s := by
  apply strictAntiOn_of_deriv_neg hc (fun v hv => (velocity_deriv t T (hs hv)).continuousAt.continuousWithinAt)
  intro v hv
  have hh := interior_subset hv
  have hp := (hs hh).1
  rw [(velocity_deriv t T (hs hh)).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (hK v hh)) (by positivity)

theorem left_bound (hv : v ∈ Ioo (0:ℝ) 1) : -1/4 ≤ left v := by
  have hp := hv.1
  unfold left
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [show 0 ≤ (1-v)^2*(v+5) by positivity]

theorem right_pos (hv : v ∈ Ioo (0:ℝ) 1) : 0 < right v := by
  have hp := hv.1
  have hq := sub_pos.mpr hv.2
  unfold right; positivity

theorem Bz_lower (t : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : -exp (t/2)/2 < Bz t v := by
  unfold Bz
  linarith [mul_le_mul_of_nonneg_left (left_bound hv) (exp_pos (t/2)).le,
    mul_pos (exp_pos (-t/2)) (right_pos hv)]

theorem Bz_small (he : (exp (t/2))^2 ≤ 27) (hv : v ∈ Ioo (0:ℝ) 1) : 0 < Bz t v := by
  have hp := hv.1
  have hq := sub_pos.mpr hv.2
  rcases le_or_gt v (1/3) with hh | hh
  · have h : 0 ≤ left v := div_nonneg (by linarith) (by positivity)
    have := right_pos hv
    unfold Bz; positivity
  have hb : (1-v)^3 < (2/3:ℝ)^3 := pow_lt_pow_left₀ (by linarith) hq.le (by decide)
  have hl : 27/4 < right v := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  rw [Bz,neg_div,exp_neg]
  have hv₁ : exp (t/2)/4 < (exp (t/2))⁻¹*right v := by
    rw [inv_mul_eq_div]
    apply (lt_div_iff₀ (exp_pos _)).mpr
    linarith
  linarith [mul_le_mul_of_nonneg_left (left_bound hv) (exp_pos (t/2)).le]

/-- The cubic inequality is a convenient formulation of v ≥ tanh(t/6). -/
def high (t v : ℝ) : Prop := (exp (t/2))^2*(1-v)^3 ≤ (1+v)^3

theorem high.increases {w : ℝ} (h : high t v) (hv : 0 < v) (hw : w < 1) (hvw : v ≤ w) :
    high t w := by
  unfold high at *
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3)
    (sq_nonneg _)).trans (h.trans (pow_le_pow_left₀ (by linarith) (by linarith) 3))

theorem high.compare (h : high t v) (hv : v ∈ Ioo (0:ℝ) 1) :
    exp (t/2)/(1+v)^3 ≤ exp (-t/2)/(1-v)^3 := by
  have hp := hv.1
  have hq := sub_pos.mpr hv.2
  have he := exp_pos (t/2)
  unfold high at h
  rw [neg_div,exp_neg]
  field_simp
  linarith only [h]

theorem high.Bz_pos (h : high t v) (hv : v ∈ Ioo (0:ℝ) 1) : 0 < Bz t v := by
  have hp := hv.1
  have ha := mul_le_mul_of_nonneg_right (h.compare hv) (show 0 ≤ 1+3*v by positivity)
  have hb : 0 < exp (t/2)/(1+v)^3 := by positivity
  unfold Bz left right
  simp only [div_eq_mul_inv] at *
  linarith only [ha,hb]

end
end FourCycles.Response.Order
