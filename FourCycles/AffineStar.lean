module

public import FourCycles.AffineResponse
public import FourCycles.ResponseSpatial
public import FourCycles.QuarterBounds

@[expose] public section

/-! # The quarter-slope bracket (Lemma 3.10) -/

namespace FourCycles.Response.Order.Affine
open Real Set
noncomputable section
variable {t v : ℝ}

private theorem log_bound {a : ℝ} (ha : 1 ≤ a) :
    6*log a ≤ 2*(a-1/a)+2*(a^2-1)/(a^2+1) := by
  let f := fun x : ℝ => 2*(x-1/x)+2*(x^2-1)/(x^2+1)-6*log x
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (2*(x-1)^4*(x^2+x+1)/(x^2*(x^2+1)^2)) x := by
    have hi := hasDerivAt_id x
    have hu := (hi.sub ((hasDerivAt_const x (1:ℝ)).div hi hx.ne')).const_mul 2
    have hv := (((hi.pow 2).sub_const 1).const_mul 2).div ((hi.pow 2).add_const 1)
      (by dsimp; positivity)
    apply ((hu.add hv).sub ((hasDerivAt_log hx.ne').const_mul 6)).congr_deriv
    dsimp; field_simp; ring
  have hm : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have h : 0 < x := interior_subset hx
    rw [(hd x h).deriv]
    positivity
  have hh := hm (show (1:ℝ) ∈ Ioi 0 by norm_num) (zero_lt_one.trans_le ha) ha
  simpa [f] using hh

theorem star_mem (ht : 0 < t) : Z 0 t ∈ Ioo 0 1 :=
  Zmem le_rfl ht (by simpa using pi_pos.le)

theorem star_high (ht : 0 < t) : high t (Z 0 t) := by
  let a := exp (t/6)
  have ha : 1 < a := one_lt_exp_iff.mpr (by positivity)
  have hp : 0 < a := by linarith
  have h := log_bound ha.le
  rw [show log a = t/6 by simp [a]] at h
  have he : exp (t/2) = a^3 := by
    unfold a; rw [← exp_nat_mul]; congr 1; ring
  have hh : (a^2-1)/(a^2+1) ≤ Z 0 t := by
    unfold Z
    apply (div_le_div_iff₀ (by positivity) (L_pos 0 ht)).mpr
    simp only [R,L,c,d,zero_mul,cos_zero,if_true,sinh_eq,cosh_eq,exp_neg,he]
    have h₁ : t*(a^2+1) ≤ 2*(a-1/a)*(a^2+1)+2*(a^2-1) := by
      have hv := mul_le_mul_of_nonneg_right h (show 0 ≤ a^2+1 by positivity)
      rw [add_mul,div_mul_cancel₀ _ (show a^2+1 ≠ 0 by positivity)] at hv
      linarith only [hv]
    have hid : (a^3-(a^3)⁻¹)*(a^2+1)-(a^3+(a^3)⁻¹-2)*(a^2-1)
        = 2*(a-1/a)*(a^2+1)+2*(a^2-1) := by field_simp; ring
    linarith only [h₁,hid]
  have hv := (div_le_iff₀ (by positivity : 0 < a^2+1)).mp hh
  have hm := (star_mem ht).2
  have hpos : 0 ≤ a^2*(1-Z 0 t) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hm.le)
  have hu := pow_le_pow_left₀ hpos (show a^2*(1-Z 0 t) ≤ 1+Z 0 t by linarith) 3
  unfold high
  rw [he]
  linarith only [hu]

theorem star_D (ht : 0 < t) :
    D 0 t = 4*Z 0 t*((exp (t/2)-1)/(1+Z 0 t)+(1-exp (-t/2))/(1-Z 0 t)) := by
  have hm := star_mem ht
  have hp := hm.1
  have hq := sub_pos.mpr hm.2
  have hr : 1-(Z 0 t)^2 ≠ 0 := by nlinarith [hm.2]
  rw [D,(exp_eq 0 ht).1,(exp_eq 0 ht).2]
  simp only [c,d,zero_mul,cos_zero,if_true]
  field_simp; ring

theorem star_pos (ht : 0 < t) : 0 < D 0 t := by
  have hm := star_mem ht
  have hp := hm.1
  have hq : 0 < 1-(Z 0 t)^2 := by nlinarith [hm.2]
  simp only [D,d,if_true]
  positivity

theorem star_large (ht : 0 < t) (he : 27 < (exp (t/2))^2) : exp (t/2) < D 0 t := by
  have hm := star_mem ht
  have hp := hm.1
  have hq := sub_pos.mpr hm.2
  have h := star_high ht
  have hz : 1/2 < Z 0 t := by
    by_contra! hn
    have hratio : 1+Z 0 t ≤ 3*(1-Z 0 t) := by linarith
    have hi := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Z 0 t) hratio 3
    unfold high at h
    linarith only [h,hi,mul_lt_mul_of_pos_right he (pow_pos hq 3)]
  have he₁ : 4 < exp (t/2) := by nlinarith [exp_pos (t/2)]
  have he₂ : exp (-t/2) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hv : exp (t/2) < 4*Z 0 t*((exp (t/2)-1)/(1+Z 0 t)) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr hz) (sub_pos.mpr he₁)]
  rw [star_D ht,mul_add]
  exact lt_of_lt_of_le hv (le_add_of_nonneg_right (by positivity))

theorem bracket (ht : 0 < t) (hv : v ∈ Ioo (0:ℝ) 1) : 0 < D 0 t+K t v := by
  have hp := hv.1
  unfold K
  rcases le_or_gt ((exp (t/2))^2) 27 with h | h
  · have := Bz_small h hv
    have := star_pos ht
    positivity
  have hm := mul_lt_mul_of_pos_left (Bz_lower t hv) (show 0 < 2*v^2 by positivity)
  have he := mul_lt_mul_of_pos_left (show v^2 < 1 by nlinarith [hv.2]) (exp_pos (t/2))
  linarith only [hm,he,star_large ht h]

theorem star_ratio (ht : 0 < t) : Quarter.rStar t = (1+Z 0 t)/(1-Z 0 t) := by
  obtain ⟨he,hi⟩ := exp_eq 0 ht
  simp only [c,d,zero_mul,cos_zero,if_true] at he hi
  have he' : exp (t/2)-1-t/2 = L 0 t*(1+Z 0 t) := by linarith only [he]
  have hi' : 1+(t/2-1)*exp (t/2) = exp (t/2)*L 0 t*(1-Z 0 t) := by
    have hu := congrArg (exp (t/2)*·) hi
    rw [neg_div,exp_neg,mul_inv_cancel₀ (exp_ne_zero _)] at hu
    linarith only [hu]
  have hl := L_pos 0 ht
  rw [Quarter.rStar,he',hi',← mul_assoc,mul_div_mul_left _ _ (by positivity)]

theorem star_duration (ht : 0 < t) : Quarter.TStar t = D 0 t := by
  have hz := star_mem ht
  have hp := hz.1
  have hq := sub_pos.mpr hz.2
  have hu : 1-(Z 0 t)^2 ≠ 0 := by nlinarith [hz.2]
  rw [Quarter.TStar,star_ratio ht]
  simp only [D,d,if_true]
  field_simp; ring

end
end FourCycles.Response.Order.Affine
