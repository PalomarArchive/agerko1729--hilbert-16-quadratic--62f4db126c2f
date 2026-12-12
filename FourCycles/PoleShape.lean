module

public import FourCycles.PoleInner

@[expose] public section

/-! # The descending branch of the slope deficit in §10 -/
namespace FourCycles.PoleBasis.Mix
open Set
noncomputable section

variable (c : Mix) {z x y : ℝ}
def R (z : ℝ) := 2*c.Y z+(1+z)*c.Y1 z

theorem first_R (hz : c.b < z) : c.first z = (1+z)*c.R z := by
  rw [c.inner₁ hz]; unfold R; ring

theorem Rd (hz : c.b < z) : HasDerivAt c.R (3*c.Y1 z+(1+z)*c.Y2 z) z := by
  apply (((c.Yd hz).const_mul 2).add
    (((hasDerivAt_id z).const_add 1).mul (c.Y1d hz))).congr_deriv
  dsimp; ring

theorem tangent (hc : c.valid) (hx : c.b < x) (hy : c.b < y) :
    c.Y y ≤ c.Y x+(y-x)*c.Y1 x := by
  rcases lt_trichotomy x y with hl | rfl | hl
  · obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope c.Y c.Y1 hl
      (fun _ hu => (c.Yd (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun _ hu => c.Yd (hx.trans hu.1))
    have hh := c.falling hc hx (hx.trans hs.1) hs.1
    rw [he,div_lt_iff₀ (sub_pos.mpr hl)] at hh
    linarith
  · simp
  · obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope c.Y c.Y1 hl
      (fun _ hu => (c.Yd (hy.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun _ hu => c.Yd (hy.trans hu.1))
    have hh := c.falling hc (hy.trans hs.1) hx hs.2
    rw [he,lt_div_iff₀ (sub_pos.mpr hl)] at hh
    linarith

theorem pos_range (hc : c.valid) (hx : c.b < x) (h : 0 < c.Y x) : x < c.a-c.b := by
  obtain ⟨h₁,h₂,h₃⟩ := c.coeff hc
  have hu : 0 < c.u x := sub_pos.mpr hx
  unfold Y at h
  have he : 0 < c.d*(c.a-c.b-x) := by
    linarith only [h,div_pos h₁ hu,div_pos h₂ (pow_pos hu 2),div_pos h₃ (pow_pos hu 3)]
  exact sub_pos.mp (pos_of_mul_pos_right he hc.2.2.1.le)

theorem up_small (hc : c.valid) (ha : c.a < 1)
    (hx : c.b < x) (hy : c.b < y) (hp : 0 < c.Y y) (hs : 0 < c.Y1 x) :
    0 < c.R x := by
  have hz : 0 < x := hc.1.trans hx
  have hu : 0 < c.u x := sub_pos.mpr hx
  unfold R
  by_cases hb : 2*x ≤ c.a
  · obtain ⟨_,h₂,h₃⟩ := c.coeff hc
    have he : c.Y x + c.u x*c.Y1 x =
        c.d*(c.a-2*x)+c.c₂/(c.u x)^2+2*c.c₃/(c.u x)^3 := by
      unfold Y Y1
      field_simp
      unfold u
      ring
    have hp₀ := hc.2.2.1
    have hr := sub_nonneg.mpr hb
    have he₀ : 0 < c.Y x + c.u x*c.Y1 x := by rw [he]; positivity
    have hlt : 2*c.u x < 1+x := by unfold u; linarith [hc.1]
    linarith only [he₀,mul_lt_mul_of_pos_right hlt hs]
  have he := c.tangent hc hx hy
  have hr := c.pos_range hc hy hp
  have hlt : 2*(y-x) < 1+x := by linarith [hc.1]
  linarith only [he,hp,mul_lt_mul_of_pos_right hlt hs]

def descending (x : ℝ) : Prop := c.Y1 x ≤ 0 ∧ c.first x ≤ 0

theorem descending_of_nonneg (hc : c.valid) (hx : c.b < x)
    (hp : 0 ≤ c.value x) (hf : c.first x ≤ 0) : c.descending x := by
  refine ⟨?_,hf⟩
  have hv : 0 < 1+x := by linarith [hc.1]
  rw [c.inner hx] at hp
  have hy : 0 ≤ c.Y x := nonneg_of_mul_nonneg_right hp (sq_pos_of_pos hv)
  by_contra! hh
  rw [c.inner₁ hx] at hf
  exact hf.not_gt (by positivity)

theorem descending_of_small (hc : c.valid) (ha : c.a < 1) (hx : c.b < x)
    (hy : c.b < y) (hp : 0 < c.value y) (hf : c.first x ≤ 0) : c.descending x := by
  refine ⟨?_,hf⟩
  rw [c.inner hy] at hp
  have hY := pos_of_mul_pos_right hp (sq_nonneg (1+y))
  by_contra! hh
  rw [c.first_R hx] at hf
  exact hf.not_gt (mul_pos (by linarith [hc.1]) (c.up_small hc ha hx hy hY hh))

theorem second_down (hc : c.valid) (hx : c.b < x) (hd : c.descending x) :
    c.second x < 0 := by
  have hp : 0 < 1+x := by linarith [hc.1]
  have hr : c.R x ≤ 0 := nonpos_of_mul_nonpos_right ((c.first_R hx) ▸ hd.2) hp
  unfold R at hr
  rw [c.inner₂ hx]
  linarith only [hr,mul_nonpos_of_nonneg_of_nonpos hp.le hd.1,
    mul_neg_of_pos_of_neg (sq_pos_of_pos hp) (c.concave hc hx)]

theorem downstream (hc : c.valid) (hx : c.b < x) (hd : c.descending x) (hy : x < y) :
    c.Y1 y < 0 ∧ c.first y < 0 := by
  have hp : 0 < 1+x := by linarith [hc.1]
  have hr : c.R x ≤ 0 := nonpos_of_mul_nonpos_right ((c.first_R hx) ▸ hd.2) hp
  have ha : StrictAntiOn c.R (Ici x) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici x)
      (fun _ ht => (c.Rd (hx.trans_le ht)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    have ht' := hx.trans ht
    rw [(c.Rd ht').deriv]
    exact add_neg (mul_neg_of_pos_of_neg (by norm_num) ((c.falling hc hx ht' ht).trans_le hd.1))
      (mul_neg_of_pos_of_neg (by linarith [hc.1]) (c.concave hc ht'))
  refine ⟨(c.falling hc hx (hx.trans hy) hy).trans_le hd.1,?_⟩
  rw [c.first_R (hx.trans hy)]
  exact mul_neg_of_pos_of_neg (by linarith) ((ha (mem_Ici.mpr le_rfl) hy.le hy).trans_le hr)

end
end FourCycles.PoleBasis.Mix
