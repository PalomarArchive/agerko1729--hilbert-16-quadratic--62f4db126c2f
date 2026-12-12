module

public import FourCycles.PoleShape

@[expose] public section

/-! # Strict convexity in height after the minimum of the interior slope -/
namespace FourCycles.PoleBasis.Mix
noncomputable section

variable (c : Mix) {x : ℝ}

theorem first_above (hc : c.valid) (hx : c.b < x) (hu : 2*c.u x < 1+x) :
    c.d*D1 c.a c.b x < c.first x := by
  have hp : 0 < c.u x := sub_pos.mpr hx
  have hv : 0 < 1+x := by linarith [hc.1]
  have he : c.first x-c.d*D1 c.a c.b x =
      (1+x)*(c.c₁*((1+x)-2*c.u x)/(c.u x)^2+
        c.c₂*(2*(1+x)-2*c.u x)/(c.u x)^3+
        c.c₃*(3*(1+x)-2*c.u x)/(c.u x)^4) := by
    rw [c.inner₁ hx]
    unfold D1 Y Y1
    field_simp; ring
  apply sub_pos.mp
  rw [he]
  obtain ⟨h₁,h₂,h₃⟩ := c.coeff hc
  have ht := sub_pos.mpr hu
  have ht₂ : 0 < 2*(1+x)-2*c.u x := by linarith
  have ht₃ : 0 < 3*(1+x)-2*c.u x := by linarith
  positivity

theorem second_below (hc : c.valid) (hx : c.b < x) : c.second x < c.d*D2 c.a c.b x := by
  have hp : 0 < c.u x := sub_pos.mpr hx
  have hv := hc.1
  have he : c.d*D2 c.a c.b x-c.second x =
      2*(c.c₁*(1+c.b)^2+2*c.c₂*(1+c.b)+c.c₃)/(c.u x)^3+
      6*(c.c₂*(1+c.b)^2+2*c.c₃*(1+c.b))/(c.u x)^4+
      12*c.c₃*(1+c.b)^2/(c.u x)^5 := by
    rw [c.inner₂ hx]
    unfold D2 Y Y1 Y2
    field_simp
    unfold u
    ring
  apply sub_pos.mp
  rw [he]
  obtain ⟨h₁,h₂,h₃⟩ := c.coeff hc
  positivity

theorem H_positive (hc : c.valid) (hx : c.b < x) (hH : 0 < H c.a c.b x) :
    2*c.u x < 1+x := by
  have hz := hc.1.trans hx
  have hn : 0 < c.u x := sub_pos.mpr hx
  have ha : 0 < c.a := by linarith [hc.1,hc.2.1]
  have hh : 2/(1+x) < (c.a+2+4*x)/(x*(1+x)) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_right (by linarith : 2*x < c.a+2+4*x)
      (by positivity : 0 < 1+x)]
  unfold H at hH
  rw [show c.b-x= -c.u x by unfold u; ring,neg_div_neg_eq] at hH
  have he := (div_lt_div_iff₀ (by positivity) hn).mp (hh.trans (sub_pos.mp hH))
  linarith

theorem valley (hc : c.valid) (hx : c.b < x) (hd : c.descending x) :
    L (H c.a c.b x) (c.first x) (c.second x) < 0 := by
  rcases le_or_gt (H c.a c.b x) 0 with hH | hH
  · exact sub_neg.mpr ((c.second_down hc hx hd).trans_le (mul_nonneg_of_nonpos_of_nonpos hH hd.2))
  have hv : 0 < 1+x := by linarith [hc.1]
  have h₁ := c.first_above hc hx (c.H_positive hc hx hH)
  have h₂ := c.second_below hc hx
  have he : 2*c.a-2*c.b-1-3*x < 0 := by
    by_contra! h
    exact (h₁.trans_le hd.2).not_ge (mul_nonneg hc.2.2.1.le (mul_nonneg hv.le h))
  have hj := sub_pos.mpr hc.2.1
  have ht : 0 ≤ x-(2*c.a-2*c.b-1)/3 := by linarith
  have hh := D_inner_concave hj hc.1 ht
  dsimp only at hh
  rw [show (1+5*c.b+(2*c.a-1-5*c.b))/2=c.a by ring,
    show c.b+((2*c.a-1-5*c.b)/3+(x-(2*c.a-2*c.b-1)/3))=x by ring] at hh
  unfold L at hh ⊢
  linarith only [mul_neg_of_pos_of_neg hc.2.2.1 hh,h₂,mul_lt_mul_of_pos_left h₁ hH]

end
end FourCycles.PoleBasis.Mix
