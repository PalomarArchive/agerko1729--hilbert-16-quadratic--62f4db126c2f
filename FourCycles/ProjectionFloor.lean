module

public import FourCycles.ChordWidth

@[expose] public section

/-! # The lower projection bound at positive index (Lemma 2.6) -/

noncomputable section
open Set
namespace FourCycles.DoubleParams

private def J (r l x : ℝ) :=
  x^(-r) * (-x/(r-1)+(l+1)/r-l/((r+1)*x))

private theorem Jd (r l : ℝ) (hr : 1 < r) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (J r l) (x^(-r)/x^2*(x-l)*(x-1)) x := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hr' := (sub_pos.mpr hr).ne'
  have hi := hasDerivAt_id' x
  have hd := ((hi.neg.div_const (r-1)).add_const ((l+1)/r)).sub
    ((hasDerivAt_const x l).div (hi.const_mul (r+1)) (by positivity))
  refine ((Real.hasDerivAt_rpow_const (p := -r) (Or.inl hx.ne')).mul hd).congr_deriv ?_
  rw [Real.rpow_sub hx,Real.rpow_one]
  dsimp
  field_simp
  ring

private theorem Jneg (r l h : ℝ) (hr : 1 < r) (hl : l < h) (hh : 1 < h) :
    J r l h < 0 := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hr' := sub_pos.mpr hr
  have hx : 0 < h := zero_lt_one.trans hh
  have he : J r l h =
      -h^(-r) * (2*h^2+(r-1)*h*((h-l)+(h-1))+(r-1)*r*(h-l)*(h-1)) /
        ((r-1)*r*(r+1)*h) := by
    unfold J
    field_simp
    ring
  have hl' := sub_pos.mpr hl
  have hh' := sub_pos.mpr hh
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity))
    (by positivity)

private theorem Jbot (r l : ℝ) (hr : 1 < r) (hl : 0 < l)
    (hJ : J r l l < 0) : r-1 < (r+1)*l := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hr' := sub_pos.mpr hr
  have he : J r l l = (l^(-r)/((r-1)*r*(r+1)))*(r-1-(r+1)*l) := by
    unfold J
    field_simp
    ring
  rw [he] at hJ
  exact sub_neg.mp (neg_of_mul_neg_right hJ (by positivity))

variable {p : DoubleParams} {l h : ℝ}

theorem floor_of_width (hp : p.regular) (hq : 1/2 < p.q) (hl : 0 < l) (hlh : l < h)
    (w : Perko.Chart.Width p.chart l h) : 2*p.q-1 < (2*p.q+1)*l := by
  have hK : 1 < p.K := hp.1
  let r := 2*p.q
  have hr : 1 < r := by unfold r; linarith
  let f := fun x => w.w x / (x-l)
  let g := fun x => f x * (p.K-x)
  have hf {x : ℝ} (hx : x ∈ Ioo l h) : 0 < f x :=
    div_pos (w.inside x hx) (sub_pos.mpr hx.1)
  have hm : StrictAntiOn f (Ioo l h) := by
    intro x hx y hy hxy
    have ht := w.concave.slope_anti_adjacent ⟨le_rfl,hlh.le⟩ ⟨hy.1.le,hy.2.le⟩ hx.1 hxy
    rw [w.bottom,div_lt_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hx.1)] at ht
    apply (div_lt_div_iff₀ (sub_pos.mpr hy.1) (sub_pos.mpr hx.1)).mpr
    linarith only [ht]
  have hd (x : ℝ) (hx : x ∈ Ioo l h) :
      HasDerivAt w.E (g x * (x^(-r) / x^2 * (x-l) * (x-1))) x := by
    have hxp := (hl.trans hx.1).ne'
    have hxl := (sub_pos.mpr hx.1).ne'
    refine (w.flux x hx).congr_deriv ?_
    rw [p.damping_eq hp hxp]
    rw [show -2*p.chart.q = -r by change -2*p.q = -(2*p.q); ring]
    unfold A g f
    field_simp
    ring
  have hh : 1 < h := by
    by_contra! hb
    have hs : StrictAntiOn w.E (Icc l h) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc l h) w.cont
      rw [interior_Icc]
      intro x hx
      rw [(hd x hx).deriv]
      have hxp := hl.trans hx.1
      have hxl := sub_pos.mpr hx.1
      have hxK := sub_pos.mpr ((hx.2.trans_le hb).trans hK)
      exact mul_neg_of_pos_of_neg (mul_pos (hf hx) hxK)
        (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hx.2.trans_le hb)))
    exact (hs ⟨le_rfl,hlh.le⟩ ⟨hlh.le,le_rfl⟩ hlh).ne w.same.symm
  by_cases ht : 1 ≤ l
  · linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*p.q+1 by linarith)]
  have hu : 1 ∈ Ioo l h := ⟨lt_of_not_ge ht,hh⟩
  have hk := sub_pos.mpr hK
  have hgp : 0 < g 1 := mul_pos (hf hu) hk
  have hg (x : ℝ) (hx : x ∈ Ioo l h) : (g x-g 1)*(x-1) ≤ 0 := by
    rcases le_total x 1 with h | h
    · apply mul_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr h)
      exact sub_nonneg.mpr (mul_le_mul (hm.antitoneOn hx hu h) (sub_le_sub_left h p.K) hk.le (hf hx).le)
    apply mul_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr h)
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (sub_le_sub_left h p.K) (hf hx).le).trans
      (mul_le_mul_of_nonneg_right (hm.antitoneOn hu hx h) hk.le))
  let P := fun x => w.E x - g 1 * J r l x
  have hc : ContinuousOn P (Icc l h) :=
    w.cont.sub (continuousOn_const.mul (fun x hx =>
      (Jd r l hr (hl.trans_le hx.1)).continuousAt.continuousWithinAt))
  have hP (x : ℝ) (hx : x ∈ Ioo l h) :
      HasDerivAt P ((g x-g 1)*(x-1)*(x^(-r)/x^2*(x-l))) x := by
    refine ((hd x hx).sub ((Jd r l hr (hl.trans hx.1)).const_mul (g 1))).congr_deriv ?_
    ring
  have hs : AntitoneOn P (Icc l h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l h) hc
    · rw [interior_Icc]
      exact fun x hx => (hP x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(hP x hx).deriv]
    have hxp := hl.trans hx.1
    have hxl := sub_pos.mpr hx.1
    exact mul_nonpos_of_nonpos_of_nonneg (hg x hx) (by positivity)
  have h₁ := hs ⟨le_rfl,hlh.le⟩ ⟨hlh.le,le_rfl⟩ hlh.le
  change w.E h - g 1 * J r l h ≤ w.E l - g 1 * J r l l at h₁
  rw [w.same] at h₁
  have h₂ : J r l l ≤ J r l h := le_of_mul_le_mul_left (by linarith only [h₁]) hgp
  exact Jbot r l hr hl (h₂.trans_lt (Jneg r l h hr hlh hh))

theorem projection_floor (hp : p.regular) (hq : 1/2 < p.q) (L : Loop p.chart.field)
    (hy : ∀ t, 0 < (L.z t).2) (t : ℝ) : 2*p.q-1 < (2*p.q+1)*(L.z t).2 := by
  obtain ⟨s⟩ := Perko.Chart.frame.nonempty_span L (Perko.Chart.hor_T p.chart)
  obtain ⟨w⟩ := Perko.Chart.width_of_span s hy
  have ha : (L.z s.a).2 ≤ (L.z t).2 := by simpa only [Perko.Chart.height] using s.lo t
  have hs : (L.z s.a).2 < (L.z s.b).2 := by simpa only [Perko.Chart.height] using s.strict
  exact (floor_of_width hp hq (hy s.a) hs w).trans_le
    (mul_le_mul_of_nonneg_left ha (by linarith))

end FourCycles.DoubleParams
