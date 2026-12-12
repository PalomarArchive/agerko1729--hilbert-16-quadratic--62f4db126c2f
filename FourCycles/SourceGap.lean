module

public import FourCycles.SourceRatios

@[expose] public section

/-! # Exterior curvature lower bound near the section (§11.2) -/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Saddle.Source.Counterpair
variable {p : Params} {s : Source p} {l y : ℝ} (h : s.Counterpair l y)
include h

theorem smooth_deriv : ∃ z, HasDerivAt (smoothL p) z l ∧
    p.A*smoothL p l < l*(p.A-l)*z := by
  let d := p.β*((p.q*l+p.q-2)/(1+l)^3)
  have hl := h.low.1
  have hv := sub_pos.mpr h.low.2
  have H := hasDerivAt_id l
  have H₁ : HasDerivAt (coefL p) d l := by
    refine (((((H.const_mul p.q).const_sub p.k).div ((H.const_add 1).pow 2)
      (show (1+l)^2 ≠ 0 by positivity)).const_mul p.β).sub_const (n p)).congr_deriv ?_
    simp [d,s.hβ.ne']
    field_simp
    unfold Params.k
    ring
  have H₂ := ((H.pow 2).mul H₁).div ((H.const_add 1).mul (H.const_sub p.A))
    (show (1+l)*(p.A-l) ≠ 0 by positivity)
  let z := (p.A*smoothL p l+l^2/(1+l)^2*(coefL p l+l*(1+l)*d))/(l*(p.A-l))
  have hz : HasDerivAt (smoothL p) z l := by
    refine H₂.congr_deriv ?_
    simp [z,smoothL]
    field_simp
    ring
  have hd : -2*p.β < (1+l)*d := by
    have hq := s.hq
    have h' : -2 < (p.q*l+p.q-2)/(1+l)^2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [hl,hq,mul_pos hq hl,sq_nonneg l]
    have he : (1+l)*d = p.β*((p.q*l+p.q-2)/(1+l)^2) := by unfold d;field_simp
    rw [he]
    linarith only [mul_lt_mul_of_pos_left h' s.hβ]
  refine ⟨z,hz,?_⟩
  have hh : 0 < coefL p l+l*(1+l)*d := by
    linarith only [h.coef_size.1,mul_lt_mul_of_pos_left hd hl,mul_pos hl s.hβ]
  unfold z
  rw [mul_div_cancel₀ _ (mul_pos hl hv).ne']
  exact lt_add_of_pos_right _ (by positivity)

theorem pole_deriv : ∃ z, HasDerivAt (poleL p) z l ∧
    (2*p.A+l)*poleL p l < l*(p.A-l)*z := by
  have hl := h.low.1
  have hv := sub_pos.mpr h.low.2
  have H := hasDerivAt_id l
  have H₂ := ((H.pow 2).mul ((H.const_mul p.q).const_add (p.k*p.A))).div
    ((H.const_add 1).mul ((H.const_sub p.A).pow 3))
    (show (1+l)*(p.A-l)^3 ≠ 0 by positivity)
  let z := ((2*p.A+l)*poleL p l+l^3*(p.q-p.k*p.A)/((1+l)^2*(p.A-l)^2))/(l*(p.A-l))
  have hz : HasDerivAt (poleL p) z l := by
    refine H₂.congr_deriv ?_
    simp [z,poleL]
    field_simp
    ring
  refine ⟨z,hz,?_⟩
  have hh : 0 < p.q-p.k*p.A := by
    unfold Params.k
    linarith only [h.q,h.tinyA.2,mul_pos s.hq s.hp.1]
  unfold z
  rw [mul_div_cancel₀ _ (mul_pos hl hv).ne']
  exact lt_add_of_pos_right _ (by positivity)

theorem lower_deriv :
    p.A*smoothL p l-(2*p.A+l)*p.α*poleL p l <
      (p.A-l)^2*(1+l)*S p l/l^2*s.curvature l := by
  obtain ⟨u,hu,hu'⟩ := h.smooth_deriv
  obtain ⟨v,hv,hv'⟩ := h.pole_deriv
  have he : deficit p =ᶠ[𝓝 l] fun z => smoothL p z-p.α*poleL p z := by
    filter_upwards [Ioo_mem_nhds h.low.1 h.low.2] with z hz
    exact s.deficit_left hz
  have hd := (hu.sub (hv.const_mul p.α)).congr_of_eventuallyEq he
  have hd' := (s.slope_deriv h.low.1 h.low.2.ne).const_sub p.γ
  have heq := hd.unique hd'
  have he' : l*(p.A-l)*(u-p.α*v) = (p.A-l)^2*(1+l)*S p l/l^2*s.curvature l := by
    rw [heq,heightD]
    have := h.low.1
    field_simp
    ring
  rw [←he']
  linarith only [hu',mul_lt_mul_of_neg_left hv' s.α]

def share (p : Params) (l : ℝ) := portion p l*S p p.A/S p l
theorem share_pos : 0 < share p l := div_pos (mul_pos h.u_pos (S_pos p s.hp.1)) (S_pos p h.low.1)

theorem share_sq : portion p l < (share p l)^2 := by
  have hl := S_pos p h.low.1
  have hh := (div_lt_div_iff₀ h.low.1 s.hp.1).mp (Ssq_div_mono h.Q h.low.1 h.low.2)
  have hu : (S p l)^2 < portion p l*(S p p.A)^2 := by
    unfold portion
    rw [div_mul_eq_mul_div,lt_div_iff₀ s.hp.1]
    linarith only [hh]
  rw [share,div_pow,lt_div_iff₀ (sq_pos_of_pos hl)]
  linarith only [mul_lt_mul_of_pos_left hu h.u_pos]

theorem gap_bound {a : ℝ}
    (ha : a*deficit p y ≤ smoothL p l-(2+portion p l)*p.α*poleL p l) :
    scaleK p y*portion p l*share p l*a < s.rho y*(gapL p l)^2*(1+l) := by
  let V := (p.A-l)^2*(1+l)*S p l/l^2
  have hl := h.low.1
  have hv := sub_pos.mpr h.low.2
  have hA := s.hp.1
  have hS := S_pos p hl
  have hS' := S_pos p hA
  have hV : 0 < V := by unfold V;positivity
  have hh : p.A*(a*deficit p y) < V*s.curvature y := by
    have hb : p.A*(a*deficit p y) ≤ p.A*smoothL p l-(2*p.A+l)*p.α*poleL p l := by
      linarith only [mul_le_mul_of_nonneg_left ha hA.le,
        congrArg (fun u => p.α*poleL p l*u) h.section_mul]
    exact (hb.trans_lt h.lower_deriv).trans (mul_lt_mul_of_pos_left h.curv hV)
  have he : V*(scaleK p y*portion p l*share p l) = p.A*S p y*(gapL p l)^2*(1+l) := by
    unfold V scaleK share gapL portion
    field_simp
  apply (mul_lt_mul_iff_right₀ (mul_pos hA h.dpos)).mp
  linarith only [mul_lt_mul_of_pos_right hh (mul_pos (mul_pos h.kpos h.u_pos) h.share_pos),
    congrArg (fun v => s.curvature y*v) he,congrArg (fun v => p.A*(gapL p l)^2*(1+l)*v) h.rdef]

theorem weak_gap : scaleK p y*(portion p l)^2 < 2*s.rho y*(gapL p l)^2 := by
  have hl := h.low.1
  have hh : portion p l < share p l := (lt_div_iff₀ (S_pos p hl)).mpr
    (mul_lt_mul_of_pos_left (S_mono p s.hp hl h.low.2) h.u_pos)
  have hv : 0 < poleL p l := (by positivity : 0 ≤ 9/10*p.q^2).trans_lt h.pole_lower
  have h₁ := h.gap_bound (a := 1) (by
    linarith only [h.split,mul_neg_of_pos_of_neg
      (mul_pos (show 0 < 1+portion p l by linarith [h.u_pos]) hv) s.α])
  linarith only [h₁,mul_lt_mul_of_pos_left hh (mul_pos h.kpos h.u_pos),
    mul_lt_mul_of_pos_left (show l < 1 by linarith [h.tinyA.2,h.low.2]) (mul_pos h.rpos (sq_pos_of_pos h.gap_pos))]

theorem mixed_gap : 32*(scaleK p y)^2*(portion p l)^2 < (s.rho y)^2*gapL p l := by
  let K := scaleK p y
  let u := portion p l
  let r := s.rho y
  let d := gapL p l
  have hK : 0 < K := h.kpos
  have hu : 0 < u := h.u_pos
  have hr : 0 < r := h.rpos
  have hd : 0 < d := h.gap_pos
  have h₁ : K < 3/50*r := h.scale_small
  have h₂ : K*u^2 < 2*r*d^2 := h.weak_gap
  change 32*K^2*u^2 < r^2*d
  rcases le_total d (1/4) with hh | hh
  · have h₃ := mul_lt_mul h₁ h₂.le (mul_pos hK (sq_pos_of_pos hu)) (by positivity)
    linarith only [h₃,mul_le_mul_of_nonneg_left hh (mul_pos (sq_pos_of_pos hr) hd).le,
      mul_pos (sq_pos_of_pos hr) hd]
  have h₃ : K*u ≤ 3/50*r := (mul_le_of_le_one_right hK.le h.u_one.le).trans h₁.le
  linarith only [pow_le_pow_left₀ (mul_pos hK hu).le h₃ 2,
    mul_le_mul_of_nonneg_left hh (sq_nonneg r),sq_pos_of_pos hr]

theorem smooth_bound : 16*smoothL p l < deficit p y := by
  let u := portion p l
  let d := gapL p l
  let K := scaleK p y
  let r := s.rho y
  have hu : 0 < u := h.u_pos
  have hr : 0 < r := h.rpos
  have hd : 0 < d := h.gap_pos
  have ha := s.hp.1
  have hl := h.low.1
  have hv := sub_pos.mpr h.low.2
  have he : smoothL p l*d*(1+l) = p.A*u^2*coefL p l := by
    unfold smoothL d gapL u portion
    field_simp
  have h₁ : smoothL p l*d < 2*p.β*p.q*p.A*u^2 := by
    have hk : p.k ≤ 2*p.q := by unfold Params.k;linarith only [h.q]
    have hbound := h.coef_size.2.trans_le (mul_le_mul_of_nonneg_left hk s.hβ.le)
    linarith only [he,mul_lt_mul_of_pos_left hbound (mul_pos ha (sq_pos_of_pos hu)),
      mul_pos (mul_pos h.smooth_pos hd) hl]
  have h₂ : 16*smoothL p l*y < p.β*p.q*r^2 := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    have ht : p.A*y < K^2 := h.tiny
    have hm : 32*K^2*u^2 < r^2*d := h.mixed_gap
    have hpos := mul_pos s.hβ s.hq
    linarith only [mul_lt_mul_of_pos_right h₁ h.y_pos,
      mul_lt_mul_of_pos_left ht (mul_pos hpos (sq_pos_of_pos hu)),mul_lt_mul_of_pos_left hm hpos]
  apply lt_trans _ h.deficit_size
  change _ < p.β*p.q*(1/y)*r^2
  rw [show p.β*p.q*(1/y)*r^2 = p.β*p.q*r^2/y by ring,lt_div_iff₀ h.y_pos]
  exact h₂

theorem pole_part : 15/16*deficit p y < -p.α*poleL p l := by
  linarith only [h.split,h.smooth_bound]

theorem strong_gap : 2*scaleK p y*portion p l*share p l < s.rho y*(gapL p l)^2*(1+l) := by
  have h' := h.gap_bound (a := 2) (by
    have hp := (mul_pos (by norm_num : (0:ℝ) < 15/16) h.dpos).trans h.pole_part
    linarith only [h.pole_part,h.dpos,h.smooth_pos,mul_lt_mul_of_pos_right h.portion_large hp])
  linarith only [h']

end FourCycles.Saddle.Source.Counterpair
