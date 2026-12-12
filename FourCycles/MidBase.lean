module

public import FourCycles.MidAngles

@[expose] public section

/-! # Base slope bounds to the right and left of a middle contact -/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle.Roots
variable {p : Params} {d x y : ℝ} (w : Roots p d)

theorem Hd (x : ℝ) : HasDerivAt w.H (x*(2*w.c-3*x)) x := by
  convert! ((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).const_sub w.c) using 1
  simp;ring

theorem rise : MonotoneOn w.H (Ioc 0 (2*w.c/3)) := by
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun y _ => (w.Hd y).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro y hy
  rw [(w.Hd y).deriv]
  exact mul_pos hy.1 (by linarith only [hy.2])

theorem fall : AntitoneOn w.H (Ici (2*w.c/3)) := by
  apply StrictAntiOn.antitoneOn
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun y _ => (w.Hd y).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro y hy
  change 2*w.c/3 < y at hy
  rw [(w.Hd y).deriv]
  exact mul_neg_of_pos_of_neg (by linarith only [hy,w.pos]) (by linarith only [hy])

theorem first (hb : w.b ≤ p.p) (hx : 0 < x) (ho : x < p.p) (hy : p.p < y)
    (hc : y ≤ 2*w.c/3) : w.G x ≤ w.G y := by
  have hk := ho.trans hy
  have hc' : y < w.c := by linarith only [hc,w.pos]
  have hl : 0 ≤ w.H x := mul_nonneg (sq_nonneg x) (sub_pos.mpr (hk.trans hc')).le
  have hr : 0 ≤ w.H y := mul_nonneg (sq_nonneg y) (sub_pos.mpr hc').le
  have hj : w.J x ≤ 1 := (div_le_iff_of_neg (sub_neg.mpr ho)).mpr (by linarith only [hb])
  have he : 1 ≤ w.J y := (le_div_iff₀ (sub_pos.mpr hy)).mpr (by linarith only [hb])
  exact ((mul_le_of_le_one_right hl hj).trans (w.rise ⟨hx,hk.le.trans hc⟩ ⟨hx.trans hk,hc⟩ hk.le)).trans
    (le_mul_of_one_le_right hr he)

theorem right (hb : w.b ≤ p.p) (hc : p.p ≤ w.c) (hx : p.p < x) (hxy : x ≤ y)
    (hx' : 2*w.c/3 ≤ x) : w.G y ≤ w.G x := by
  have hy := hx.trans_le hxy
  have hpos : 0 < x := by linarith only [hx',w.pos]
  have hp : 0 < w.J y := div_pos (sub_pos.mpr (hb.trans_lt hy)) (sub_pos.mpr hy)
  have hd : w.J y ≤ w.J x := by
    unfold J
    rw [div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx)]
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hb)]
  rcases le_or_gt x w.c with he|he
  · exact mul_le_mul (w.fall hx' (hx'.trans hxy) hxy) hd hp.le (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr he))
  have hf : (x-w.c)/(x-p.p) ≤ (y-w.c)/(y-p.p) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hc)]
  have hg : x^2*(x-w.b) ≤ y^2*(y-w.b) := mul_le_mul (pow_le_pow_left₀ hpos.le hxy _)
    (sub_le_sub_right hxy _) (sub_pos.mpr (hb.trans_lt hx)).le (sq_nonneg _)
  have hh := mul_le_mul hg hf (div_pos (sub_pos.mpr he) (sub_pos.mpr hx)).le
    (mul_nonneg (sq_nonneg y) (sub_pos.mpr (hb.trans_lt hy)).le)
  unfold G H J
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem left_d (hb : p.p < w.b) (hi : p.p < p.pStar) (hx : x ∈ Ioo 0 p.p) :
    0 < deriv w.G x := by
  have h₁ := hx.2.trans hb
  have h₂ := h₁.trans w.lt
  have he : 0 < (2*w.c-3*x)*(w.b-x)*(p.p-x)+x*(w.c-x)*(w.b-p.p) := by
    rcases le_or_gt (3*x) (2*w.c) with hl|hl
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr h₁).le) (sub_pos.mpr hx.2).le)
        (mul_pos (mul_pos hx.1 (sub_pos.mpr h₂)) (sub_pos.mpr hb))
    unfold Params.pStar at hi
    have ha : 3*x-2*w.c < 2*(w.b-p.p) := by linarith only [w.sum,hx.2,hi]
    have hd : 2*(p.p-x) < x := by linarith only [hl,hb,w.lt]
    have hlt := mul_lt_mul_of_pos_right ha (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hx.2))
    have hm := mul_lt_mul_of_pos_right (mul_lt_mul hd (sub_le_sub_right w.lt.le x) (sub_pos.mpr h₁) hx.1.le)
      (sub_pos.mpr hb)
    linarith only [hlt,hm]
  have hn := (sub_neg.mpr hx.2).ne
  have hd : HasDerivAt w.G (x*((2*w.c-3*x)*(w.b-x)*(p.p-x)+x*(w.c-x)*(w.b-p.p))/(x-p.p)^2) x := by
    convert! (w.Hd x).mul (((hasDerivAt_id' x).sub_const w.b).div ((hasDerivAt_id' x).sub_const p.p) hn) using 1
    unfold H
    simp only [Pi.div_apply]
    field_simp
    ring
  rw [hd.deriv]
  exact div_pos (mul_pos hx.1 he) (sq_pos_of_ne_zero hn)

theorem left (hb : p.p < w.b) (hi : p.p < p.pStar) : MonotoneOn w.G (Ioo 0 p.p) := by
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun y hy =>
    (differentiableAt_of_deriv_ne_zero (w.left_d hb hi hy).ne').continuousAt.continuousWithinAt)
  exact fun _ hy => w.left_d hb hi (interior_subset hy)

include w in
theorem onward (h : Range p) (hd : d ≤ phi p) (s : Pair p) (ho : base p d s.r < base p d s.l)
    (hy : s.r ≤ y) : base p d y ≤ base p d s.r := by
  obtain ⟨hb,hc⟩ := w.below h hd
  have hz : 2*w.c/3 < z s.r := by
    by_contra! hn
    have hg := w.first hb (z_mem s.pos).1 s.zl s.zr hn
    rw [w.base_form h s.rpos s.rhs.ne',w.base_form h s.pos s.lhs.ne] at ho
    exact ho.not_ge (mul_le_mul_of_nonneg_left hg (w.weight h).le)
  rcases hy.eq_or_lt with rfl|hy
  · exact le_rfl
  rw [w.base_form h (s.rpos.trans hy) (s.rhs.trans hy).ne',w.base_form h s.rpos s.rhs.ne']
  exact mul_le_mul_of_nonneg_left (w.right hb hc s.zr (z_order s.rpos hy).le hz.le) (w.weight h).le

end FourCycles.Saddle.Middle.Roots
