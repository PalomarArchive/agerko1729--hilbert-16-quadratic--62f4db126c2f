module

public import FourCycles.MidProfile

@[expose] public section

/-! # Root orders of the smooth derivative in the middle chart -/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle
variable {p : Params} {d x y : ℝ}

def testPoly (p : Params) (d x : ℝ) := (1-d)*(1-x)*(p.k-x)-p.k

theorem base_eq (hy : 0 < y) (hA : 0 < p.A) (he : y ≠ p.A) :
    base p d y = -(z y)^2*testPoly p d (z y)/((1+p.A)*(z y-p.p)) := by
  have hn : z y-p.p ≠ 0 := by
    rcases lt_or_gt_of_ne he with h|h
    · exact (sub_neg.mpr (z_order hy h)).ne
    exact (sub_pos.mpr (z_order hA h)).ne'
  have hs := (S_pos p hy).ne'
  unfold base baseD Sd Jd heightD testPoly
  field_simp
  unfold z Params.p Params.k
  field_simp
  ring

theorem Range.poly_eq (h : Range p) (x d : ℝ) : testPoly p d x = p.k*((1-d)*p.f x-1) := by
  unfold testPoly Params.f
  field_simp [h.k.ne]

theorem Range.poly_zero (h : Range p) : testPoly p (phi p) p.p=0 := by
  rw [h.poly_eq,h.phi_eq,sub_self,mul_zero]

theorem Range.poly_inc (h : Range p) (hx : x ∈ Ioo 0 1) : StrictMono (fun d => testPoly p d x) := by
  intro u v huv
  simp only [h.poly_eq]
  exact mul_lt_mul_of_neg_left (sub_lt_sub_right
    (mul_lt_mul_of_pos_right (sub_lt_sub_left huv 1) (h.fpos hx)) 1) h.k

theorem Range.base_lower (h : Range p) {c : ℝ} (he : c ≤ d) (hx : 0 < x) (ha : x < p.A) (hy : p.A < y)
    (hb : base p c y ≤ base p c x) : base p d y ≤ base p d x := by
  have hi : 0 < 1+p.A := add_pos zero_lt_one h.A
  have hu : base p d y ≤ base p c y := by
    rw [base_eq (h.A.trans hy) h.A hy.ne',base_eq (h.A.trans hy) h.A hy.ne']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
      ((h.poly_inc (z_mem (h.A.trans hy))).monotone he) (neg_nonpos.mpr (sq_nonneg _)))
        (mul_pos hi (sub_pos.mpr (z_order h.A hy))).le
  have hl : base p c x ≤ base p d x := by
    rw [base_eq hx h.A ha.ne,base_eq hx h.A ha.ne]
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonpos_left
      ((h.poly_inc (z_mem hx)).monotone he) (neg_nonpos.mpr (sq_nonneg _)))
        (inv_nonpos.mpr (mul_neg_of_pos_of_neg hi (sub_neg.mpr (z_order hx ha))).le)
  exact (hu.trans hb).trans hl

structure Roots (p : Params) (d : ℝ) where
  b : ℝ
  c : ℝ
  lt : b < c
  pos : 0 < c
  one : c < 1
  div : d < 1
  sum : b+c=1+p.k
  prod : (1-d)*b*c = -d*p.k

theorem Range.roots (h : Range p) (hx : x ∈ Ioo 0 1) (ht : testPoly p d x < 0) :
    Nonempty (Roots p d) := by
  have hd : d < 1 := by
    apply (h.poly_inc hx).lt_iff_lt.mp
    exact ht.trans (by unfold testPoly;linarith only [h.k])
  have hp : 0 < testPoly p d 1 := by unfold testPoly;linarith only [h.k]
  have hf : Continuous (testPoly p d) := by unfold testPoly;fun_prop
  obtain ⟨c,⟨hxc,hc⟩,he⟩ := intermediate_value_Ioo hx.2.le hf.continuousOn ⟨ht,hp⟩
  let b := 1+p.k-c
  have hb : b < x := by
    apply sub_neg.mp
    apply neg_of_mul_neg_left _ (mul_pos (sub_pos.mpr hd) (sub_pos.mpr hxc)).le
    unfold testPoly at ht he
    unfold b
    linarith only [ht,he]
  refine ⟨⟨b,c,hb.trans hxc,hx.1.trans hxc,hc,hd,?_,?_⟩⟩
  · unfold b;ring
  unfold testPoly at he
  unfold b
  linarith only [he]

theorem Range.no_roots (h : Range p) (he : ¬Nonempty (Roots p d))
    (hx : 0 < x) (ha : x < p.A) (hy : p.A < y) : base p d y ≤ base p d x := by
  have hd (x : ℝ) (hx : 0 < x) : 0 ≤ testPoly p d (z x) := le_of_not_gt (fun hv => he (h.roots (z_mem hx) hv))
  have hi := add_pos zero_lt_one h.A
  rw [base_eq hx h.A ha.ne,base_eq (h.A.trans hy) h.A hy.ne']
  exact (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (hd _ (h.A.trans hy)))
      (mul_pos hi (sub_pos.mpr (z_order h.A hy))).le).trans (div_nonneg_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (hd _ hx))
        (mul_neg_of_pos_of_neg hi (sub_neg.mpr (z_order hx ha))).le)

namespace Roots
variable (w : Roots p d)

def H (x : ℝ) := x^2*(w.c-x)
def J (x : ℝ) := (x-w.b)/(x-p.p)
def G (x : ℝ) := w.H x*w.J x

theorem poly (x : ℝ) : testPoly p d x = (1-d)*(x-w.b)*(x-w.c) := by
  unfold testPoly
  linarith only [w.prod,congrArg ((1-d)*x*·) w.sum]

theorem below (h : Range p) (hd : d ≤ phi p) : w.b ≤ p.p ∧ p.p ≤ w.c := by
  have he := ((h.poly_inc h.i).monotone hd).trans_eq h.poly_zero
  change testPoly p d p.p ≤ 0 at he
  rw [w.poly,mul_assoc] at he
  obtain h₁|h₁ := mul_nonpos_iff.mp (nonpos_of_mul_nonpos_right he (sub_pos.mpr w.div))
  · constructor <;> linarith only [h₁.1,h₁.2,w.lt]
  constructor <;> linarith only [h₁.1,h₁.2,w.lt]

theorem above (h : Range p) (hd : phi p < d) (hi : p.p < p.pStar) : p.p < w.b := by
  have he := h.poly_zero.symm.trans_lt ((h.poly_inc h.i) hd)
  change 0 < testPoly p d p.p at he
  rw [w.poly,mul_assoc] at he
  have hc : p.p < w.c := by unfold Params.pStar at hi;linarith only [hi,w.sum,w.lt,w.pos]
  exact sub_neg.mp (neg_of_mul_pos_left (pos_of_mul_pos_right he (sub_pos.mpr w.div).le) (sub_neg.mpr hc).le)

theorem base_form (h : Range p) (hy : 0 < y) (he : y ≠ p.A) :
    base p d y = ((1-d)/(1+p.A))*w.G (z y) := by
  rw [base_eq hy h.A he,w.poly]
  unfold G H J
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

include w in
theorem weight (h : Range p) : 0 < (1-d)/(1+p.A) :=
  div_pos (sub_pos.mpr w.div) (add_pos zero_lt_one h.A)

end Roots
end FourCycles.Saddle.Middle
