module

public import FourCycles.SourceTurning

@[expose] public section

/-! # Negative index with the smaller damping ratio (Lemma 10.6) -/

noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
variable (p : Params)

def Dd (y : ℝ) := y*(2*(2-p.q+p.k*p.A)+(1-2*p.q-(1+2*p.q)*p.A)*y)/(1+y)^4
def centre := p.β*r p p.A-p.k*p.θ

theorem d_decomposition {y : ℝ} (hA : 0 < p.A) (hy : 0 < y) (hn : y ≠ p.A) :
    Ud p y*G p y+U p y*Gd p y = centre p*Ud p y-p.β*Dd p y/(1+p.A)^2
      +p.α*(Ud p y*b p y+U p y*bd p y) := by
  unfold centre G Gd Dd Ud U r rd Params.k
  field_simp
  ring

variable {p} (s : CommonSource p)
include s

theorem centre_pos (hb : p.p < s.w.b) : 0 < centre p := by
  have hA := s.h.reg.1
  have hk := s.h.hk
  have he : r p p.A = p.k*p.f p.p := by
    unfold r Params.f Params.p
    field_simp
    unfold Params.k
    ring
  have hh : p.f s.w.b < p.f p.p := by
    rw [Params.f,Params.f,div_lt_div_iff_of_pos_right hk]
    linarith only [mul_pos (sub_pos.mpr hb) (show 0 < 1+p.k-s.w.b-p.p by linarith [s.one,s.w.kin])]
  rw [centre,he,←s.level]
  linarith only [mul_lt_mul_of_pos_left hh (mul_pos hk s.hβ)]

theorem Dd_pos (hq : p.q < 0) (hA : p.A ≤ 1) {y : ℝ} (hy : 0 < y) : 0 < Dd p y := by
  have ht : (1+2*p.q)*p.A < 1-2*p.q := by
    linarith only [hq,mul_le_mul_of_nonneg_left hA (show 0 ≤ 1+2*p.q by linarith [s.h.lo])]
  have hh : 0 < 2-p.q+p.k*p.A := by linarith [mul_pos s.h.hk s.h.reg.1]
  have := sub_pos.mpr ht
  unfold Dd
  positivity

theorem left_pole {y : ℝ} (hy : y ∈ Ioo 0 p.A) : b p y < 0 ∧ bd p y < 0 := by
  have ht := sq_pos_of_ne_zero (sub_ne_zero.mpr hy.2.ne)
  have hk : 0 < p.k*p.A+p.q*y := by
    have hh := mul_pos s.h.hk (sub_pos.mpr hy.2)
    unfold Params.k at hh ⊢
    linarith only [hh,hy.1]
  refine ⟨div_neg_of_neg_of_pos (neg_neg_of_pos hk) ht,div_neg_of_neg_of_pos ?_ ht⟩
  have hh := (div_lt_iff_of_neg (sub_neg.mpr hy.2)).mpr
    (show (-p.q)*(y-p.A) < 2*p.A by unfold Params.k at hk;linarith [s.h.reg.1])
  linarith only [hh]

theorem left_cap (hb : p.p ≤ s.w.b) {y : ℝ} (hy : y ∈ Ioo 0 p.A) : slope p y < p.γ := by
  have hu := U_left p hy.1 hy.2
  have hx := (z_order hy.1 hy.2).trans_le hb
  have hH : r p y = (1-z y)*(p.k-z y) := by
    have := hy.1
    unfold r z Params.k
    field_simp
    ring
  have hh : p.k*p.f s.w.b < r p y := by
    rw [hH,Params.f,mul_div_cancel₀ _ s.h.hk.ne']
    linarith only [mul_pos (sub_pos.mpr hx) (show 0 < 1+p.k-s.w.b-z y by linarith [s.w.kin,s.w.one])]
  have hG : 0 < G p y := by
    rw [G,←s.level]
    linarith only [mul_lt_mul_of_pos_left hh s.hβ,mul_nonneg_of_nonpos_of_nonpos s.α (s.left_pole hy).1.le]
  rw [slope_eq p hy.1 hy.2.ne]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos hu hG)

theorem curvature_small (hq : p.q < 0) (hA : p.A ≤ 1) (hb : p.p < s.w.b) {y : ℝ}
    (hy : 0 < y) (hn : y ≠ p.A) (hu : Ud p y < 0) (ht : 0 ≤ p.k*p.A+p.q*y) :
    Ud p y*G p y+U p y*Gd p y < 0 := by
  have h₁ : b p y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _)
  have h₂ : 0 < U p y*bd p y := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact mul_pos_of_neg_of_neg (U_left p hy h) (s.left_pole ⟨hy,h⟩).2
    exact mul_pos (U_right p hy h) (bd_pos p s.h.reg.1 h ht)
  have h₃ := add_nonneg (mul_nonneg_of_nonpos_of_nonpos hu.le h₁) h₂.le
  rw [d_decomposition p s.h.reg.1 hy hn]
  linarith only [mul_neg_of_pos_of_neg (s.centre_pos hb) hu,mul_nonpos_of_nonpos_of_nonneg s.α h₃,
    div_nonneg (mul_pos s.hβ (s.Dd_pos hq hA hy)).le (sq_nonneg (1+p.A))]

theorem small_left (hq : p.q < 0) (hA : p.A ≤ 1) (hb : p.p < s.w.b)
    {y : ℝ} (hy : y ∈ Ioo 0 p.A) : 0 < C2 p y := by
  have ht : 0 ≤ p.k*p.A+p.q*y := by
    unfold Params.k
    linarith only [s.h.reg.1,mul_pos_of_neg_of_neg hq (sub_neg.mpr hy.2)]
  exact div_pos_of_neg_of_neg
    (s.curvature_small hq hA hb hy.1 hy.2.ne (Ud_neg p hy.1 hy.2.ne (.inl hy.2)) ht)
    (heightD_left p hy.1 hy.2)

theorem small_right (hq : p.q < 0) (hA : p.A ≤ 1) (hb : p.p < s.w.b)
    {y : ℝ} (hy : p.A < y) (hw : 0 < W p y) (hs : slope p y ≤ p.γ) : C2 p y < 0 := by
  rcases le_total (p.k*p.A+p.q*y) 0 with ht | ht
  · exact s.far_negative hy hq ht hw.le hs
  have hpos := s.h.reg.1.trans hy
  refine div_neg_of_neg_of_pos ?_ (heightD_right p hpos hy)
  rcases lt_or_ge (Ud p y) 0 with hu | hu
  · exact s.curvature_small hq hA hb hpos hy.ne' hu ht
  have hh := U_right p hpos hy
  rw [slope_eq p hpos hy.ne'] at hs
  have hg : G p y ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [hs]) hh
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hu hg)
    (mul_neg_of_pos_of_neg hh (s.near_falls hy hq ht))

end FourCycles.Saddle.CommonSource
