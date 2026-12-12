module

public import FourCycles.StablePowerSecant

@[expose] public section

/-! # The interval where the lower regular root lies below the section -/

namespace FourCycles.One.Stable.Power
open Set
noncomputable section
set_option maxHeartbeats 900000
variable {p : Params} {a b c x y n : ℝ}

private theorem dz_gap (_ha : x ≠ a) :
    ζ a b c x-ζ a a c x = free c x*(a-b)/(x-a) := by
  unfold ζ free;ring

private theorem J_gap (hx : 0 < x) (h : b ≤ a) (hp : 0 < (x-a)*(x-b)) :
    J a b c x ≤ J a a c x := by
  have h₁ := (mul_ne_zero_iff.mp hp.ne').1
  have h₂ := (mul_ne_zero_iff.mp hp.ne').2
  have he : Z x b-Z x a = x*(b-a)/((x-a)*(x-b)) := by unfold Z;field_simp;ring
  have ht : Z x b-Z x a ≤ 0 := he.le.trans
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr h)) hp.le)
  unfold J;linarith only [ht]

theorem Range.reversed (h : Range p b c) (hs : b ≤ p.A)
    (hn : 0 < n) (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo p.A c)
    (ht : n*Saddle.height p y < Saddle.height p x) (hb : ζ p.A b c y ≤ ζ p.A b c x) :
    max b (ξ c) < y ∧ n*(Third.L p x*J p.A b c x) < -(Third.R p y*J p.A b c y) := by
  have hh := h.rad.trans (h.xi (hs.trans_lt h.rad))
  have hc := h.bpos.trans h.bc
  have h₁ : x ∈ Ioo 0 p.A := ⟨hx.1,hx.2.trans_le hs⟩
  have h₂ := h.H.1.trans hy.1
  have hfree (t : ℝ) (hl : 0 < t) (hr : t < c) : 0 < free c t := by
    have := sub_pos.mpr hr;unfold free;positivity
  have hlow : ζ p.A b c x ≤ ζ p.A p.A c x := by
    rw [←sub_nonpos,dz_gap h₁.2.ne]
    exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg (hfree x hx.1 (hx.2.trans h.bc)).le
      (sub_nonneg.mpr hs)) (sub_nonpos.mpr h₁.2.le)
  have hupp : ζ p.A p.A c y ≤ ζ p.A b c y := by
    rw [←sub_nonneg,dz_gap hy.1.ne']
    exact div_nonneg (mul_nonneg (hfree y h₂ hy.2).le (sub_nonneg.mpr hs)) (sub_nonneg.mpr hy.1.le)
  have hz := (hupp.trans hb).trans hlow
  have hξ : ξ c < y := by
    by_contra! hr
    rw [free_eq hy.1.ne',free_eq h₁.2.ne] at hz
    exact hz.not_gt (free_rise hc ⟨hx.1,(h₁.2.trans hh).le⟩ ⟨h₂,hr⟩ (h₁.2.trans hy.1))
  let i := Saddle.height p x-n*(Saddle.height p y-Saddle.height p (ξ c))
  have hi : i ∈ Ioo 0 (Saddle.height p x) := by
    have ha := Saddle.height_pos p h.H (h.H.1.trans hh) hh.ne'
    have hdiff := Saddle.height_mono p h.H hh.le hy.1.le hξ
    unfold i
    constructor <;> linarith only [ht,mul_pos hn ha,mul_pos hn (sub_pos.mpr hdiff)]
  let t := Saddle.left p i
  obtain ⟨hl,hr,he,_⟩ := Saddle.left_spec p h.H hx.1 h₁.2 (Ioo_subset_Ioc_self hi)
  change Saddle.height p t = i at he
  have hl' : x < t := lt_of_le_of_ne hl (fun heq => by rw [←heq] at he;exact hi.2.ne' he)
  have hgap : ζ p.A p.A c t < ζ p.A p.A c (ξ c) := by
    rw [free_eq hr.ne,free_eq hh.ne']
    exact free_rise hc ⟨hx.1.trans hl',(hr.trans hh).le⟩ ⟨h.H.1.trans hh,le_rfl⟩ (hr.trans hh)
  obtain ⟨e,w⟩ := h.freeRows hs
  have he' : n*(Saddle.height p y-Saddle.height p (ξ c)) ≤ Saddle.height p x-Saddle.height p t := by
    rw [he];unfold i;linarith
  have hz' := (w.comparison hn h₁ hy ⟨hl',hr⟩ ⟨hh,hξ⟩ he' hgap hz).2
  have hL := J_gap (c := c) hx.1 hs
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₁.2) (sub_neg.mpr hx.2))
  have hR := J_gap (c := c) h₂ hs (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr (hs.trans_lt hy.1)))
  have hL' := mul_le_mul_of_nonneg_left hL (mul_pos hn (Third.L_pos p h₁)).le
  have hR' := mul_le_mul_of_nonneg_left hR (Third.R_pos p h.H.1 hy.1).le
  exact ⟨max_lt (hs.trans_lt hy.1) hξ,by linarith only [hz',hL',hR']⟩

end
end FourCycles.One.Stable.Power
