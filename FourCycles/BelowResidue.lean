module

public import FourCycles.DoubleSecondary

@[expose] public section

/-!
# A sink below both damping roots (§6.3)

Here the exponent 1−q is negative. A successful passage through 1
forces the secondary residue to exceed K times the primary residue
in magnitude. This also bounds the slope on every upper excursion.
-/

namespace FourCycles.DoubleParams
open Set
noncomputable section
variable {p : DoubleParams} {m : ℝ}

theorem Graph.below_ratio (g : Graph p m) (hp : p.regular) (hq : 1 < p.q)
    (hL : 0 < p.L) (hv : 0 ≤ p.V) (hm : m < 1) : -p.K*p.U < p.V := by
  obtain ⟨c,h⟩ := g.low_active hp.1 hm
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
  have hip := zero_lt_one.trans hi.1
  have hep := g.lp.trans he.1
  have hk : p.k < 0 := sub_neg.mpr hq
  have hia := p.A_middle ⟨hi.1,hi.2.trans_le h.cap⟩
  have hea := p.A_low hp.1 he.2
  have hu := g.U_neg hp.1 hm (h.stop.trans_le h.top).le
  have hh : p.S i * p.H i ≤ p.S e * p.H e := by
    rw [p.H_eq hp hip hia.ne,p.H_eq hp hep hea.ne',hf]
    linarith only [hd]
  have h₁ : p.S i < p.S e := Real.rpow_lt_rpow_of_neg hep (he.2.trans hi.1) hk
  by_contra! heq
  have hi' : p.L/p.k < p.H i := by
    rw [p.H_low]
    linarith only [div_pos_of_neg_of_neg hu (sub_neg.mpr hi.1),
      div_nonneg hv (sub_pos.mpr (hi.2.trans_le h.cap)).le]
  have he' : p.H e ≤ p.L/p.k := by
    rw [p.H_low]
    have hs : p.V/(p.K-e) ≤ -p.U/(1-e) := by
      apply (div_le_div_iff₀ (sub_pos.mpr (he.2.trans hp.1)) (sub_pos.mpr he.2)).mpr
      linarith only [mul_le_mul_of_nonneg_right heq (sub_pos.mpr he.2).le,
        mul_pos (mul_pos (sub_pos.mpr hp.1) hep) (neg_pos.mpr hu)]
    rw [neg_div] at hs
    linarith only [hs]
  exact hh.not_gt ((mul_le_mul_of_nonneg_left he' (p.S_pos hep).le).trans_lt
    ((mul_lt_mul_of_neg_right h₁ (div_neg_of_pos_of_neg hL hk)).trans
      (mul_lt_mul_of_pos_left hi' (p.S_pos hip))))

theorem below_high (hp : p.regular) (hq : 1 < p.q) (hL : 0 < p.L)
    (hu : p.U < 0) (hr : -p.K*p.U < p.V) {y : ℝ} (hy : p.K < y) :
    p.slope y < p.γ := by
  have he := sub_pos.mpr (hp.1.trans hy)
  have ha := sub_pos.mpr hy
  have hk := hp.1
  have heq (r : ℝ) (h : r < y) : p.b r y = p.q/(y-r) + r/(y-r)^2 := by
    unfold b k
    field_simp [(sub_pos.mpr h).ne']
    ring
  have h₁ : 0 < p.b 1 y := by rw [heq 1 (hk.trans hy)]; positivity
  have h₂ : p.b 1 y ≤ p.b p.K y := by
    rw [heq 1 (hk.trans hy),heq p.K hy]
    gcongr
  have hv : -p.U < p.V := by linarith only [hr,mul_neg_of_pos_of_neg (sub_pos.mpr hk) hu]
  have hs : 0 < p.B y := by
    unfold B
    linarith only [hL,mul_lt_mul_of_pos_right hv h₁,mul_le_mul_of_nonneg_left h₂ ((neg_pos.mpr hu).trans hv).le]
  unfold slope
  exact sub_lt_self _ (mul_pos (div_pos (sq_pos_of_pos (zero_lt_one.trans (hk.trans hy))) (p.A_high hk hy)) hs)

end
end FourCycles.DoubleParams
