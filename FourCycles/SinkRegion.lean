module

public import FourCycles.SinhMonotone

@[expose] public section

/-! # The high-index sink exclusions in §10.5 -/

namespace FourCycles.Saddle
open Set
noncomputable section
variable {p : Params}

theorem D_high (hp : p.saddleRange) (hk : 0 < p.k) {l n : ℝ} (hl : 0 < l)
    (hlA : l < p.A) (hAn : p.A < n) (he : height p l = height p n)
    (hd : 0 < D p l n) (hhi : p.k ≤ 2/3) :
    test p (Jd p) l n (D p l n) < 0 := by
  have hn := hp.1.trans hAn
  have hs : 0 < S p n - S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
  have hu := (secant_bounds hp hk hl hlA hAn).1
  have hb := hu.trans (show 1/(1+n)<1 from (div_lt_one (by linarith)).mpr (by linarith))
  obtain ⟨w,hc,hb⟩ := Shape.exists_level hk hd hb
  have heq : w.U l = w.U n := by
    unfold Shape.U
    rw [hb]
    have hm := div_mul_cancel₀ (J p n - J p l) hs.ne'
    change D p l n * (S p n - S p l) = _ at hm
    linarith only [hm]
  have hp' : p.p < w.b := by
    by_contra! h
    have hsig : 3*w.b ≤ 2*w.c := by linarith [w.kin]
    obtain ⟨s,hs⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) heq
    have hf := w.small hp s hc hsig h
    rw [Shape.Δ,hs,he,sub_self] at hf
    exact lt_irrefl _ hf
  have h := w.slopes hp hl hlA hAn he heq hc hp'
  rw [w.UD_eq hn,w.UD_eq hl,hb] at h
  exact sub_neg.mpr h


def poleRatio (p : Params) (y : ℝ) := (1+y)/(y-p.A)

theorem rpole {y : ℝ} (hy : 0 < y) : pole p y = J p y * poleRatio p y := by
  unfold pole J poleRatio
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

theorem rpoleD {y : ℝ} (hy : 0 < y) (hA : 0 < p.A) (hn : y ≠ p.A) :
    poleD p y < Jd p y * poleRatio p y := by
  have he := sub_ne_zero.mpr hn
  have hs := S_pos p hy
  have hpos : 0 < J p y * (1+p.A) / (y-p.A)^2 := by unfold J; positivity
  have heq : Jd p y * poleRatio p y - poleD p y = J p y * (1+p.A) / (y-p.A)^2 := by
    unfold Jd poleRatio poleD J
    field_simp
    unfold Params.k; ring
  exact sub_pos.mp (hpos.trans_eq heq.symm)

/-- The numerator of the derivative of D/T is negative. -/
theorem JT_order (hp : SinkRange p) (hq : 1/3 < p.q) (hc : 1/2 ≤ p.q ∨ p.A ≤ 2)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) (he : height p l = height p n)
    (hd : D p l n ≤ 0) :
    test p (Jd p) l n (D p l n) * T p l n < test p (poleD p) l n (T p l n) * D p l n := by
  have hn := hp.A.trans hAn
  have hs : 0 < S p n - S p l :=
    sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hp.k)
  have hj : J p n ≤ J p l := sub_nonpos.mp (by
    have h := (div_le_iff₀ hs).mp hd
    simpa only [zero_mul] using h)
  have hj' := SinhPair.j_order hp hq hc hl hlA hAn he hj
  have h₁ := heightD_right p hn hAn
  have h₂ := heightD_left p hl hlA
  let j := fun y => Jd p y / heightD p y
  let g := fun y => poleD p y / heightD p y
  let v := poleRatio p
  have hnr : g n < j n * v n := by
    unfold g j v
    rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right h₁]
    exact rpoleD hn hp.A hAn.ne'
  have hlr : j l * v l < g l := by
    unfold g j v
    rw [div_mul_eq_mul_div,div_eq_mul_inv,div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (rpoleD hl hp.A hlA.ne) (by rw [← one_div];exact one_div_neg.mpr h₂)
  have hrv : 0 < v n - v l := sub_pos.mpr ((div_neg_of_pos_of_neg (by linarith)
    (sub_neg.mpr hlA)).trans (div_pos (by linarith) (sub_pos.mpr hAn)))
  change J p l * j n < J p n * j l at hj'
  have hp' : (j n-j l)*(J p n * v n - J p l * v l) <
      (g n - g l)*(J p n - J p l) := by
    have h := mul_le_mul_of_nonpos_right (sub_lt_sub hnr hlr).le (sub_nonpos.mpr hj)
    linarith only [h,mul_lt_mul_of_pos_right hj' hrv]
  unfold v at hp'
  rw [← rpole hn,← rpole hl] at hp'
  have ht := (div_lt_div_iff_of_pos_right hs).mpr hp'
  unfold test D T
  unfold j g at ht
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem SinkRange.high_down (hp : SinkRange p) (hq : 1/3 < p.q) (hc : 1/2 ≤ p.q ∨ p.A ≤ 2)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) (he : height p l = height p n)
    (hm : W p n = W p l) : slope p n < slope p l := by
  have ⟨ht,ht'⟩ := T_drop hp.regular hp.k hl hlA hAn
  rw [← sub_neg,hp.slope_difference hl hlA hAn he hm]
  rcases lt_or_ge 0 (D p l n) with h | h
  · have hk : p.k ≤ 2/3 := by unfold Params.k; linarith
    exact add_neg (mul_neg_of_pos_of_neg hp.β_pos (D_high hp.regular hp.k hl hlA hAn he h hk))
      (mul_neg_of_pos_of_neg hp.α ht')
  have hd := JT_order hp hq hc hl hlA hAn he h
  have hv := hp.secants hl hlA hAn he hm
  have hθ := mul_neg_of_pos_of_neg hp.θ ht'
  have hw := congrArg (fun x => x * test p (poleD p) l n (T p l n)) hv
  apply neg_of_mul_neg_left (b := T p l n) _ ht.le
  linarith only [hθ,hw,mul_lt_mul_of_pos_left hd hp.β_pos]

/-- The only higher-index sink region where a nonrepelling cycle can remain. -/
theorem SinkRange.high (hp : SinkRange p) (hq : 1/3 < p.q) {s : Flights p}
    (hs : s.e.duration ≤ s.i.duration) : p.q < 1/2 ∧ 2 < p.A := by
  obtain ⟨l,n,hl,hlA,hAn,he,hm,h⟩ := hp.witness hs
  have ht : ¬ (1/2 ≤ p.q ∨ p.A ≤ 2) :=
    fun hc => h.not_gt (hp.high_down hq hc hl hlA hAn he hm)
  simpa only [not_or,not_le] using ht

end
end FourCycles.Saddle
