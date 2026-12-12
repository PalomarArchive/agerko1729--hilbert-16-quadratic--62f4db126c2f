module

public import FourCycles.CommonWidths
public import FourCycles.Secant

@[expose] public section

/-!
# Crossings of the two forces at a sink (§§5 and 10.5)

The argument works for either sign of C. Beyond any crossing the
smooth part is already beyond its maximum. This bounds the exterior
slope by γ and permits the secant test of Lemma 3.2.
-/

namespace FourCycles.Saddle
open Set Excursion
noncomputable section
variable {p : Params}

structure SinkRange (p : Params) : Prop where
  A : 0 < p.A
  q : 0 < p.q
  k : 0 < p.k
  α : 0 < p.α
  θ : 0 < p.θ
  β : p.θ < p.β

namespace SinkRange
variable (hp : SinkRange p)
include hp

theorem β_pos : 0 < p.β := hp.θ.trans hp.β
theorem regular : p.saddleRange := p.saddleRange_of_positive hp.A hp.q (sub_pos.mp hp.k)
theorem index : p.q ≠ -1 := by linarith [hp.q]
theorem shape : ∃ w : Shape p, 1 < w.c ∧ p.f w.b * p.β = p.θ := by
  obtain ⟨w,hc,he⟩ := Shape.exists_level hp.k (div_pos hp.θ hp.β_pos)
    ((div_lt_one hp.β_pos).mpr hp.β)
  exact ⟨w,hc,(eq_div_iff hp.β_pos.ne').mp he⟩

theorem pole_neg {y : ℝ} (hy : 0 < y) (hA : y ≠ p.A) : poleD p y < 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (S_pos p hy))
      (add_pos (mul_pos hp.k hp.A) (mul_pos hp.q hy)))
    (mul_pos hy (sq_pos_of_ne_zero (sub_ne_zero.mpr hA)))

omit hp in
theorem regularD_eq (w : Shape p) (hw : p.f w.b * p.β = p.θ) {y : ℝ} (hy : 0 < y) :
    regularD p y = p.β * w.UD y + p.α * poleD p y := by
  rw [regularD,w.UD_eq hy,← hw]; ring

theorem fall (w : Shape p) (hw : p.f w.b * p.β = p.θ) {y : ℝ}
    (hy : p.A < y) (hb : w.B < y) : slope p y < p.γ := by
  have hn := hp.A.trans hy
  have hd : regularD p y < 0 := by
    rw [regularD_eq w hw hn]
    exact add_neg (mul_neg_of_pos_of_neg hp.β_pos (w.peak.falls y hb))
      (mul_neg_of_pos_of_neg hp.α (hp.pole_neg hn hy.ne'))
  exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos hd (heightD_right p hn hy))

variable {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (he : height p l = height p n) (hm : W p n = W p l)
include hl hlA hAn he hm

theorem secants : -p.θ + p.β * D p l n + p.α * T p l n = 0 := by
  have hd := force_difference p hp.regular hp.index hp.k hl hlA hAn he
  rw [hm, sub_self] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left
    (sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hp.k)).ne'

theorem D_lt : D p l n < p.θ / p.β := by
  rw [lt_div_iff₀ hp.β_pos]
  linarith only [hp.secants hl hlA hAn he hm,mul_pos hp.α (T_drop hp.regular hp.k hl hlA hAn).1]

theorem beyond (w : Shape p) (hw : p.f w.b * p.β = p.θ) : w.B < n := by
  have hh := hp.D_lt hl hlA hAn he hm
  have hS : 0 < S p n - S p l :=
    sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hp.k)
  rw [← (eq_div_iff hp.β_pos.ne').mpr hw,D,div_lt_iff₀ hS] at hh
  have hv : w.U n < w.U l := by unfold Shape.U; linarith only [hh]
  by_contra! hn
  exact hv.not_ge (w.peak.inc ⟨hl,(hlA.trans hAn).le.trans hn⟩
    ⟨hp.A.trans hAn,hn⟩ (hlA.trans hAn)).le

theorem slope_difference :
    slope p n - slope p l =
      p.β * test p (Jd p) l n (D p l n) + p.α * test p (poleD p) l n (T p l n) := by
  have ht := hp.secants hl hlA hAn he hm
  have heq : p.θ = p.β * D p l n + p.α * T p l n := by linarith only [ht]
  unfold slope regularD test
  rw [heq]; ring

theorem slope_down (hk : 2/3 < p.k) (hh : p.p ≤ p.pStar ∨ p.θ / p.β ≤ p.f p.p) :
    slope p n < slope p l := by
  have hpk : p.p ≤ p.k := by
    rcases hh with hv | hv
    · unfold Params.pStar at hv; linarith
    have hn : 0 < p.f p.p := (div_pos hp.θ hp.β_pos).trans_le hv
    have hm : p.p < 1 := (z_mem hp.A).2
    unfold Params.f at hn
    exact (sub_pos.mp (pos_of_mul_pos_right ((div_pos_iff_of_pos_right hp.k).mp hn)
      (sub_nonneg.mpr hm.le))).le
  have hd := D_pos hp.regular hl hlA hAn he hk.le hpk (.inl hk)
  have hd' : D p l n < p.f p.p ∨ p.p ≤ p.pStar :=
    hh.elim Or.inr (fun h => Or.inl ((hp.D_lt hl hlA hAn he hm).trans_le h))
  rw [← sub_neg,hp.slope_difference hl hlA hAn he hm]
  exact add_neg (mul_neg_of_pos_of_neg hp.β_pos (D_drop hp.regular hp.k hl hlA hAn he hd hd'))
    (mul_neg_of_pos_of_neg hp.α (T_drop hp.regular hp.k hl hlA hAn).2)

end SinkRange
end
end FourCycles.Saddle
