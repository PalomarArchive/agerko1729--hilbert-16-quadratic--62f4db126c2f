module

public import FourCycles.SinkRegion
public import FourCycles.OneSides

@[expose] public section

/-!
# Secants in the negative-index sink case (§10)

After a crossing, compare J and the pole with the secants at the
crossing itself. This avoids extending either height interval.
-/

namespace FourCycles.Saddle
open Set Excursion
noncomputable section

structure NegativeSink (p : Params) : Prop where
  regular : p.saddleRange
  index : p.q ≠ -1
  neg : p.q < 0
  sink : 0 < p.α
  theta : 0 ≤ p.θ

namespace NegativeSink
variable {p : Params} (hp : NegativeSink p)
include hp
theorem k : 0 < p.k := by unfold Params.k; linarith [hp.neg]

variable {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
include hl hlA hAn

theorem Dpos : 0 < D p l n :=
  div_pos (sub_pos.mpr (One.J_mono p hp.neg hl (hlA.trans hAn)))
    (sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hp.k))

theorem Jfall {y : ℝ} (hy : n ≤ y) : Jd p y < D p l n * Sd p y := by
  have hn := hp.regular.1.trans hAn
  have hu := (secant_bounds hp.regular hp.k hl hlA hAn).1
  have hd := hp.Dpos hl hlA hAn
  have hS : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hp.k)
  obtain ⟨w,_,hw⟩ := Shape.exists_level hp.k hd
    (hu.trans ((div_lt_one (by linarith)).mpr (by linarith)))
  have he : w.U l = w.U n := by
    unfold Shape.U
    rw [hw]
    have hm := div_mul_cancel₀ (J p n-J p l) hS.ne'
    change D p l n*(S p n-S p l) = _ at hm
    linarith only [hm]
  have hh : w.UD y < 0 :=
    w.peak.falls y ((w.peak.straddle hl (hlA.trans hAn) he).2.trans_le hy)
  rwa [w.UD_eq (hn.trans_le hy),hw,sub_neg] at hh

theorem pole_fall {y : ℝ} (hy : y = l ∨ n ≤ y) :
    D p l n*poleD p y < T p l n*Jd p y := by
  have hn := hp.regular.1.trans hAn
  have hu := secant_bounds hp.regular hp.k hl hlA hAn
  have hd := hp.Dpos hl hlA hAn
  have hT := (T_drop hp.regular hp.k hl hlA hAn).1
  have hpos : 0 < y := hy.elim (fun h => h.symm ▸ hl) (fun h => hn.trans_le h)
  have hne : y ≠ p.A := hy.elim (fun h => h.symm ▸ hlA.ne) (fun h => (hAn.trans_le h).ne')
  have hr : D p l n*poleRatio p y < T p l n := by
    rcases hy with rfl | hy
    · have hratio : poleRatio p y < 0 := div_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hlA)
      exact (mul_neg_of_pos_of_neg hd hratio).trans hT
    have hv : poleRatio p y ≤ poleRatio p n := by
      apply (div_le_div_iff₀ (sub_pos.mpr (hAn.trans_le hy)) (sub_pos.mpr hAn)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1+p.A by linarith [hp.regular.1])]
    apply (mul_le_mul_of_nonneg_left hv hd.le).trans_lt
    apply lt_trans _ hu.2.2
    rw [poleRatio,← mul_div_assoc,div_lt_div_iff_of_pos_right (sub_pos.mpr hAn)]
    exact (lt_div_iff₀ (by linarith)).mp hu.1
  linarith only [mul_lt_mul_of_pos_left (rpoleD hpos hp.regular.1 hne) hd,
    mul_lt_mul_of_pos_right hr (One.Jd_pos p hp.neg hpos)]

variable (he : height p l = height p n) (hm : W p n = W p l)
include he hm

theorem secants : -p.θ+p.β*D p l n+p.α*T p l n = 0 := by
  have hd := force_difference p hp.regular hp.index hp.k hl hlA hAn he
  rw [hm,sub_self] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left
    (sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hp.k)).ne'

theorem fall {y : ℝ} (hy : n ≤ y) : slope p y < p.γ := by
  have hv := hp.secants hl hlA hAn he hm
  have h₁ := mul_le_mul_of_nonneg_left (hp.Jfall hl hlA hAn hy).le hp.theta
  have h₂ := mul_lt_mul_of_pos_left (hp.pole_fall hl hlA hAn (.inr hy)) hp.sink
  have hd : regularD p y < 0 := by
    apply neg_of_mul_neg_right (a := D p l n) _ (hp.Dpos hl hlA hAn).le
    unfold regularD
    linarith only [h₁,h₂,congrArg (Jd p y*·) hv]
  exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos hd
    (heightD_right p (hp.regular.1.trans (hAn.trans_le hy)) (hAn.trans_le hy)))

theorem slope_difference :
    slope p n-slope p l =
      p.β*test p (Jd p) l n (D p l n)+p.α*test p (poleD p) l n (T p l n) := by
  have heq : p.θ = p.β*D p l n + p.α*T p l n := by
    linarith only [hp.secants hl hlA hAn he hm]
  unfold slope regularD test
  rw [heq]; ring

omit he hm in
theorem JT :
    D p l n*test p (poleD p) l n (T p l n) < T p l n*test p (Jd p) l n (D p l n) := by
  have h₁ := hp.pole_fall hl hlA hAn (.inr le_rfl)
  have h₂ := hp.pole_fall hl hlA hAn (.inl rfl)
  have hh := sub_lt_sub
    (mul_lt_mul_of_pos_right h₁ (inv_pos.mpr (heightD_right p (hp.regular.1.trans hAn) hAn)))
    (mul_lt_mul_of_neg_right (c := (heightD p l)⁻¹) h₂ (by rw [← one_div]; exact one_div_neg.mpr (heightD_left p hl hlA)))
  unfold test
  simp only [div_eq_mul_inv]
  linarith only [hh]

theorem necessary (hs : slope p l ≤ slope p n) :
    0 < p.θ ∧ 0 < p.β ∧ p.pStar < p.p ∧ p.f p.p ≤ D p l n := by
  have hg := hp.slope_difference hl hlA hAn he hm
  have hh : 0 ≤ p.β*test p (Jd p) l n (D p l n)+p.α*test p (poleD p) l n (T p l n) :=
    hg ▸ sub_nonneg.mpr hs
  have hθ := hp.secants hl hlA hAn he hm
  have hd := hp.Dpos hl hlA hAn
  have ht := (T_drop hp.regular hp.k hl hlA hAn).2
  have hp' : 0 < p.θ*test p (Jd p) l n (D p l n) := by
    linarith only [congrArg (test p (Jd p) l n (D p l n)*·) hθ,mul_nonneg hd.le hh,
      mul_lt_mul_of_pos_left (hp.JT hl hlA hAn) hp.sink]
  have hj := pos_of_mul_pos_right hp' hp.theta
  have hb : 0 < p.β := by
    apply pos_of_mul_pos_left _ hj.le
    linarith [mul_neg_of_pos_of_neg hp.sink ht]
  have hu := D_drop hp.regular hp.k hl hlA hAn he hd
  exact ⟨pos_of_mul_pos_left hp' hj.le,hb,lt_of_not_ge (fun h => hj.le.not_gt (hu (.inr h))),
    le_of_not_gt (fun h => hj.le.not_gt (hu (.inl h)))⟩

end NegativeSink
end
end FourCycles.Saddle
