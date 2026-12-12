module

public import FourCycles.StableWideRange

@[expose] public section

/-! # The excess of work on the far right wing (§9) -/

namespace FourCycles.One.Stable.Wide
open Set
noncomputable section

namespace Data
variable {d : Data}

structure Far (d : Data) : Prop where
  m : d.m ∈ Ioo (9/5) (15/7)
  alpha : d.a ∈ Ioo 0 (1/29)
  ell : d.l ∈ Ioo 0 (1/60)
  pole : d.p ∈ Ioo 0 d.a
  scale : d.c ∈ Ioo 0 1
  ratio : 2*(1+d.a)*d.l < d.a*(1-d.l)
  sign : 0 < d.MR
  bound : d.k*d.BR*d.TR < 107/100

namespace Far
variable (w : Far d)
include w

theorem limits : 9/14 < d.k ∧ 7/22 < d.q ∧ d.q < 1/2 := by
  have hm : 0 < d.m := by linarith [w.m.1]
  unfold k q
  rw [lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · linarith [w.m.1]
  constructor <;> linarith [w.m.1,w.m.2]

theorem sum : d.k+d.q = 1 := by
  have hm : 0 < d.m := by linarith [w.m.1]
  unfold k q;field_simp

theorem rate : 1+d.l/d.q < d.k*d.BR := by
  have hq : 0 < d.q := by linarith [w.limits.2.1]
  have hk : 0 < d.k := by linarith [w.limits.1]
  have ha := w.alpha.1
  have hl := w.ell.1
  have he : d.l < d.a*(1-d.l)-(1+d.a)*d.l := by
    linarith only [w.ratio,mul_pos ha hl]
  have ht : d.k*d.BR - (1+d.l/d.q) =
      (d.a*(1-d.l)-(1+d.a)*d.l-d.l)/d.q + d.a*d.l*(1+d.k/(1+d.q)) := by
    unfold BR
    have hv : d.k = 1-d.q := by linarith only [w.sum]
    field_simp
    rw [hv];ring
  rw [←sub_pos,ht]
  have := sub_pos.mpr he
  positivity

theorem size : d.c < 1/24 := by
  by_contra! hc
  have hq : 0 < d.q := by linarith [w.limits.2.1]
  have hk : 0 < d.k := by linarith [w.limits.1]
  have hM := w.sign
  have hp := w.pole.1
  have hl := w.ell.1
  have ha := w.alpha.1
  have hMl : d.MR < d.q := by unfold MR;linarith [w.alpha.2]
  have hr : 0 < d.k*d.c-d.l := by
    linarith only [mul_le_mul_of_nonneg_left hc hk.le,w.ell.2,w.limits.1]
  have hs : d.k*d.c-d.l < d.K-d.c*d.MR := by
    have h := mul_pos (sub_pos.mpr w.pole.2) (show 0 < 1+d.a+d.p-d.c by linarith [w.scale.2])
    have hu := mul_pos hl (add_pos hl w.scale.1)
    have he := congrArg (·*d.c) w.sum
    unfold K MR
    linarith only [h,hu,he]
  have hd : (d.k*d.c-d.l)/d.q < d.K/d.MR-d.c := by
    have h := (div_lt_div_of_pos_left hr hM hMl).trans (div_lt_div_of_pos_right hs hM)
    rw [sub_div (d.K),mul_div_cancel_right₀ _ hM.ne'] at h
    exact h
  have hT : 1+(d.k*d.c-d.l)/d.q < d.TR := by
    unfold TR
    linarith only [hd,w.pole.2,w.ratio,mul_pos ha hl]
  have h₁ := div_pos hl hq
  have h₂ := div_pos hr hq
  have hv : 1 < d.k*d.BR := by linarith [w.rate]
  have hf := mul_pos (sub_pos.mpr hv) (show 0 < d.TR-1 by linarith)
  have he : d.l/d.q + (d.k*d.c-d.l)/d.q = d.m*d.c := by
    have hm : 0 < d.m := by linarith [w.m.1]
    unfold q k;field_simp;ring
  have h₃ := mul_lt_mul_of_pos_right w.m.1 w.scale.1
  linarith only [he,hf,w.rate,hT,h₃,hc,w.bound]

theorem weight : 3/2*d.BR < d.JR := by
  have hk : 0 < d.k := by linarith [w.limits.1]
  have hq : 0 < d.q := by linarith [w.limits.2.1]
  have hq' : 0 < 1-2*d.q := by linarith [w.limits.2.2]
  have ha := w.alpha.1
  have hl := w.ell.1
  have hp := w.pole.1
  have hc := w.scale.1
  have he : 0 < 1-d.c := by linarith [w.size]
  have h₁ : (23/24)*(11/4) < d.JR := by
    have hr : (23/24)*(11/4) < ((1+d.p)*(1-d.c)-d.p*d.c)/(1-2*d.q) := by
      rw [lt_div_iff₀ hq']
      linarith only [w.size,w.limits.2.1,mul_pos hp (show 0 < 1-2*d.c by linarith [w.size])]
    unfold JR
    have ht : 0 ≤ d.p*(1-d.c)/(2*d.q) := by positivity
    have hv : 0 ≤ (1+d.p)*d.c/(2*d.k) := by positivity
    linarith only [hr,ht,hv]
  have h₂ : d.BR < (30/29)*(14/9)+22/(7*29)+1/(29*60) := by
    have hv := mul_pos ha hl
    have ht : (1+d.a)*(1-d.l)/d.k < (30/29)*(14/9) := by
      rw [div_lt_iff₀ hk]
      linarith only [w.limits.1,w.alpha.2,hl,hv]
    have hu : (d.a*(1-d.l)-(1+d.a)*d.l)/d.q < 22/(7*29) := by
      rw [div_lt_iff₀ hq]
      linarith only [w.limits.2.1,w.alpha.2,hl,hv]
    have hf : d.a*d.l/(1+d.q) < 1/(29*60) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [mul_lt_mul_of_pos_right w.alpha.2 hl,w.ell.2,hq]
    unfold BR;linarith only [ht,hu,hf]
  linarith only [h₁,h₂]

end Far

theorem beta_bound {m : ℝ} (hm : m ∈ Ioo (9/5) (15/7)) :
    m/(m+1)*(top m-bot m) ≤ beta m*(max 2 m-1) := by
  have h₁ : 0 < m := by linarith [hm.1]
  have h₂ : 0 < m-1 := by linarith [hm.1]
  let B := 1/(m+2)+2*m*(2*m+1)/((m+2)*(3*m+1))
  have hb : 0 < B := by unfold B;positivity
  have hb' : B ≤ 1 := by
    unfold B
    field_simp
    nlinarith only [hm.1,hm.2,mul_pos (sub_pos.mpr hm.2) (by positivity : 0 < m+15/7)]
  have he : m/(m+1)*(top m-bot m) = beta m*(1+(m-2)*B) := by
    unfold B top bot beta
    field_simp;ring
  have ha : 0 ≤ beta m := by unfold beta;positivity
  rw [he]
  apply mul_le_mul_of_nonneg_left _ ha
  rcases le_total m 2 with h | h
  · rw [max_eq_left h];linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hb.le]
  rw [max_eq_right h];linarith only [mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr h)]

end Data

end
end FourCycles.One.Stable.Wide
