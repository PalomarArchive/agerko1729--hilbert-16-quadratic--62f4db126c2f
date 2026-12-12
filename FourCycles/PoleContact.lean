module

public import FourCycles.PoleMoment

@[expose] public section

/-! # Contacts for equal-sign residues (§6) -/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams)

theorem mean_equal (hp : p.regular) (hq : p.q < 1) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (h₁ : p.A x ≠ 0) (h₂ : p.A y ≠ 0) (hF : p.F x = p.F y)
    (hD : p.D x = p.D y) : p.L+p.U*p.poleMean 1 x y+p.V*p.poleMean p.K x y = 0 := by
  have hk : 0 < p.k := sub_pos.mpr hq
  have hs : p.S x < p.S y := Real.rpow_lt_rpow hx.le hxy hk
  have hg := p.mean_gap hp hq hx hxy h₁ h₂ hF
  rw [hD,sub_self,mul_zero] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left (sub_pos.mpr hs).ne'

theorem slope_reach {s : ℝ} (hs : 0 < s) (hn : p.A s ≠ 0) :
    (p.γ-p.slope s)*p.reach s = p.B s := by
  change _*(p.A s/s^2) = _
  unfold slope
  field_simp
  ring

namespace PoleChart
variable {p} {x y m r : ℝ} (w : PoleChart p x y m r)

theorem crosses (hp : p.regular) (hq : p.q < 1) (hF : p.F x = p.F y)
    {u v c : ℝ} (hB : ∀ t, p.B t = p.L+u*p.b m t+v*p.b r t)
    (hM : p.L+u*p.poleMean m x y+v*p.poleMean r x y = 0)
    (hu : 0 ≤ c*u) (hv : 0 ≤ c*v) (hn : c*u ≠ 0 ∨ c*v ≠ 0)
    {t : ℝ} (ht : t=x ∨ t=y) (ha : p.A t ≠ 0) :
    0 < c*(p.γ-v*w.v-p.slope t)*p.reach t := by
  have ht' : 0 < t := by rcases ht with rfl | rfl; exact w.xp; exact w.xp.trans (w.active.1.trans w.active.2)
  have hs := p.slope_reach ht' ha
  rw [hB] at hs
  have he : p.b r t = w.u+w.v*p.reach t := by
    rcases ht with rfl | rfl
    · exact w.pair_end.1
    exact w.pair_end.2
  rw [he] at hs
  have ha := sub_pos.mpr (p.above_active hq w.xp w.active ht'
    (ht.elim (fun h => .inl (h.trans_lt w.active.1)) (fun h => .inr h.ge)))
  have hb := sub_pos.mpr (w.upper hp hq hF)
  have hg : 0 < (c*u)*(p.b m t-p.poleMean m x y)+(c*v)*(w.u-p.poleMean r x y) := by
    rcases hn with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (hu.lt_of_ne' h) ha) (mul_nonneg hv hb.le)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu ha.le) (mul_pos (hv.lt_of_ne' h) hb)
  linarith only [congrArg (c*·) hs,congrArg (c*·) hM,hg]

theorem fit_bound (t : ℝ) (ht : p.b r x ≤ t) (ht' : p.b r y ≤ t)
    (h : p.reach x*p.reach y < 0) : w.u ≤ t := by
  rw [w.pair_end.1] at ht
  rw [w.pair_end.2] at ht'
  by_contra! hn
  have hx : w.v*p.reach x < 0 := by linarith
  have hy : w.v*p.reach y < 0 := by linarith
  linarith only [mul_pos_of_neg_of_neg hx hy,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w.v) h.le]

end PoleChart

theorem small_low_switch (hp : p.regular) (hq : p.q < 1) {x y c : ℝ} (hx : x ∈ Ioo 0 1)
    (hy : y ∈ Ioo 1 p.K) (hF : p.F x=p.F y) (hD : p.D x=p.D y)
    (hu : 0 ≤ c*p.U) (hv : 0 ≤ c*p.V) (hn : c*p.U ≠ 0 ∨ c*p.V ≠ 0) :
    c*p.slope x < c*p.slope y := by
  let w := p.poleLow hp hq hx hy
  have hx' := p.A_low hp.1 hx.2
  have hy' := p.A_middle hy
  have hg := p.mean_equal hp hq hx.1 (hx.2.trans hy.1) hx'.ne' hy'.ne hF hD
  have h₁ := w.crosses hp hq hF (fun _ => rfl) hg hu hv hn (.inl rfl) hx'.ne'
  have h₂ := w.crosses hp hq hF (fun _ => rfl) hg hu hv hn (.inr rfl) hy'.ne
  have h₃ : 0 < p.reach x := div_pos hx' (sq_pos_of_pos hx.1)
  have h₄ : p.reach y < 0 := div_neg_of_neg_of_pos hy' (sq_pos_of_pos (zero_lt_one.trans hy.1))
  linarith only [pos_of_mul_pos_left h₁ h₃.le,neg_of_mul_pos_left h₂ h₄.le]

theorem small_high_switch (hp : p.regular) (hq : -(1/2) < p.q) (hQ : p.q < 1)
    {x y c : ℝ} (hx : x ∈ Ioo 1 p.K) (hy : p.K < y) (hF : p.F x=p.F y) (hD : p.D x=p.D y)
    (hu : 0 ≤ c*p.U) (hv : 0 ≤ c*p.V) (hn : c*p.U ≠ 0 ∨ c*p.V ≠ 0) :
    c*p.slope y < c*p.slope x := by
  let w := p.poleHigh hp hq hx hy
  have hx' := p.A_middle hx
  have hy' := p.A_high hp.1 hy
  have hg := p.mean_equal hp hQ (zero_lt_one.trans hx.1) (hx.2.trans hy) hx'.ne hy'.ne' hF hD
  have hg' : p.L+p.V*p.poleMean p.K x y+p.U*p.poleMean 1 x y = 0 := by linarith only [hg]
  have hB (t : ℝ) : p.B t=p.L+p.V*p.b p.K t+p.U*p.b 1 t := by unfold B; ring
  have h₁ := w.crosses hp hQ hF hB hg' hv hu hn.symm (.inl rfl) hx'.ne
  have h₂ := w.crosses hp hQ hF hB hg' hv hu hn.symm (.inr rfl) hy'.ne'
  have h₃ : p.reach x < 0 := div_neg_of_neg_of_pos hx' (sq_pos_of_pos (zero_lt_one.trans hx.1))
  have h₄ := p.reach_pos hp hy
  linarith only [neg_of_mul_pos_left h₁ h₃.le,pos_of_mul_pos_left h₂ h₄.le]

theorem b_below_incr (hq : p.q < 1) {r x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < r) :
    p.b r x ≤ p.b r y := by
  have hk : 0 ≤ p.k := (sub_pos.mpr hq).le
  have he (s : ℝ) (hs : s < r) : p.b r s = s/(r-s)^2+p.k/(r-s) := by
    unfold b k
    field_simp [(sub_neg.mpr hs).ne,(sub_pos.mpr hs).ne']
    ring
  have hy' := hx.trans_le hxy
  rw [he x (hxy.trans_lt hy),he y hy]
  gcongr

theorem b_above_decr (hq : p.q < 0) {r x y : ℝ} (hx : r < x) (hxy : x ≤ y) (hy : 0 ≤ p.b r y) :
    p.b r y ≤ p.b r x := by
  have hy' := hx.trans_le hxy
  have ha : 0 ≤ p.q*y+p.k*r :=
    (div_nonneg_iff.mp hy).resolve_right (fun h => (sq_pos_of_pos (sub_pos.mpr hy')).not_ge h.2) |>.1
  have hb : p.q*y+p.k*r ≤ p.q*x+p.k*r := by
    linarith only [mul_le_mul_of_nonpos_left hxy hq.le]
  unfold b
  refine (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans ?_
  apply div_le_div_of_nonneg_left (ha.trans hb) (sq_pos_of_pos (sub_pos.mpr hx))
  gcongr

theorem small_low_after (hp : p.regular) (hq : p.q < 1) {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 1 p.K) (hz : z ∈ Ico y p.K)
    (hF : p.F x=p.F y) (hD : p.D x=p.D y) (hu : p.U ≤ 0) (hv : p.V ≤ 0) : p.slope z < 1/4 := by
  have hxy := hx.2.trans hy.1
  have hz' : z ∈ Ioo 1 p.K := ⟨hy.1.trans_le hz.1,hz.2⟩
  have ha := p.A_middle hz'
  have hd := p.mean_equal hp hq hx.1 hxy (p.A_low hp.1 hx.2).ne' (p.A_middle hy).ne hF hD
  let w := p.poleLow hp hq hx hy
  have he := p.above_active hq hx.1 w.active (zero_lt_one.trans hz'.1) (.inr hz.1)
  have hf : p.poleMean p.K x y ≤ p.b p.K z := by
    refine (w.upper hp hq hF).le.trans (w.fit_bound _ (p.b_below_incr hq hx.1 (hxy.le.trans hz.1) hz.2)
      (p.b_below_incr hq (zero_lt_one.trans hy.1) hz.1 hz.2) ?_)
    exact mul_neg_of_pos_of_neg (div_pos (p.A_low hp.1 hx.2) (sq_pos_of_pos hx.1))
      (div_neg_of_neg_of_pos (p.A_middle hy) (sq_pos_of_pos (zero_lt_one.trans hy.1)))
  have hb : p.B z ≤ 0 := by
    unfold B
    linarith only [hd,mul_le_mul_of_nonpos_left he.le hu,mul_le_mul_of_nonpos_left hf hv]
  have hs := mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos (sq_nonneg z) ha.le) hb
  unfold slope
  linarith only [hs,p.gamma_lt hp]

theorem small_high_after (hp : p.regular) (hq : -(1/2) < p.q) (hQ : p.q < 0)
    (hL : 0 < p.L) {x y z : ℝ} (hx : x ∈ Ioo 1 p.K) (hy : p.K < y) (hz : z ∈ Ioc 1 x)
    (hF : p.F x=p.F y) (hD : p.D x=p.D y) (hu : p.U ≤ 0) (hv : p.V ≤ 0) : p.slope z < 1/4 := by
  have hq' := hQ.trans zero_lt_one
  have hxy := hx.2.trans hy
  have hz' : z ∈ Ioo 1 p.K := ⟨hz.1,hz.2.trans_lt hx.2⟩
  have ha := p.A_middle hz'
  have hx' := zero_lt_one.trans hx.1
  have hd := p.mean_equal hp hq' hx' hxy (p.A_middle hx).ne (p.A_high hp.1 hy).ne' hF hD
  let w := p.poleHigh hp hq hx hy
  have he := p.above_active hq' hx' w.active (zero_lt_one.trans hz'.1) (.inl hz'.2)
  have hc : 0 < p.poleMean 1 x y := by
    by_contra! ht
    have hK := p.pole_active hq' hx' w.active
    have hk : 0 < p.k := sub_pos.mpr hq'
    have hh := hK.trans (div_neg_of_neg_of_pos (neg_neg_of_pos hk) (sub_pos.mpr hy))
    linarith only [hd,hL,mul_nonneg_of_nonpos_of_nonpos hu ht,mul_nonneg_of_nonpos_of_nonpos hv hh.le]
  have hfit := w.fit_bound (max (p.b 1 x) (p.b 1 y)) (le_max_left _ _) (le_max_right _ _)
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (p.A_middle hx) (sq_pos_of_pos hx')) (p.reach_pos hp hy))
  have hf : p.poleMean 1 x y ≤ p.b 1 z := by
    rcases le_max_iff.mp ((w.upper hp hq' hF).le.trans hfit) with h | h
    · exact h.trans (p.b_above_decr hQ hz.1 hz.2 (hc.le.trans h))
    exact h.trans (p.b_above_decr hQ hz.1 (hz.2.trans hxy.le) (hc.le.trans h))
  have hb : p.B z ≤ 0 := by
    unfold B
    linarith only [hd,mul_le_mul_of_nonpos_left he.le hv,mul_le_mul_of_nonpos_left hf hu]
  have hs := mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos (sq_nonneg z) ha.le) hb
  unfold slope
  linarith only [hs,p.gamma_lt hp]

theorem residues_ne {x y : ℝ} (hL : 0 < p.L)
    (hd : p.L+p.U*p.poleMean 1 x y+p.V*p.poleMean p.K x y = 0) : p.U ≠ 0 ∨ p.V ≠ 0 := by
  by_contra! h
  rw [h.1,h.2,zero_mul,zero_mul,add_zero,add_zero] at hd
  exact hL.ne' hd

theorem b_below_pos (hq : p.q < 1) {r x : ℝ} (hx : 0 < x) (hxr : x < r) : 0 < p.b r x := by
  unfold b k
  exact div_pos (by linarith only [hx,mul_pos (sub_pos.mpr hq) (sub_pos.mpr hxr)])
    (sq_pos_of_ne_zero (sub_neg.mpr hxr).ne)

theorem small_gamma (hp : p.regular) (hq : -(1/2) < p.q) (hQ : p.q < 0) : p.γ < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hQ (by linarith)) (sq_pos_of_ne_zero hp.2.2.2.2)

theorem small_C (hp : p.regular) (hq : -(1/2) < p.q) (hQ : p.q < 0) (hL : 0 < p.L) : 0 < p.C := by
  change 0 < (1-p.q)*p.C+p.γ at hL
  exact pos_of_mul_pos_right (by linarith only [hL,p.small_gamma hp hq hQ] : 0 < (1-p.q)*p.C)
    (by linarith)

end FourCycles.DoubleParams
