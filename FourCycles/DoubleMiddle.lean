module

public import FourCycles.DoubleWidth

@[expose] public section

/-!
# Two-root slope comparisons at a positive index (§6.2)

Uniform strict multiplier inequalities give bounds for the actual
physical nest. The negative-coefficient comparison on the low pair
uses the corrected slope identity and only samples positive forces.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

theorem γ_pos (hq : 0 < p.q) : 0 < p.γ := by
  unfold γ
  positivity

theorem b_pos (hq : 0 < p.q) (hq' : p.q < 1) {y r : ℝ}
    (hy : 0 < y) (hr : 0 < r) (hn : y ≠ r) : 0 < p.b r y := by
  have hk : 0 < p.k := sub_pos.mpr hq'
  have hd := sub_ne_zero.mpr hn
  unfold b
  positivity

theorem slope_lt {y : ℝ} (hy : 0 < y) (ha : 0 < p.A y * p.B y) : p.slope y < p.γ := by
  unfold slope
  rw [sub_lt_self_iff, div_mul_eq_mul_div]
  rcases mul_pos_iff.mp ha with h | h
  · exact div_pos (mul_pos (sq_pos_of_pos hy) h.2) h.1
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_pos hy) h.2) h.1

theorem slope_gt {y : ℝ} (hy : 0 < y) (ha : p.A y * p.B y < 0) : p.γ < p.slope y := by
  unfold slope
  have hd : y ^ 2 / p.A y * p.B y < 0 := by
    rw [div_mul_eq_mul_div]
    rcases mul_neg_iff.mp ha with h | h
    · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hy) h.2) h.1
    · exact div_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hy) h.2) h.1
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ hd)

theorem slope_corrected (hp : p.regular) {y : ℝ} (hy : y ≠ 0) (ha : p.A y ≠ 0) :
    p.A y * (p.slope y - 2 * p.q / (1 + 2 * p.q)^2) =
      -(p.k * (1 + p.K) * y + 2 * p.q * y ^ 2) / (1 + 2 * p.q)^2 -
      (p.U / (y - 1)^2 + p.V / (y - p.K)^2) * y^3 - p.k * y^2 * p.N y := by
  obtain ⟨h₁,h₂⟩ := p.away ha
  have ht := hp.2.2.2.2
  rw [p.N_eq hp hy h₁ h₂]
  unfold slope B b γ L
  field_simp
  unfold k A
  ring

theorem low_slope (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1)
    {y : ℝ} (hy : 0 < y) (ha : p.A y ≠ 0) (hd : 0 < p.D y)
    (hu : 0 ≤ p.U / (y - 1)^2 + p.V / (y - p.K)^2) :
    p.A y * (p.slope y - 2 * p.q / (1 + 2 * p.q)^2) < 0 := by
  have hn : 0 < p.N y := pos_of_mul_pos_right hd (p.S_pos hy).le
  have hk : 0 < p.k := sub_pos.mpr hq'
  have hr := hp.1
  rw [p.slope_corrected hp hy.ne' ha]
  have h₁ : 0 < (p.k * (1 + p.K) * y + 2 * p.q * y ^ 2) / (1 + 2 * p.q)^2 := by positivity
  have h₂ : 0 ≤ (p.U / (y - 1)^2 + p.V / (y - p.K)^2) * y^3 := by positivity
  have h₃ : 0 < p.k * y^2 * p.N y := by positivity
  rw [neg_div]
  linarith

variable {p} {m c : ℝ} {g : Graph p m}

theorem Graph.U_pos (g : Graph p m) (hk : 1 < p.K) (hl : g.l ≤ 1) (hm : 1 < m) :
    0 < p.U := div_pos (g.below 1 ⟨hl, hm⟩) (sub_pos.mpr hk)

theorem Graph.U_neg (g : Graph p m) (hk : 1 < p.K) (hm : m < 1) (hh : 1 ≤ g.h) :
    p.U < 0 := div_neg_of_neg_of_pos (g.above 1 ⟨hm, hh⟩) (sub_pos.mpr hk)

theorem Graph.V_pos (g : Graph p m) (hk : 1 < p.K) (hm : m < p.K) (hh : p.K ≤ g.h) :
    0 < p.V := div_pos (neg_pos.mpr (g.above p.K ⟨hm, hh⟩)) (sub_pos.mpr hk)

theorem Graph.V_neg (g : Graph p m) (hk : 1 < p.K) (hl : g.l ≤ p.K) (hm : p.K < m) :
    p.V < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (g.below p.K ⟨hl, hm⟩)) (sub_pos.mpr hk)

/-- Attraction on the low pair, for either sign of the corrected coefficient. -/
theorem Graph.Low.attracts_pos (h : g.Low c) (hp : p.regular)
    (hq : 0 < p.q) (hq' : p.q < 1) (hm : 1 < m) (hv : 0 ≤ p.V) : g.τ c < g.τ g.l := by
  have hu := g.U_pos hp.1 h.start.le hm
  have hs (y : ℝ) : 0 ≤ p.U / (y - 1)^2 + p.V / (y - p.K)^2 := by positivity
  refine h.attracts hp hm ?_
  intro z hz u hu' he
  have hzp := g.lp.trans hz.1
  have hup := zero_lt_one.trans hu'.1
  have hza := p.A_low hp.1 hz.2
  have hua := p.A_middle ⟨hu'.1, hu'.2.trans_le h.cap⟩
  have hd : 0 < p.D z := mul_pos (p.S_pos hzp) (div_pos (g.below z ⟨hz.1.le, hz.2.trans hm⟩) hza)
  have hem := neg_of_mul_neg_right (p.low_slope hp hq hq' hzp hza.ne' hd (hs z)) hza.le
  have him := pos_of_mul_neg_right (p.low_slope hp hq hq' hup hua.ne (he.symm ▸ hd) (hs u)) hua.le
  have hh : 0 < 2 * p.q / (1 + 2 * p.q)^2 := by positivity
  exact ⟨hh.trans (sub_pos.mp him), (sub_neg.mp hem).trans (sub_pos.mp him)⟩

theorem Graph.High.attracts_pos (h : g.High c) (hp : p.regular) (hq : 0 < p.q)
    (hq' : p.q < 1) (hm : m < p.K) (hu : 0 ≤ p.U) (hl : 0 ≤ p.L) :
    g.τ g.h < g.τ c := by
  have hv := g.V_pos hp.1 hm h.stop.le
  have hs (y : ℝ) (hy : 0 < y) (hn : p.A y ≠ 0) : 0 < p.B y := by
    have h₁ := p.b_pos hq hq' hy zero_lt_one (p.away hn).1
    have h₂ := p.b_pos hq hq' hy (zero_lt_one.trans hp.1) (p.away hn).2
    unfold B
    positivity
  refine h.attracts hp hm ?_
  intro z hz u hu' _
  have hzp := zero_lt_one.trans (hp.1.trans hz.1)
  have hup := zero_lt_one.trans (h.floor.trans_lt hu'.1)
  have hza := p.A_high hp.1 hz.1
  have hua := p.A_middle ⟨h.floor.trans_lt hu'.1, hu'.2⟩
  have hem := p.slope_lt hzp (mul_pos hza (hs z hzp hza.ne'))
  have him := p.slope_gt hup (mul_neg_of_neg_of_pos hua (hs u hup hua.ne))
  exact ⟨(p.γ_pos hq).trans him, hem.trans him⟩

theorem Graph.high_only (g : Graph p m) (hp : p.regular) (hm : 1 < m) (hu : p.U ≤ 0) :
    g.High g.l ∧ 1 < g.l := by
  have h : 1 < g.l := lt_of_not_ge fun h => hu.not_gt (g.U_pos hp.1 h hm)
  rcases g.activity hp.1 with h' | h'
  · exact (h.not_gt h'.1).elim
  · exact ⟨⟨h'.1,h'.2,h.le,le_rfl,g.Il⟩,h⟩

theorem Graph.low_only (g : Graph p m) (hp : p.regular) (hm : m < p.K) (hv : p.V ≤ 0) :
    g.Low g.h ∧ g.h < p.K := by
  have h : g.h < p.K := lt_of_not_ge fun h => hv.not_gt (g.V_pos hp.1 hm h)
  rcases g.activity hp.1 with h' | h'
  · exact ⟨⟨h'.1,h'.2,h.le,le_rfl,g.Ih⟩,h⟩
  · exact (h.not_gt h'.2).elim

theorem Graph.high_repels (g : Graph p m) (hp : p.regular) (hq : 0 < p.q)
    (hq' : p.q < 1) (hm : p.K < m) (hu : p.U ≤ 0) (hl : p.L ≤ 0) :
    0 < g.exponent := by
  obtain ⟨h,h'⟩ := g.high_only hp (hp.1.trans hm) hu
  have hv := g.V_neg hp.1 h.start.le hm
  have hs (y : ℝ) (hy : 0 < y) (hn : p.A y ≠ 0) : p.B y < 0 := by
    have h₁ := p.b_pos hq hq' hy zero_lt_one (p.away hn).1
    have h₂ := p.b_pos hq hq' hy (zero_lt_one.trans hp.1) (p.away hn).2
    exact add_neg_of_nonpos_of_neg (add_nonpos hl (mul_nonpos_of_nonpos_of_nonneg hu h₁.le))
      (mul_neg_of_neg_of_pos hv h₂)
  refine h.repels hp hm ?_
  intro z hz u hu' _
  have hzp := g.lp.trans hz.1
  have hup := zero_lt_one.trans (hp.1.trans hu'.1)
  have hza := p.A_middle ⟨h'.trans hz.1,hz.2⟩
  have hua := p.A_high hp.1 hu'.1
  have hem := p.slope_lt hzp (mul_pos_of_neg_of_neg hza (hs z hzp hza.ne))
  have him := p.slope_gt hup (mul_neg_of_pos_of_neg hua (hs u hup hua.ne'))
  exact ⟨(p.γ_pos hq).trans him, hem.trans him⟩

/-- Positive index, nonnegative corrected coefficient, both residues
nonnegative, and a mark strictly between the two damping zeros. -/
theorem middle_unique (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1)
    (hl : 0 ≤ p.L) (hu : 0 ≤ p.U) (hv : 0 ≤ p.V)
    {a : Plane} (hm : a.2 ∈ Ioo 1 p.K) : (p.field.nest a).Subsingleton := by
  apply p.unique_of_sign hp (zero_lt_one.trans hm.1) (-1)
  intro v _
  rw [neg_one_mul, neg_pos]
  exact v.exponent_neg hp.1 (fun _ h => h.attracts_pos hp hq hq' hm.1 hv)
    (fun _ h => h.attracts_pos hp hq hq' hm.2 hu hl)

theorem high_unique (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1)
    (hl : p.L ≤ 0) (hu : p.U ≤ 0) {a : Plane} (hm : p.K < a.2) :
    (p.field.nest a).Subsingleton := by
  apply p.unique_of_sign hp (zero_lt_one.trans (hp.1.trans hm)) 1
  intro v _
  rw [one_mul]
  exact v.high_repels hp hq hq' hm hu hl

end FourCycles.DoubleParams
