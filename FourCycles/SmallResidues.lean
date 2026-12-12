module

public import FourCycles.PoleContact
public import FourCycles.NegativeContact

@[expose] public section

/-! # Small negative index, fields with like-signed residues (§6) -/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable {p : DoubleParams} {m : ℝ}

namespace Graph

variable (g : Graph p m) (hp : p.regular) (hq : -(1/2) < p.q) (hQ : p.q < 0) (hL : 0 < p.L)
include hp hq hQ hL

theorem small_positive_attracts (hm : m ≤ p.K) (hu : 0 ≤ p.U) (hv : 0 ≤ p.V) :
    g.exponent < 0 := by
  have hq' := hQ.trans zero_lt_one
  apply g.exponent_neg hp.1
  · intro c h
    apply h.attracts_of_contacts hp
    · intro x hx
      have hx' := g.lp.trans hx.1
      have h₁ := p.b_below_pos hq' hx' hx.2
      have h₂ := p.b_below_pos hq' hx' (hx.2.trans hp.1)
      have hb : 0 < p.B x := by unfold B; positivity
      exact (p.slope_lt hx' (mul_pos (p.A_low hp.1 hx.2) hb)).trans (p.gamma_lt hp)
    intro x hx y hy hf hd
    have hx' : x ∈ Ioo 0 1 := ⟨g.lp.trans hx.1,hx.2⟩
    have hy' : y ∈ Ioo 1 p.K := ⟨hy.1,hy.2.trans_le h.cap⟩
    have hn := p.residues_ne hL (p.mean_equal hp hq' hx'.1 (hx.2.trans hy.1) (p.A_low hp.1 hx.2).ne'
      (p.A_middle hy').ne hf hd)
    simpa only [one_mul] using p.small_low_switch hp hq' (c := 1) hx' hy' hf hd
      (by simpa using hu) (by simpa using hv) (by simpa using hn)
  intro c h
  apply h.ratio_of_test hp ⟨hQ,p.small_C hp hq hQ hL,hu,hv⟩ hm
  intro y hy x hx hf hd
  have hx' : x ∈ Ioo 1 p.K := ⟨h.floor.trans_lt hx.1,hx.2⟩
  have hn := p.residues_ne hL (p.mean_equal hp hq' (zero_lt_one.trans hx'.1) (hx.2.trans hy.1)
    (p.A_middle hx').ne (p.A_high hp.1 hy.1).ne' hf.symm hd.symm)
  simpa only [one_mul] using p.small_high_switch hp hq hq' (c := 1) hx' hy.1 hf.symm hd.symm
    (by simpa using hu) (by simpa using hv) (by simpa using hn)

omit hq in
theorem small_low_repels (hm : m < p.K) (hu : p.U ≤ 0) (hv : p.V ≤ 0) : 0 < g.exponent := by
  obtain ⟨h,h'⟩ := g.low_only hp hm hv
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have hs : (1:ℝ)^2 = 1 := by norm_num
  have hq' := hQ.trans zero_lt_one
  have hm := i.incr (fun y hy => by rw [one_mul]; exact p.A_middle ⟨hy.1,hy.2.trans h'⟩)
  have hf := i.dominates_after e hp hs (by rw [hi,g.uh]) (by rw [hi,g.dh]) (by
    intro t ht he
    have ht₁ : t ∈ Ioo 0 i.h := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
    have ht₂ : t ∈ Ioo 0 e.h := ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
    have hx := e.in_pair ht₂
    have hy := i.in_pair ht₁
    have hF := (i.match_F e hs (Ioo_subset_Icc_self ht)).symm
    have hx' : e.u t ∈ Ioo 0 1 := ⟨g.lp.trans hx.1,hx.2⟩
    have hy' : i.u t ∈ Ioo 1 p.K := ⟨hy.1,hy.2.trans h'⟩
    have hn := p.residues_ne hL (p.mean_equal hp hq' hx'.1 (hx.2.trans hy.1)
      (p.A_low hp.1 hx.2).ne' (p.A_middle hy').ne hF he.symm)
    constructor
    · simpa only [neg_one_mul,neg_lt_neg_iff] using p.small_low_switch hp hq' (c := -1)
        hx' hy' hF he.symm (by simpa using hu) (by simpa using hv) (by simpa using hn)
    intro s hs'
    have hs'' : s ∈ Ioo 0 i.h := ⟨ht.1.trans hs'.1,hs'.2⟩
    exact p.small_low_after hp hq' hx' hy'
      ⟨(hm (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self hs'') hs'.1).le,(i.in_pair hs'').2.trans h'⟩
      hF he.symm hu hv)
  exact sub_pos.mpr (by simpa only [he,hi,one_mul] using hf)

theorem small_high_repels (hm : 1 < m) (hu : p.U ≤ 0) (hv : p.V ≤ 0) : 0 < g.exponent := by
  obtain ⟨h,h'⟩ := g.high_only hp hm hu
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have hs : (-1:ℝ)^2 = 1 := by norm_num
  have hq' := hQ.trans zero_lt_one
  have hm := i.decr (fun y hy => by rw [neg_one_mul,neg_pos]; exact p.A_middle ⟨h'.trans hy.1,hy.2⟩)
  have hf := i.dominates_after e hp hs (by rw [hi,g.ul]) (by rw [hi,g.dl]) (by
    intro t ht he
    have ht₁ : t ∈ Ioo 0 i.h := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
    have ht₂ : t ∈ Ioo 0 e.h := ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
    have hx := i.in_pair ht₁
    have hy := e.in_pair ht₂
    have hF := i.match_F e hs (Ioo_subset_Icc_self ht)
    have hx' : i.u t ∈ Ioo 1 p.K := ⟨h'.trans hx.1,hx.2⟩
    have hn := p.residues_ne hL (p.mean_equal hp hq' (zero_lt_one.trans hx'.1) (hx.2.trans hy.1)
      (p.A_middle hx').ne (p.A_high hp.1 hy.1).ne' hF he)
    constructor
    · simpa only [neg_one_mul,neg_lt_neg_iff] using p.small_high_switch hp hq hq' (c := -1)
        hx' hy.1 hF he (by simpa using hu) (by simpa using hv) (by simpa using hn)
    intro s hs'
    have hs'' : s ∈ Ioo 0 i.h := ⟨ht.1.trans hs'.1,hs'.2⟩
    exact p.small_high_after hp hq hQ hL hx' hy.1
      ⟨h'.trans (i.in_pair hs'').1,(hm (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self hs'') hs'.1).le⟩
      hF he hu hv)
  exact sub_pos.mpr (by simpa only [he,hi,neg_one_mul,neg_lt_neg_iff] using hf)

omit hq in
theorem small_below (hm : m < 1) : 0 < g.exponent := by
  obtain ⟨c,h⟩ := g.low_active hp.1 hm
  have hu := g.U_neg hp.1 hm (h.stop.trans_le h.top).le
  rcases le_or_gt p.V 0 with hv | hv
  · exact g.small_low_repels hp hQ hL (hm.trans hp.1) hu.le hv
  obtain ⟨y,hy,x,hx,hf,hd⟩ := h.force hp
  have hq' := hQ.trans zero_lt_one
  have hk : 0 < p.k := sub_pos.mpr hq'
  have hx' : x ∈ Ioo 0 1 := ⟨g.lp.trans hx.1,hx.2⟩
  have hy' : y ∈ Ioo 1 p.K := ⟨hy.1,hy.2.trans_le h.cap⟩
  have hg := p.mean_gap hp hq' hx'.1 (hx.2.trans hy.1) (p.A_low hp.1 hx.2).ne'
    (p.A_middle hy').ne hf.symm
  have h₁ := (p.pole_active hq' hx'.1 ⟨hx.2,hy.1⟩).trans
    (div_neg_of_neg_of_pos (neg_neg_of_pos hk) (sub_pos.mpr hy.1))
  have h₂ := (p.b_below_pos hq' zero_lt_one hp.1).trans ((p.poleLow hp hq' hx' hy').lower hp hq' hf.symm)
  have h₃ : 0 < p.L+p.U*p.poleMean 1 x y+p.V*p.poleMean p.K x y :=
    add_pos (add_pos hL (mul_pos_of_neg_of_neg hu h₁)) (mul_pos hv h₂)
  have hS : p.S x < p.S y := Real.rpow_lt_rpow hx'.1.le (hx.2.trans hy.1) hk
  linarith only [hg,mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hd),mul_pos (sub_pos.mpr hS) h₃]

/-- A terminal weak mark has the same strict multiplier sign for all returns. -/
theorem small_terminal (hm : m=1 ∨ m=p.K) :
    if 0 ≤ p.U ∧ 0 ≤ p.V then g.exponent < 0 else 0 < g.exponent := by
  split_ifs with h
  · exact g.small_positive_attracts hp hq hQ hL (hm.elim (fun h => h.trans_le hp.1.le) (fun h => h.le)) h.1 h.2
  rcases hm with h' | h'
  · have hx : p.U=0 := by rw [U,←h',g.R_mark,zero_div]
    exact g.small_low_repels hp hQ hL (h'.trans_lt hp.1) hx.le (lt_of_not_ge (fun hv => h ⟨hx.ge,hv⟩)).le
  have hx : p.V=0 := by rw [V,←h',g.R_mark,neg_zero,zero_div]
  exact g.small_high_repels hp hq hQ hL (hp.1.trans_eq h'.symm) (lt_of_not_ge (fun hu => h ⟨hu,hx.ge⟩)).le hx.le

include g

omit hq hL in
theorem small_lower_required (hm : m ∈ Ioo 1 p.K) (hv : p.V < 0) :
    0 < p.U ∧ 0 < p.PL.d := by
  have hq' := hQ.trans zero_lt_one
  have hk : 0 < p.k := sub_pos.mpr hq'
  obtain ⟨h,h'⟩ := g.low_only hp hm.2 hv.le
  have hu := g.U_pos hp.1 h.start.le hm.1
  obtain ⟨y,hy,x,hx,hf,hd⟩ := h.equal_force hp
  have hx' : x ∈ Ioo 0 1 := ⟨g.lp.trans hx.1,hx.2⟩
  have hy' : y ∈ Ioo 1 p.K := ⟨hy.1,hy.2.trans h'⟩
  have hg := p.mean_equal hp hq' hx'.1 (hx.2.trans hy.1) (p.A_low hp.1 hx.2).ne'
    (p.A_middle hy').ne hf.symm hd.symm
  have h₁ := (p.pole_active hq' hx'.1 ⟨hx.2,hy.1⟩).trans
    (div_neg_of_neg_of_pos (neg_neg_of_pos hk) (sub_pos.mpr hy.1))
  have h₂ := (p.poleLow hp hq' hx' hy').lower hp hq' hf.symm
  have he : 0 < p.L+p.V*p.b p.K 1 := by
    linarith only [hg,mul_neg_of_pos_of_neg hu h₁,mul_lt_mul_of_neg_left h₂ hv]
  exact ⟨hu,div_pos (mul_pos (zero_lt_one.trans hp.1) he) (sub_pos.mpr hp.1)⟩

omit hL in
theorem small_upper_required (hm : m ∈ Ioo 1 p.K) (hu : p.U < 0) :
    0 < p.V ∧ 0 < p.PH.d := by
  have hq' := hQ.trans zero_lt_one
  have hk : 0 < p.k := sub_pos.mpr hq'
  obtain ⟨h,h'⟩ := g.high_only hp hm.1 hu.le
  have hv := g.V_pos hp.1 hm.2 h.stop.le
  obtain ⟨x,hx,y,hy,hf,hd⟩ := h.equal_force hp
  have hx' : x ∈ Ioo 1 p.K := ⟨h'.trans hx.1,hx.2⟩
  have hg := p.mean_equal hp hq' (zero_lt_one.trans hx'.1) (hx.2.trans hy.1) (p.A_middle hx').ne
    (p.A_high hp.1 hy.1).ne' hf hd
  have h₁ := (p.pole_active hq' (zero_lt_one.trans hx'.1) ⟨hx.2,hy.1⟩).trans
    (div_neg_of_neg_of_pos (neg_neg_of_pos hk) (sub_pos.mpr hy.1))
  have h₂ := (p.poleHigh hp hq hx' hy.1).lower hp hq' hf
  have he : 0 < p.L+p.U*p.b 1 p.K := by
    linarith only [hg,mul_neg_of_pos_of_neg hv h₁,mul_lt_mul_of_neg_left h₂ hu]
  exact ⟨hv,div_pos he (sub_pos.mpr hp.1)⟩

end Graph

end FourCycles.DoubleParams
