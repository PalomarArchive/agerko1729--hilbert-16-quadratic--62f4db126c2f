module

public import FourCycles.BelowBarrier

@[expose] public section

/-!
# A low zero-trace mark with positive corrected coefficient

At zero trace the section pole vanishes. In the range q≤2
the regular exterior slope is increasing and greater than γ.
The interior slope increases wherever it is at least γ.
A supporting-line comparison transfers these facts to the
width test at ordinate pairs of possibly unequal height.
-/

open Set
namespace FourCycles.DoubleParams.Below
noncomputable section
variable {p : DoubleParams}

structure Weak (p : DoubleParams) : Prop where
  hp : p.regular
  hq : 1 < p.q
  hL : 0 < p.L
  hu : p.U = 0
  hv : 0 < p.V
  hj : 0 < J p
  ht : δ p ≤ J p

theorem weak_setup (hp : p.regular) (hq : 1 < p.q) (hL : 0 < p.L) (hv : 0 ≤ p.V)
    (hQ : p.q ≤ 2) (g : Graph p 1) : Weak p := by
  have hu : p.U = 0 := by rw [U,g.R_mark,zero_div]
  obtain ⟨c,h⟩ : ∃ c, g.Low c := by
    rcases g.split hp.1 with h | h | ⟨c,h,_⟩
    · exact ⟨_,h⟩
    · exact (h.floor.not_gt g.mark.1).elim
    · exact ⟨_,h⟩
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
  have hip := zero_lt_one.trans hi.1
  have hep := g.lp.trans he.1
  have hk : p.k < 0 := sub_neg.mpr hq
  have hia := p.A_middle ⟨hi.1,hi.2.trans_le h.cap⟩
  have hea := p.A_low hp.1 he.2
  have hh : f p i ≤ f p e := by
    have h₁ := p.H_eq hp hip hia.ne
    have h₂ := p.H_eq hp hep hea.ne'
    rw [p.H_low,hu,zero_div,add_zero,hf] at h₁
    rw [p.H_low,hu,zero_div,add_zero] at h₂
    unfold f
    linarith only [h₁,h₂,hd]
  have hv' : 0 < p.V := by
    apply hv.lt_of_ne
    intro heq
    have h₁ : p.S i < p.S e := Real.rpow_lt_rpow_of_neg hep (he.2.trans hi.1) hk
    simp only [f,←heq,zero_div,add_zero] at hh
    exact hh.not_gt (mul_lt_mul_of_neg_right h₁ (div_neg_of_pos_of_neg hL hk))
  have ht : δ p < 0 := by
    unfold δ d
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hQ) (sub_pos.mpr hp.1).le]
  have hj : 0 < J p := lt_of_not_ge fun hj =>
    hh.not_gt (paired_order p hp hq hv' hj (by linarith) ⟨hep,he.2⟩ ⟨hi.1,hi.2.trans_le h.cap⟩ hf.symm)
  exact ⟨hp,hq,hL,hu,hv',hj,(ht.trans hj).le⟩

namespace Weak
variable (h : Weak p)
include h

theorem initial : p.PL.d < 0 := by
  have hd := (sub_pos.mpr h.hp.1)
  have hv := h.hv
  have he : p.PL.d*(p.K-1)^3 = -p.V*J p := by
    unfold PL b k J d
    dsimp
    rw [show 1-p.K = -(p.K-1) by ring]
    field_simp
    ring
  exact neg_of_mul_neg_left (he.symm ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos hv) h.hj) (pow_pos hd _).le

theorem slope {y : ℝ} (hy : y ≠ 1) (hK : y < p.K) : p.slope y = p.γ+a p*S₀ p (z p y) := by
  rw [slope_eq p h.hp h.hv.ne' hy hK,Ψ,Φ,h.hu,S₀]
  ring

theorem ap : 0 < a p := div_pos h.hv (pow_pos (sub_pos.mpr h.hp.1) _)
theorem exterior {y : ℝ} (hy : y ∈ Ioo 0 1) : p.γ < p.slope y := by
  have hK := hy.2.trans h.hp.1
  rw [h.slope hy.2.ne hK,S₀]
  have hz := z_low p h.hp.1 hy.2
  have hpos := z_pos p h.hp.1 ⟨hy.1,hK⟩
  have hu : J p ≤ J p/(1-z p y) := by
    apply (le_div_iff₀ (sub_pos.mpr hz)).mpr
    linarith only [mul_pos h.hj hpos]
  exact lt_add_of_pos_right _ (mul_pos h.ap (mul_pos (sq_pos_of_pos hpos) (by linarith only [hu,h.ht,hpos])))

theorem increasing {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < p.K)
    (hs : y < 1 ∨ 1 < x) (hb : p.γ ≤ p.slope x) : p.slope x < p.slope y := by
  have hx' := hxy.trans hy
  have h₁ := z_pos p h.hp.1 ⟨hx,hx'⟩
  have h₂ := z_inc p h.hp.1 hxy hy
  have hx₁ := hs.elim (fun hy => (hxy.trans hy).ne) (fun hx => hx.ne')
  have hy₁ := hs.elim (fun hy => hy.ne) (fun hx => (hx.trans hxy).ne')
  have hj : J p/(1-z p x) ≤ J p/(1-z p y) := by
    rcases hs with hs | hs
    · exact div_le_div_of_nonneg_left h.hj.le (sub_pos.mpr (z_low p h.hp.1 hs)) (sub_le_sub_left h₂.le _)
    rw [show 1-z p x = -(z p x-1) by ring,show 1-z p y = -(z p y-1) by ring,div_neg,div_neg,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left h.hj.le (sub_pos.mpr (z_middle p ⟨hs,hx'⟩)) (sub_le_sub_right h₂.le _)
  rw [h.slope hx₁ hx',S₀] at hb
  have hv : 0 ≤ z p x-δ p+J p/(1-z p x) := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos h.ap (sq_pos_of_pos h₁))
    linarith only [hb]
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁.le h₂.le 2) hv
  have hu := mul_lt_mul_of_pos_left (show z p x-δ p+J p/(1-z p x) < z p y-δ p+J p/(1-z p y) by
    linarith only [h₂,hj]) (sq_pos_of_pos (h₁.trans h₂))
  rw [h.slope hx₁ hx',h.slope hy₁ hy,S₀,S₀]
  linarith only [mul_lt_mul_of_pos_left (ht.trans_lt hu) h.ap]

theorem comparison {e i : ℝ} (he : e ∈ Ioo 0 1) (hi : i ∈ Ioo 1 p.K)
    (hf : p.F e ≤ p.F i) (hd : p.D e ≤ p.D i) :
    p.slope e < p.slope i ∧ ∀ t ∈ Ico i p.K, 0 < p.slope t := by
  have hh := h.exterior he
  have hp := (p.γ_pos (zero_lt_one.trans h.hq)).trans hh
  have hv : p.slope e < p.slope i := by
    by_contra! hn
    let g := fun u => f p u + (p.slope e-p.γ)*p.F u
    have hc : ContinuousOn g (Icc e i) := by
      intro y hy
      have hpos := he.1.trans_le hy.1
      have hK := (sub_pos.mpr (hy.2.trans_lt hi.2)).ne'
      exact (((p.S_deriv hpos).continuousAt.mul
        (continuousAt_const.add (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hK))).add
          (continuousAt_const.mul (p.F_deriv h.hp hpos).continuousAt)).continuousWithinAt
    have hg (y : ℝ) (hy : 0 < y) (hn : y ≠ 1) (hK : y < p.K) :
        HasDerivAt g ((p.slope e-p.slope y)*p.Fd y) y := by
      refine ((fd p h.hp h.hv.ne' hy hn hK).add ((p.F_deriv h.hp hy).const_mul _)).congr_deriv ?_
      rw [h.slope hn hK]; ring
    have ha : StrictAntiOn g (Icc e 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_right hi.1.le))
      rw [interior_Icc]
      intro y hy
      have hpos := he.1.trans hy.1
      have hK := hy.2.trans h.hp.1
      have hs := h.increasing he.1 hy.1 hK (.inl hy.2) hh.le
      rw [(hg y hpos hy.2.ne hK).deriv]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hs) ((p.Fd_sign h.hp hpos).1 (.inl hy.2))
    have hb : StrictAntiOn g (Icc 1 i) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left he.2.le))
      rw [interior_Icc]
      intro y hy
      have hpos := zero_lt_one.trans hy.1
      have hK := hy.2.trans hi.2
      have hs : p.slope y < p.slope e := by
        by_contra! hc
        exact hn.not_gt (hc.trans_lt (h.increasing hpos hy.2 hi.2 (.inr hy.1) (hh.le.trans hc)))
      rw [(hg y hpos hy.1.ne' hK).deriv]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hs) ((p.Fd_sign h.hp hpos).2 hy.1 hK)
    have ht := (hb ⟨le_rfl,hi.1.le⟩ ⟨hi.1.le,le_rfl⟩ hi.1).trans
      (ha ⟨le_rfl,he.2.le⟩ ⟨he.2.le,le_rfl⟩ he.2)
    have heq (y : ℝ) (hy : 0 < y) (hn : p.A y ≠ 0) : g y = p.D y + p.slope e*p.F y := by
      have hg := p.H_eq h.hp hy hn
      rw [p.H_low,h.hu,zero_div,add_zero] at hg
      unfold g f
      linarith only [hg]
    rw [heq _ (zero_lt_one.trans hi.1) (p.A_middle hi).ne,heq _ he.1 (p.A_low h.hp.1 he.2).ne'] at ht
    exact ht.not_ge (add_le_add hd (mul_le_mul_of_nonneg_left hf hp.le))
  refine ⟨hv,fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with he | hl
  · rw [←he]; exact hp.trans hv
  exact (hp.trans hv).trans (h.increasing (zero_lt_one.trans hi.1) hl ht.2 (.inr hi.1) (hh.trans hv).le)

theorem B_pos {y : ℝ} (hy : 0 < y) (ha : p.A y ≠ 0) (hb : p.H y < 0) : 0 < p.B y := by
  rw [p.B_eq h.hp ha,h.hu,zero_div,zero_add]
  exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg (sub_neg.mpr h.hq) hb)
    (mul_nonneg hy.le (div_nonneg h.hv.le (sq_nonneg _)))

theorem high {g : Graph p 1} {x : ℝ} (u : g.High x) : g.τ g.h < g.τ x := by
  have he (z : ℝ) (hz : p.K < z) : p.H z < 0 := by
    unfold H
    rw [h.hu,zero_div,sub_zero]
    exact sub_neg.mpr ((div_neg_of_pos_of_neg h.hL (sub_neg.mpr h.hq)).trans
      (div_pos h.hv (sub_pos.mpr hz)))
  have hs (z : ℝ) (hz : p.K < z) : p.slope z < p.γ := by
    have hy := zero_lt_one.trans (h.hp.1.trans hz)
    have ha := p.A_high h.hp.1 hz
    exact sub_lt_self _ (mul_pos (div_pos (sq_pos_of_pos hy) ha) (h.B_pos hy ha.ne' (he z hz)))
  refine u.attracts_of_contacts h.hp (fun z hz => (hs z hz.1).trans (p.gamma_lt h.hp)) ?_
  intro z hz t ht hf hd
  have h₁ := u.floor.trans_lt ht.1
  have hy := zero_lt_one.trans h₁
  have hpos := zero_lt_one.trans (h.hp.1.trans hz.1)
  have ha := p.A_middle ⟨h₁,ht.2⟩
  have hb : p.H t < 0 := by
    apply neg_of_mul_neg_right _ (p.S_pos hy).le
    rw [p.H_eq h.hp hy ha.ne,← hf,← hd,← p.H_eq h.hp hpos (p.A_high h.hp.1 hz.1).ne']
    exact mul_neg_of_pos_of_neg (p.S_pos hpos) (he z hz.1)
  exact (hs z hz.1).trans (p.slope_gt hy (mul_neg_of_neg_of_pos ha (h.B_pos hy ha.ne hb)))

end Weak
end
end FourCycles.DoubleParams.Below
