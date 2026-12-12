module

public import FourCycles.SourceReturn

@[expose] public section

/-! # The terminal weak mark of an indefinite high-index source rotation -/

noncomputable section
open Set
namespace FourCycles.Saddle
variable {p : Params}

theorem weak_high_repels (hp : p.indefinite) (hq : 1/3 ≤ p.q)
    (ha : p.α = 0) (s : Flights p) : s.i.duration < s.e.duration := by
  have hk := k_pos p hp
  have hH := p.saddleRange_of_cases (.inl hp)
  have hq' : p.q ≠ -1 := by linarith
  have ht := theta_pos p hp
  have hb' := (source_test p hp ha.le s.matched).1
  have hb := ht.trans hb'
  obtain ⟨w,hc,hw⟩ := Shape.exists_level hk (div_pos ht hb) ((div_lt_one hb).mpr hb')
  have hw' := (eq_div_iff hb.ne').mp hw
  have key {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
      (he : height p l = height p n) (hh : W p n = W p l) :
      w.B < n ∧ slope p n < slope p l := by
    have h := gap p hp hl hlA hAn he
    have hs := sub_pos.mpr (S_mono p hp hl (hlA.trans hAn))
    rw [hh,sub_self,ha,zero_mul,add_zero] at h
    have heq := (mul_eq_zero.mp h.symm).resolve_left hs.ne'
    have hd : D p l n = p.f w.b := by
      rw [hw,eq_div_iff hb.ne']
      linarith only [heq]
    have hU : w.U l = w.U n := by
      unfold Shape.U
      rw [←hd]
      have h₁ := div_mul_cancel₀ (J p n-J p l) hs.ne'
      change D p l n*(S p n-S p l) = _ at h₁
      linarith only [h₁]
    obtain ⟨v,hv⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) hU
    refine ⟨v.right,?_⟩
    have hD : 0 < D p l n := by rw [hd,hw];exact div_pos ht hb
    have ht' := D_high hH hk hl hlA hAn he hD (by unfold Params.k;linarith)
    have hv' : slope p n-slope p l=p.β*test p (Jd p) l n (D p l n) := by
      unfold slope regularD test
      rw [ha,hd,←hw']
      ring
    exact sub_neg.mp (hv' ▸ mul_neg_of_pos_of_neg hb ht')
  have u (t : ℝ) (ht : t ∈ Ioc 0 (min s.e.h s.i.h)) : t ∈ Ioc 0 s.e.h :=
    ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have v (t : ℝ) (ht : t ∈ Ioc 0 (min s.e.h s.i.h)) : t ∈ Ioc 0 s.i.h :=
    ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  have hc : Excursion.Crossings s.e s.i := by
    refine ⟨fun t ht => (s.right_slope hH hq' ht).differentiableAt,
      fun t ht => (s.left_slope hH hq' ht).differentiableAt,?_⟩
    intro x hx he
    rw [(s.right_slope hH hq' (u x hx)).deriv,
      (s.left_slope hH hq' (v x hx)).deriv]
    obtain ⟨hl,hlA,h₁⟩ := s.left x (v x hx)
    obtain ⟨hAn,h₂⟩ := s.right x (u x hx)
    exact (key hl hlA hAn (h₁.trans h₂.symm) he).2
  apply hc.duration s.common
  intro x hx he y hy
  obtain ⟨hl,hlA,h₁⟩ := s.left x (v x ⟨hx.1,hx.2.le⟩)
  obtain ⟨hAn,h₂⟩ := s.right x (u x ⟨hx.1,hx.2.le⟩)
  have hy' : y ∈ Ioc 0 s.e.h := ⟨hx.1.trans hy.1,hy.2⟩
  obtain ⟨hAy,h₃⟩ := s.right y hy'
  have hm := (key hl hlA hAn (h₁.trans h₂.symm) he).1
  have hg : s.n x < s.n y := ((height_mono p hH).lt_iff_lt hAn.le hAy.le).mp
    (by rw [h₂,h₃];exact hy.1)
  rw [(s.right_slope hH hq' hy').deriv]
  have hh : regularD p (s.n y) < 0 := by
    rw [SinkRange.regularD_eq w hw' (hp.1.trans hAy),ha,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg hb (w.peak.falls _ (hm.trans hg))
  exact (add_lt_of_neg_right _ (div_neg_of_neg_of_pos hh (heightD_right p (hp.1.trans hAy) hAy))).le.trans
    (p.gamma_lt_quarter hH.2.2.2).le

end FourCycles.Saddle
