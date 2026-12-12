module

public import FourCycles.SourceBack
public import FourCycles.NegativeSecants

@[expose] public section

/-! # Source secants and the small-ratio weak limit (§§10.4 and 11.3–11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle
variable {p : Params}

structure LowIndex (p : Params) : Prop where
  reg : p.saddleRange
  lo : -(1/2) < p.q
  hi : p.q < 1/3
  C : 0 < p.C
  θ : 0 < p.θ

namespace LowIndex
variable (h : LowIndex p)
include h

theorem hk : 0 < p.k := by unfold Params.k;linarith [h.hi]
theorem index : p.q ≠ -1 := by linarith [h.lo]
theorem gamma (hq : p.q < 0) : p.γ < 0 := by
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (by linarith [h.lo]))
    (sq_pos_of_ne_zero (inv_ne_zero h.reg.2.2.2))

theorem residues (ha : p.α ≤ 0) (hm : matched p) : p.θ < p.β ∧ -p.α < p.β := by
  obtain ⟨l,n,hl,hlA,hAn,he,hw⟩ := hm.1
  have hd := force_difference p h.reg h.index h.hk hl hlA hAn he
  rw [hw,sub_self] at hd
  have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) h.hk)
  have hg := (mul_eq_zero.mp hd.symm).resolve_left hs.ne'
  have hb := secant_bounds h.reg h.hk hl hlA hAn
  have hT := (one_div_pos.mpr (sub_pos.mpr hAn)).trans hb.2.2
  have hu : D p l n < 1 := hb.1.trans ((div_lt_one (by linarith)).mpr (by linarith))
  have hp : 0 < p.β*D p l n := by
    linarith only [hg,h.θ,mul_nonpos_of_nonpos_of_nonneg ha hT.le]
  have hv : 0 < p.β := by
    rcases lt_or_gt_of_ne h.reg.2.2.1 with hq | hq
    · have hd : 0 < D p l n := div_pos (sub_pos.mpr (One.J_mono p hq hl (hlA.trans hAn))) hs
      exact pos_of_mul_pos_left hp hd.le
    have hi : p.indefinite := ⟨h.reg.1,h.C,hq,by linarith [h.hi]⟩
    exact h.θ.trans (source_test p hi ha hm).1
  constructor
  · linarith only [hg,mul_nonpos_of_nonpos_of_nonneg ha hT.le,mul_lt_mul_of_pos_left hu hv]
  apply (mul_lt_mul_iff_left₀ hT).mp
  linarith only [hg,h.θ,mul_lt_mul_of_pos_left (hb.1.trans (hb.2.1.trans hb.2.2)) hv]

end LowIndex

structure CommonSource (p : Params) where
  h : LowIndex p
  α : p.α ≤ 0
  β : p.θ < p.β
  sum : -p.α < p.β
  w : Shape p
  c : 1 < w.c
  eqn : p.f w.b = p.θ/p.β

theorem LowIndex.source (h : LowIndex p) (ha : p.α ≤ 0) (hm : matched p) :
    Nonempty (CommonSource p) := by
  obtain ⟨hb,hs⟩ := h.residues ha hm
  have hb' := h.θ.trans hb
  obtain ⟨w,hc,he⟩ := Shape.exists_level h.hk (div_pos h.θ hb') ((div_lt_one hb').mpr hb)
  exact ⟨⟨h,ha,hb,hs,w,hc,he⟩⟩

namespace CommonSource
variable (s : CommonSource p)
include s

theorem hβ : 0 < p.β := s.h.θ.trans s.β
theorem pos : 0 < p.p := (z_mem s.h.reg.1).1
theorem one : p.p < 1 := (z_mem s.h.reg.1).2
theorem level : p.β*p.f s.w.b = p.θ := by rw [s.eqn,mul_div_cancel₀ _ s.hβ.ne']

theorem peak_above (hm : matched p) (hsig : p.p ≤ p.pStar ∨ s.w.b ≤ p.pStar) :
    p.p < s.w.b := by
  obtain ⟨l,n,hl,hlA,hAn,hh,hw⟩ := hm.1
  have hln := hlA.trans hAn
  have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le hln s.h.hk)
  have hg := force_difference p s.h.reg s.h.index s.h.hk hl hlA hAn hh
  rw [hw,sub_self] at hg
  have hg' := (mul_eq_zero.mp hg.symm).resolve_left hs.ne'
  have hu := secant_bounds s.h.reg s.h.hk hl hlA hAn
  have hT := (one_div_pos.mpr (sub_pos.mpr hAn)).trans hu.2.2
  have hd : p.θ/p.β ≤ D p l n := by
    rw [div_le_iff₀ s.hβ]
    linarith only [hg',mul_nonpos_of_nonpos_of_nonneg s.α hT.le]
  have hd' : D p l n < 1 := hu.1.trans ((div_lt_one (by linarith)).mpr (by linarith))
  obtain ⟨v,hv,he'⟩ := Shape.exists_level s.h.hk ((div_pos s.h.θ s.hβ).trans_le hd) hd'
  have hvw : v.b ≤ s.w.b := by
    by_contra! h
    have hf : p.f v.b < p.f s.w.b := by
      unfold Params.f
      rw [div_lt_div_iff_of_pos_right s.h.hk]
      linarith only [mul_pos (sub_pos.mpr h) (show 0 < 1+p.k-v.b-s.w.b by linarith [v.kin,s.w.one])]
    rw [he',s.eqn] at hf
    exact hf.not_ge hd
  have hU : v.U l = v.U n := by
    unfold Shape.U
    rw [he']
    have h := div_mul_cancel₀ (J p n-J p l) hs.ne'
    change D p l n*(S p n-S p l) = _ at h
    linarith only [h]
  by_contra! hn
  have hb : v.b ≤ p.pStar := hsig.elim (fun h => (hvw.trans hn).trans h) (fun h => hvw.trans h)
  have hσ : 3*v.b ≤ 2*v.c := by unfold Params.pStar at hb;unfold Shape.c;linarith
  obtain ⟨a,hp'⟩ := v.peak.pair_of_eq hl hln hU
  have hf := v.small s.h.reg a hv hσ (hvw.trans hn)
  rw [Shape.Δ,hp',hh,sub_self] at hf
  exact lt_irrefl _ hf

end CommonSource

theorem LowIndex.weak_repels (h : LowIndex p) (ha : p.α = 0)
    (hlim : p.p ≤ p.pStar ∨ p.θ/p.β < p.f p.p)
    (s : Flights p) : s.i.duration < s.e.duration := by
  have hk := h.hk
  have hH := h.reg
  have hq' := h.index
  have ht := h.θ
  have hb' := (h.residues ha.le s.matched).1
  have hb := ht.trans hb'
  obtain ⟨w,hc,hw⟩ := Shape.exists_level hk (div_pos ht hb) ((div_lt_one hb).mpr hb')
  have hw' := (eq_div_iff hb.ne').mp hw
  have key {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
      (he : height p l = height p n) (hh : W p n = W p l) :
      w.B < n ∧ slope p n < slope p l := by
    have h := force_difference p hH hq' hk hl hlA hAn he
    have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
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
    have ht' := D_drop hH hk hl hlA hAn he hD (hlim.elim Or.inr (fun h => Or.inl (by rwa [hd,hw])))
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
    rw [SinkRange.regularD_eq w hw' (hH.1.trans hAy),ha,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg hb (w.peak.falls _ (hm.trans hg))
  exact (add_lt_of_neg_right _ (div_neg_of_neg_of_pos hh (heightD_right p (hH.1.trans hAy) hAy))).le.trans
    (p.gamma_lt_quarter hH.2.2.2).le

end FourCycles.Saddle
