module

public import FourCycles.SourcePeak

@[expose] public section

/-! # Finding a reversed smooth-slope pair before the last equality (§11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)

def flat (p : Params) (y : ℝ) := -p.γ*F p y+bulk p y

include s

theorem flat_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (flat p) (p.γ*heightD p y+S p y/y*(p.β*r p y-p.k*p.θ)) y := by
  have h : HasDerivAt (F p) (-heightD p y) y := by
    have hd := (height_derivative p s.h.reg hy).const_sub (F p p.A)
    rw [height_eq p s.h.index] at hd
    simpa only [sub_sub_cancel] using hd
  rw [←neg_mul_neg p.γ (heightD p y)]
  exact (h.const_mul (-p.γ)).add (bulk_deriv p hy)

theorem flat_slope {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    HasDerivAt (flat p) ((p.γ-p.β*s.Z (z y))*heightD p y) y := by
  refine (s.flat_deriv hy).congr_deriv ?_
  have hk := s.h.hk
  have hA := s.h.reg.1
  unfold Z WeakPower.Z heightD r
  rw [←s.level,s.z_sub hy]
  unfold Params.p z Params.f Shape.c
  field_simp
  unfold Params.k
  ring

theorem flat_decreases (hw : CubicWeak s.w) : StrictAntiOn (flat p) (Ioi p.A) := by
  have H := s.h.reg
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ ht => (s.flat_deriv (H.1.trans ht)).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro t ht
  change p.A < t at ht
  have h := H.1.trans ht
  have hu := s.Z_lower hw ⟨z_order H.1 ht,(z_mem h).2⟩
  have hl : p.γ-p.β*s.Z (z t) < 0 := by
    linarith only [s.N_eq,mul_pos s.h.hk s.h.C,mul_lt_mul_of_pos_left hu s.hβ]
  rw [(s.flat_slope h ht.ne').deriv]
  exact mul_neg_of_neg_of_pos hl (heightD_right p h ht)

theorem flat_sample (hw : CubicWeak s.w) {u v : ℝ} (d : Displaced p u v) :
    ∃ x ∈ Ioo u p.A, ∃ y ∈ Ioo p.A v, height p x = height p y ∧
      WeakPower.Z s.w (z y) < WeakPower.Z s.w (z x) ∧ z x < s.w.b := by
  have hp := s.h.reg
  have hv := hp.1.trans d.high
  have hforce := d.force
  rw [s.moving_pole d.low.1 d.low.2.ne,s.moving_pole hv d.high.ne'] at hforce
  have h₁ : flat p u < flat p v := by
    have hh : pole p u < 0 := div_neg_of_pos_of_neg (S_pos p d.low.1) (sub_neg.mpr d.low.2)
    have hh' : 0 < pole p v := div_pos (S_pos p hv) (sub_pos.mpr d.high)
    unfold flat
    linarith only [hforce,mul_nonneg_of_nonpos_of_nonpos s.α hh.le,mul_nonpos_of_nonpos_of_nonneg s.α hh'.le]
  let b := height p u
  have hb : 0 < b := height_pos p hp d.low.1 d.low.2.ne
  have hleft : left p b = u := left_inv p hp d.low.1 d.low.2.le
  have hl {t : ℝ} (h : t ∈ Ioc 0 b) := left_spec p hp d.low.1 d.low.2 h
  have hr {t : ℝ} (h : t ∈ Ioc 0 b) := right_spec p hp d.high ⟨h.1,h.2.trans d.height.le⟩
  let f := fun t => flat p (right p t)-flat p (left p t)
  let g := fun t => p.β*(s.Z (z (left p t))-s.Z (z (right p t)))
  have hzero : f 0 = 0 := by simp [f,left_zero p hp,right_zero p hp]
  have hend : 0 < f b := by
    unfold f
    rw [hleft,sub_pos]
    obtain ⟨hn,hv,_,_⟩ := hr (right_mem_Ioc.mpr hb)
    exact h₁.trans_le ((s.flat_decreases hw).antitoneOn hn d.high hv)
  have hc : ContinuousOn f (Icc 0 b) := by
    intro t ht
    have hlt : 0 < left p t := by
      rcases ht.1.eq_or_lt with rfl|h
      · rw [left_zero p hp];exact hp.1
      exact d.low.1.trans_le (hl ⟨h,ht.2⟩).1
    have hrt : 0 < right p t := by
      rcases ht.1.eq_or_lt with rfl|h
      · rw [right_zero p hp];exact hp.1
      exact hp.1.trans (hr ⟨h,ht.2⟩).1
    exact ((s.flat_deriv hrt).continuousAt.comp_continuousWithinAt
      ((right_cont p hp d.high).mono (Icc_subset_Icc_right d.height.le) t ht)).sub
      ((s.flat_deriv hlt).continuousAt.comp_continuousWithinAt (left_cont p hp d.low.1 d.low.2 t ht))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt f (g t) t := by
    obtain ⟨h₁,h₂,_,hl'⟩ := hl (Ioo_subset_Ioc_self ht)
    obtain ⟨h₃,_,_,hr'⟩ := hr (Ioo_subset_Ioc_self ht)
    have hx := d.low.1.trans_le h₁
    have hy := hp.1.trans h₃
    apply (((s.flat_slope hy h₃.ne').comp t hr').sub ((s.flat_slope hx h₂.ne).comp t hl')).congr_deriv
    rw [mul_assoc,mul_inv_cancel₀ (heightD_ne p hy h₃.ne'),mul_assoc,mul_inv_cancel₀ (heightD_ne p hx h₂.ne)]
    unfold g;ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hb hc hd
  obtain ⟨h₁,h₂,he₁,_⟩ := hl (Ioo_subset_Ioc_self ht)
  obtain ⟨h₃,h₄,he₂,_⟩ := hr (Ioo_subset_Ioc_self ht)
  have hx : u < left p t := h₁.lt_of_ne (fun h => ht.2.ne (he₁.symm.trans (congrArg (height p) h.symm)))
  have hy : right p t < v := h₄.lt_of_ne (fun h => (ht.2.trans d.height).ne (he₂.symm.trans (congrArg (height p) h)))
  have hg : 0 < g t := by rw [he,hzero,sub_zero,sub_zero];exact div_pos hend hb
  have hZ := sub_pos.mp (pos_of_mul_pos_right hg s.hβ.le)
  have hZ' := (mul_lt_mul_iff_right₀ (sub_pos.mpr s.one)).mp hZ
  refine ⟨_,⟨hx,h₂⟩,_,⟨h₃,hy⟩,he₁.trans he₂.symm,hZ',?_⟩
  have hp' := z_order hp.1 h₃
  have hh := (s.Z_pos (z_mem (hp.1.trans h₃)) (.inr ⟨hp',hw.low.trans hp'⟩)).trans hZ'
  have hh' := (lt_div_iff_of_neg (sub_neg.mpr (z_order (d.low.1.trans hx) h₂))).mp hh
  rw [zero_mul] at hh'
  exact sub_neg.mp (neg_of_mul_neg_right hh' (s.H_pos (z_mem (d.low.1.trans hx))).le)

end FourCycles.Saddle.CommonSource
