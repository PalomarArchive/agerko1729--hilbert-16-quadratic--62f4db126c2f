module

public import FourCycles.SinkStrict

@[expose] public section

/-! # Strict repulsion at a regular match on the cubic-zero locus

This is the equality case of the regular zero-trace test. At equal
heights and equal potential, Rolle gives an earlier ratio of one.
The two slopes are then strictly ordered.
-/

namespace FourCycles.Saddle
open Set Excursion
noncomputable section
variable {p : Params}

namespace Shape
variable (w : Shape p)

theorem dif_after_zero {n t : ℝ} (hc : 1 < w.c) (s : w.peak.Pair n) (ht : t ∈ Ioo w.peak.b n)
    (hh : w.dif t = 0) : 0 < w.dif n := by
  rcases le_or_gt (3*w.b) (2*w.c) with hb | hb
  · exact w.dif_pos hc hb s
  have u := s.shrink ⟨ht.1,ht.2.le⟩
  obtain ⟨al,au,ar⟩ := w.positions s
  obtain ⟨bl,bu,br⟩ := w.positions u
  have hl := z_order s.left.1 (s.left_lt ht)
  have hr := z_order (w.B_pos.trans ht.1) ht.2
  have h₁ := w.ρ_anti hb hl (.inl bl)
  have h₂ := w.ρ_anti hb hr (.inr bu)
  have hs : 0 < w.ρ (z n) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  unfold dif at hh ⊢
  rw [sub_eq_zero,w.ν_eq,w.ν_eq] at hh
  rw [sub_pos,w.ν_eq,w.ν_eq]
  have hleft : 0 < w.ρ (z (w.peak.partner t)) := pos_of_mul_pos_left
    ((mul_pos (hs.trans h₂) (w.κ_pos br)).trans_eq hh.symm) (w.κ_pos (bl.trans w.P_gt)).le
  exact (mul_lt_mul h₂ (w.κ_strict hc hr ar).le (w.κ_pos ar) (hs.trans h₂).le).trans
    (hh.symm.trans_lt (mul_lt_mul h₁ (w.κ_strict hc hl (bl.trans w.P_gt)).le
      (w.κ_pos (bl.trans w.P_gt)) (hleft.trans h₁).le))

theorem ratio_after_one {n t : ℝ} (hc : 1 < w.c) (s : w.peak.Pair n)
    (ht : t ∈ Ioo w.peak.b n) (hr : w.ratio t = 1) : 1 < w.ratio n := by
  obtain ⟨x,hx,he⟩ := w.slope (s.shrink ⟨ht.1,ht.2.le⟩) le_rfl ht.1
  rw [w.ratio_b,hr,sub_self,mul_assoc] at he
  have hx₀ := w.factor_pos (s.shrink ⟨hx.1,(hx.2.trans ht.2).le⟩)
  have hx' := (mul_eq_zero.mp he).resolve_right (mul_pos hx₀ (sub_pos.mpr ht.1)).ne'
  obtain ⟨u,hu,h⟩ := w.slope s ht.1.le ht.2
  have r := s.shrink ⟨ht.1.trans hu.1,hu.2.le⟩
  have hd := w.dif_after_zero hc r ⟨hx.1,hx.2.trans hu.1⟩ hx'
  rw [hr] at h
  exact sub_pos.mp ((mul_pos (mul_pos hd (w.factor_pos r)) (sub_pos.mpr ht.2)).trans_eq h)

theorem equal_peak_H (hp : p.saddleRange) (hc : 1 < w.c) (hb : w.b = p.p)
    {l n : ℝ} (hl : 0 < l) (hln : l < n) (he : height p l = height p n)
    (hu : w.U l = w.U n) : w.H l < w.H n := by
  obtain ⟨s,hs⟩ := w.peak.pair_of_eq hl hln hu
  have hh : w.Δ n = 0 := by rw [Δ,hs,he,sub_self]
  obtain ⟨t,ht,h⟩ := w.mean hp s
  have hd := w.rate_pos hp (s.shrink ⟨ht.1,ht.2.le⟩)
  have hn := (mul_eq_zero.mp (h.trans hh)).resolve_right (mul_pos hd (sub_pos.mpr s.right)).ne'
  have hratio : w.ratio t = 1 := by
    simp [δ,X,hb] at hn
    linarith only [hn]
  have hR := w.ratio_after_one hc s ht hratio
  rw [ratio,hs,lt_div_iff₀ (w.H_pos hl),one_mul] at hR
  exact hR

theorem equal_peak_slope (hp : p.saddleRange) (hb : w.b = p.p) (hα : p.α = 0)
    (hβ : p.f w.b * p.β = p.θ) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    Saddle.slope p y = p.γ - p.β*w.H y/(1+p.A) := by
  have he : z y ≠ w.b := by
    rw [hb]
    rcases lt_or_gt_of_ne hne with h|h
    · exact (z_order hy h).ne
    · exact (z_order hp.1 h).ne'
  have hn := heightD_ne p hy hne
  have hr := w.speed hp hy he
  simp [X,hb,rate] at hr
  have hH := (w.H_pos hy).ne'
  have hA : 1+p.A ≠ 0 := by linarith [hp.1]
  rw [Saddle.slope,SinkRange.regularD_eq w hβ hy,hα,zero_mul,add_zero]
  field_simp
  field_simp at hr
  linear_combination p.β * hr

end Shape

theorem weak_equal_repels (hp : p.saddleRange) (hq : p.q ≠ -1) (hk : 0 < p.k)
    (hα : p.α = 0) (hβ : 0 < p.β) (hθ : 0 < p.θ) (hrel : p.θ/p.β = p.f p.p)
    (s : Flights p) : s.i.duration < s.e.duration := by
  have hm : 0 < p.p ∧ p.p < 1 := z_mem hp.1
  have hpk : p.p < p.k := by
    have ht := (div_pos hθ hβ).trans_eq hrel
    unfold Params.f at ht
    exact sub_pos.mp (pos_of_mul_pos_right ((div_pos_iff_of_pos_right hk).mp ht)
      (sub_nonneg.mpr hm.2.le))
  let w : Shape p := ⟨p.p,hm.1,hm.2,hpk.le⟩
  have hc : 1 < w.c := by unfold Shape.c; change 1 < 1+p.k-p.p; linarith
  have hw : p.f w.b*p.β = p.θ := (eq_div_iff hβ.ne').mp hrel.symm
  have hd {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) := w.equal_peak_slope hp rfl hα hw hy hne
  have hA : 0 < 1+p.A := by linarith [hp.1]
  have cross {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
      (he : height p l = height p n) (hm : W p n = W p l) : slope p n < slope p l := by
    have hs := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
    change 0 < S p n - S p l at hs
    have hv := force_difference p hp hq hk hl hlA hAn he
    rw [hm,sub_self,hα,zero_mul,add_zero] at hv
    have hh := (mul_eq_zero.mp hv.symm).resolve_left hs.ne'
    have hD : D p l n = p.f w.b := by
      apply mul_right_cancel₀ hβ.ne'
      linarith only [hh,hw]
    have hu : w.U l = w.U n := by
      unfold Shape.U
      linarith only [(div_eq_iff hs.ne').mp hD]
    rw [hd (hp.1.trans hAn) hAn.ne',hd hl hlA.ne]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (w.equal_peak_H hp hc rfl hl (hlA.trans hAn) he hu) hβ) hA) _
  have c : Crossings s.e s.i := by
    refine ⟨fun t ht => (s.right_slope hp hq ht).differentiableAt,
      fun t ht => (s.left_slope hp hq ht).differentiableAt,?_⟩
    intro x hx he
    have hx₁ : x ∈ Ioc 0 s.i.h := ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
    have hx₂ : x ∈ Ioc 0 s.e.h := ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
    rw [(s.right_slope hp hq hx₂).deriv,(s.left_slope hp hq hx₁).deriv]
    obtain ⟨hl,hlA,h₁⟩ := s.left x hx₁
    obtain ⟨hAn,h₂⟩ := s.right x hx₂
    exact cross hl hlA hAn (h₁.trans h₂.symm) he
  apply c.duration s.common
  intro x hx _ y hy
  have hy' : y ∈ Ioc 0 s.e.h := ⟨hx.1.trans hy.1,hy.2⟩
  have hh := (s.right y hy').1
  rw [(s.right_slope hp hq hy').deriv,hd (hp.1.trans hh) hh.ne']
  exact ((sub_lt_self _ (div_pos (mul_pos hβ (w.H_pos (hp.1.trans hh))) hA)).trans
    (p.gamma_lt_quarter hp.2.2.2)).le

end
end FourCycles.Saddle
