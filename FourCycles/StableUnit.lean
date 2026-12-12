module

public import FourCycles.StableEndpoint
public import FourCycles.SourceLimit

@[expose] public section

/-! # Terminal joined profile with vanishing quadratic coefficient

When the small radius is at most the regular index, the joined
profile at θ = 0 has only expanding matches. This is the unit
endpoint b = k in the paired secant comparison.
-/

open Set
noncomputable section
namespace FourCycles.Saddle
namespace Shape
variable {p : Params} (w : Shape p)

theorem unit_increases {n t : ℝ} (hb : w.b = p.k) (hk : p.k < 2/3)
    (s : w.peak.Pair n) (ht : t ∈ Ioo w.peak.b n) : w.ratio t < w.ratio n := by
  obtain ⟨u,hu,h⟩ := w.slope s ht.1.le ht.2
  have a := s.shrink ⟨ht.1.trans hu.1,hu.2.le⟩
  obtain ⟨h₁,h₂,_⟩ := w.positions a
  have hd : 0 < w.dif u := by
    rw [w.unit_dif hb a]
    exact mul_pos (by linarith) (add_pos (one_div_pos.mpr (sub_pos.mpr h₁)) (one_div_pos.mpr (sub_pos.mpr h₂)))
  rw [←sub_pos,←h]
  exact mul_pos (mul_pos hd (w.factor_pos a)) (sub_pos.mpr ht.2)

theorem unit_drop (hp : p.saddleRange) {n : ℝ} (s : w.peak.Pair n)
    (hc : w.b = p.k) (hk : p.k < 2/3) (hl : p.p ≤ w.b) (heq : w.Δ n = 0) : w.δ n < 0 := by
  obtain ⟨t,ht,he⟩ := w.mean hp s
  have r := s.shrink ⟨ht.1,ht.2.le⟩
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp (he.trans heq)).resolve_right
    (mul_pos (w.rate_pos hp r) (sub_pos.mpr s.right)).ne')
  obtain ⟨h₁,h₂,_⟩ := w.positions r
  have hr : 1 ≤ w.X t := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₂.le))
  have hn := w.B_pos.trans ht.1
  have hp₀ : 0 < w.ratio t := div_pos (w.H_pos hn) (w.H_pos r.left.1)
  have hy := pos_of_mul_pos_right ((zero_lt_one.trans_le hr).trans_eq he') hp₀.le
  have hR := w.unit_increases hc hk s ht
  have hf : w.X n ≤ w.X t := by
    unfold X
    gcongr
    exact (z_order hn ht.2).le
  have hb : w.X (w.peak.partner t) ≤ w.X (w.peak.partner n) := by
    rw [w.X_left,w.X_left]
    gcongr
    exact (z_order s.left.1 (s.left_lt ht)).le
  exact sub_neg.mpr ((hf.trans_eq he').trans_lt (mul_lt_mul hR hb hy (hp₀.trans hR).le))

theorem unit_slopes (hp : p.saddleRange) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A)
    (hAn : p.A < n) (he : height p l = height p n) (hu : w.U l = w.U n)
    (hc : w.b = p.k) (hk : p.k < 2/3) (hb : p.p ≤ w.b) :
    w.UD n / heightD p n < w.UD l / heightD p l := by
  obtain ⟨s,h⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) hu
  have hv := w.unit_drop hp s hc hk hb (by rw [Δ,h,he,sub_self])
  have hn := hp.1.trans hAn
  have hh := w.Δd hp s
  have hm := (height_derivative p hp hn).sub ((height_derivative p hp s.left.1).comp n s.dpartner)
  have hdiff : w.rate n * w.δ n =
      heightD p n - heightD p l * (w.UD n / w.UD l) := by
    rw [← h]
    exact hh.unique hm
  have hr : 0 < w.UD l := w.peak.rises l (h ▸ s.left)
  have h₁ := heightD_left p hl hlA
  have h₂ := heightD_right p hn hAn
  have hd : heightD p n * w.UD l < heightD p l * w.UD n := by
    apply (lt_div_iff₀ hr).mp
    rw [mul_div_assoc,← sub_neg,← hdiff]
    exact mul_neg_of_pos_of_neg (w.rate_pos hp s) hv
  rw [div_lt_iff₀ h₂,div_mul_eq_mul_div,lt_div_iff_of_neg h₁]
  linarith only [hd]
end Shape

theorem unit_duration {p : Params} (hH : p.saddleRange) (hk : 0 < p.k)
    (hlow : p.k < 2/3) (ha : p.α = 0) (hz : p.θ = 0)
    (hb : 0 < p.β) (s : Flights p) : s.i.duration < s.e.duration := by
  have hq' : p.q ≠ -1 := by unfold Params.k at hlow;linarith
  let w : Shape p := ⟨p.k,hk,by linarith,le_rfl⟩
  have hw : p.f w.b = 0 := by simp [w,Params.f]
  have hw' : p.f w.b * p.β = p.θ := by rw [hw,hz,zero_mul]
  have key {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
      (he : height p l = height p n) (hh : W p n = W p l) :
      w.B < n ∧ slope p n < slope p l := by
    have h := force_difference p hH hq' hk hl hlA hAn he
    have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
    rw [hh,sub_self,ha,zero_mul,add_zero,hz,neg_zero,zero_add] at h
    have heq := (mul_eq_zero.mp h.symm).resolve_left hs.ne'
    have hd : D p l n = 0 := (mul_eq_zero.mp heq).resolve_left hb.ne'
    have hU : w.U l = w.U n := by
      unfold Shape.U
      rw [hw,zero_mul,zero_mul,sub_zero,sub_zero]
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hd).resolve_right hs.ne')).symm
    obtain ⟨v,hv⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) hU
    refine ⟨v.right,?_⟩
    have hp : p.p ≤ p.k := by
      by_contra! hn
      obtain ⟨t,ht,hy⟩ := w.mean hH v
      have r := v.shrink ⟨ht.1,ht.2.le⟩
      obtain ⟨a,ha',hh⟩ := w.unit_ratio rfl r
      have hg : 1 < w.ratio t := by rw [hh];nlinarith
      obtain ⟨h₁,h₂,_⟩ := w.positions r
      have h₃ : w.b ≤ p.p := hn.le
      have hi : w.X t ≤ 1 := add_le_of_nonpos_right
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₃) (sub_nonneg.mpr h₂.le))
      have hj : 1 ≤ w.X (w.peak.partner t) := le_add_of_nonneg_right
        (div_nonneg_of_nonpos (sub_nonpos.mpr h₃) (sub_nonpos.mpr h₁.le))
      have hf : w.δ t < 0 := sub_neg.mpr (hi.trans_lt (hg.trans_le
        (le_mul_of_one_le_right (by linarith) hj)))
      rw [Shape.Δ,hv,he,sub_self] at hy
      exact (mul_neg_of_neg_of_pos hf (mul_pos (w.rate_pos hH r) (sub_pos.mpr v.right))).ne hy
    have hd := w.unit_slopes hH hl hlA hAn he hU rfl hlow hp
    unfold slope
    rw [SinkRange.regularD_eq w hw' (hH.1.trans hAn),SinkRange.regularD_eq w hw' hl,
      ha,zero_mul,zero_mul,add_zero,add_zero,mul_div_assoc,mul_div_assoc]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hd hb) _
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
end
