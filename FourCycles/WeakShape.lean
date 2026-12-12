module

public import FourCycles.WeakEqual

@[expose] public section

/-! # Shape of the folded profiles at any regular cubic weak-focus orbit -/

namespace FourCycles.Saddle
open Set
noncomputable section
variable {p : Params}

structure CubicWeak (w : Shape p) : Prop where
  c : 1 < w.c
  peak : 2*w.c < 3*w.b
  low : w.b < p.p
  level : p.f w.b * p.β = p.θ

theorem CubicWeak.star {w : Shape p} (h : CubicWeak w) : p.pStar < p.p := by
  have hh := h.peak
  unfold Shape.c at hh
  unfold Params.pStar
  linarith [h.low]

theorem cubic_weak (h : LimitBounds p) (hz : p.α = 0) (hr : p.f p.p < p.θ / p.β)
    (s : Flights p) : ∃ w : Shape p, CubicWeak w := by
  have hA : 0 < p.A := by linarith [h.A]
  have hk : 0 < p.k := by linarith [p.k_gt h.angular.2.1]
  have hp := Params.range_of_angular h.angular hA
  have hθ := h.angular.2.2.2
  have hβ := hθ.trans h.β_gt
  obtain ⟨w,hc,he⟩ := Shape.exists_level hk (div_pos hθ hβ) ((div_lt_one hβ).mpr h.β_gt)
  have hw := (eq_div_iff hβ.ne').mp he
  have hlo : w.b < p.p := by
    by_contra! hn
    have hf : p.f w.b ≤ p.f p.p := by
      unfold Params.f
      exact div_le_div_of_nonneg_right
        (mul_le_mul (sub_le_sub_left hn 1) (sub_le_sub_left hn _) (sub_nonneg.mpr w.kin)
          (sub_nonneg.mpr (hn.trans w.one.le))) hk.le
    rw [he] at hf
    exact hr.not_ge hf
  refine ⟨w,hc,?_,hlo,hw⟩
  by_contra! hn
  obtain ⟨x,hx,hxeq⟩ := s.common.equal_force
  obtain ⟨hl,hlA,h₁⟩ := s.left x ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hAn,h₂⟩ := s.right x ⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩
  have he' := h₁.trans h₂.symm
  have hs := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
  have hv := force_difference p hp (by linarith [h.angular.1]) hk hl hlA hAn he'
  change W p _ = W p _ at hxeq
  rw [hxeq,sub_self,hz,zero_mul,add_zero] at hv
  have hh := (mul_eq_zero.mp hv.symm).resolve_left hs.ne'
  have hD : D p (s.l x) (s.n x) = p.f w.b := by
    apply mul_right_cancel₀ hβ.ne'
    linarith only [hh,hw]
  have hu : w.U (s.l x) = w.U (s.n x) := by
    unfold Shape.U
    change 0 < S p (s.n x) - S p (s.l x) at hs
    linarith only [(div_eq_iff hs.ne').mp hD]
  obtain ⟨u,hpartner⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) hu
  have ht := w.small hp u hc hn hlo.le
  rw [Shape.Δ,hpartner,he',sub_self] at ht
  exact lt_irrefl _ ht

end
end FourCycles.Saddle
