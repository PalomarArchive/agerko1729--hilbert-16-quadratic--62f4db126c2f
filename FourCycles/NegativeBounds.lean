module

public import FourCycles.NegativeSecants
public import FourCycles.HighReduction

@[expose] public section

/-! # Negative-index residue bounds (§10) -/

namespace FourCycles.Saddle
open Set Excursion
noncomputable section
variable {p : Params}

/-- If every meeting is strictly downwards, the single-switch test
gives strict repulsion. Only the right profile after the meeting
needs the bound 1/4. -/
theorem NegativeSink.repels (hp : NegativeSink p) (s : Flights p)
    (cross : ∀ l n, 0 < l → l < p.A → p.A < n → height p l = height p n →
      W p n = W p l → slope p n < slope p l) : s.i.duration < s.e.duration := by
  have u (t : ℝ) (ht : t ∈ Ioc 0 (min s.e.h s.i.h)) : t ∈ Ioc 0 s.e.h :=
    ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have v (t : ℝ) (ht : t ∈ Ioc 0 (min s.e.h s.i.h)) : t ∈ Ioc 0 s.i.h :=
    ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  have hc : Crossings s.e s.i := by
    refine ⟨fun t ht => (s.right_slope hp.regular hp.index ht).differentiableAt,
      fun t ht => (s.left_slope hp.regular hp.index ht).differentiableAt,?_⟩
    intro x hx he
    rw [(s.right_slope hp.regular hp.index (u x hx)).deriv,
      (s.left_slope hp.regular hp.index (v x hx)).deriv]
    obtain ⟨hl,hlA,h₁⟩ := s.left x (v x hx)
    obtain ⟨hAn,h₂⟩ := s.right x (u x hx)
    exact cross _ _ hl hlA hAn (h₁.trans h₂.symm) he
  apply hc.duration s.common
  intro x hx he y hy
  obtain ⟨hl,hlA,h₁⟩ := s.left x (v x ⟨hx.1,hx.2.le⟩)
  obtain ⟨hAn,h₂⟩ := s.right x (u x ⟨hx.1,hx.2.le⟩)
  have hy' : y ∈ Ioc 0 s.e.h := ⟨hx.1.trans hy.1,hy.2⟩
  obtain ⟨hAy,h₃⟩ := s.right y hy'
  have hg : s.n x < s.n y := ((height_mono p hp.regular).lt_iff_lt hAn.le hAy.le).mp
    (by rw [h₂,h₃]; exact hy.1)
  rw [(s.right_slope hp.regular hp.index hy').deriv]
  exact ((hp.fall hl hlA hAn (h₁.trans h₂.symm) he hg.le).trans (p.gamma_lt_quarter hp.regular.2.2.2)).le

theorem NegativeSink.witness (hp : NegativeSink p) {s : Flights p} (hs : s.e.duration ≤ s.i.duration) :
    ∃ l n, 0 < l ∧ l < p.A ∧ p.A < n ∧ height p l = height p n ∧
      W p n = W p l ∧ slope p l ≤ slope p n := by
  by_contra! hn
  exact hs.not_gt (hp.repels s hn)

theorem NegativeSink.bounds (hp : NegativeSink p) {s : Flights p} (hs : s.e.duration ≤ s.i.duration) :
    0 < p.θ ∧ 0 < p.β ∧ p.pStar < p.p ∧ (p.β+p.α)*p.f p.p < p.θ := by
  obtain ⟨l,n,hl,hlA,hAn,he,hm,h⟩ := hp.witness hs
  obtain ⟨ht,hb,hu,hv⟩ := hp.necessary hl hlA hAn he hm h
  have hh := secant_bounds hp.regular hp.k hl hlA hAn
  have hw := hv.trans_lt (hh.1.trans (hh.2.1.trans hh.2.2))
  refine ⟨ht,hb,hu,?_⟩
  linarith only [hp.secants hl hlA hAn he hm,mul_lt_mul_of_pos_left hw hp.sink,
    mul_le_mul_of_nonneg_left hv hb.le]

/-- In particular no change of coefficient at q = −1 is needed if
the opposite-root contradiction can be obtained by persistence. -/
theorem NegativeSink.short_index (hp : NegativeSink p) (h : p.four) : -(1/2) < p.q := by
  obtain ⟨s,hs⟩ := short_of_four p hp.regular h
  have hh := (hp.bounds hs).2.2.1
  have hu : p.p < 1 := (z_mem hp.regular.1).2
  unfold Params.pStar Params.k at hh
  linarith

def Mneg (p : Params) := p.k*p.θ*(1+p.A)^2/(p.k-p.q*p.A)

theorem NegativeSink.four_bounds (hp : NegativeSink p) (h : p.four) :
    0 < p.θ ∧ 0 < p.β ∧ 2*(2-p.q)*p.t < p.A ∧ p.β+p.α < Mneg p := by
  obtain ⟨s,hs⟩ := short_of_four p hp.regular h
  obtain ⟨ht,hb,hu,hv⟩ := hp.bounds hs
  have h₀ := hp.regular.1
  have h₁ := hp.k
  have h₂ : 0 < 1+2*p.q := by linarith [hp.short_index h]
  have h₃ : 0 < p.k-p.q*p.A := by linarith [mul_neg_of_neg_of_pos hp.neg h₀]
  have he : p.f p.p = (p.k-p.q*p.A)/(p.k*(1+p.A)^2) := by
    unfold Params.f Params.p
    field_simp
    unfold Params.k; ring
  refine ⟨ht,hb,?_,?_⟩
  · unfold Params.t
    rw [← div_eq_mul_inv,div_lt_iff₀ h₂]
    unfold Params.pStar Params.p Params.k at hu
    rw [lt_div_iff₀ (by positivity)] at hu
    linarith only [hu]
  rw [he,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hv
  rw [Mneg,lt_div_iff₀ h₃]
  linarith only [hv]

end
end FourCycles.Saddle
