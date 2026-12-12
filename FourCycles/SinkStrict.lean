module

public import FourCycles.SinkCrossing
public import FourCycles.CoefficientLimits
public import FourCycles.AfterCrossing

@[expose] public section

/-! # Strict inequalities at nonrepelling sink matches (§§5 and 10.5) -/

namespace FourCycles.Saddle
open Set Excursion
noncomputable section
variable {p : Params}

/-- If every meeting is strictly downwards, the single-switch test
gives strict repulsion. Only the right profile after the meeting
needs the bound 1/4. -/
theorem SinkRange.repels (hp : SinkRange p) (s : Flights p)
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
  obtain ⟨w,_,hw⟩ := hp.shape
  have hm := hp.beyond hl hlA hAn (h₁.trans h₂.symm) he w hw
  have hg : s.n x < s.n y := ((height_mono p hp.regular).lt_iff_lt hAn.le hAy.le).mp
    (by rw [h₂,h₃]; exact hy.1)
  rw [(s.right_slope hp.regular hp.index hy').deriv]
  exact ((hp.fall w hw hAy (hm.trans hg)).trans (p.gamma_lt_quarter hp.regular.2.2.2)).le

theorem SinkRange.witness (hp : SinkRange p) {s : Flights p} (hs : s.e.duration ≤ s.i.duration) :
    ∃ l n, 0 < l ∧ l < p.A ∧ p.A < n ∧ height p l = height p n ∧
      W p n = W p l ∧ slope p l ≤ slope p n := by
  by_contra! hn
  exact hs.not_gt (hp.repels s hn)

theorem SinkRange.strict (hp : SinkRange p) {s : Flights p} (hs : s.e.duration ≤ s.i.duration)
    (hq : p.q < 1/3) : p.strict := by
  obtain ⟨l,n,hl,hlA,hAn,he,hm,h⟩ := hp.witness hs
  refine ⟨hp.α,hp.β,?_⟩
  by_contra! hn
  have hfail : p.p ≤ p.pStar ∨ p.θ/p.β ≤ p.f p.p := by
    rcases le_or_gt p.p p.pStar with h₁ | h₁
    · exact .inl h₁
    exact .inr (hn h₁)
  exact h.not_gt (hp.slope_down hl hlA hAn he hm (p.k_gt hq) hfail)

end
end FourCycles.Saddle

namespace FourCycles

/-- Last conclusion of Lemma 5.5; the multiplier condition is
in the duration units of the two normalized excursions. -/
theorem LimitBounds.admissible {p : Params} (h : LimitBounds p) (ha : 0 < p.α)
    {s : Saddle.Flights p} (hs : s.e.duration ≤ s.i.duration) : p.admissible := by
  have hA : 0 < p.A := by linarith [h.A]
  have hr : Saddle.SinkRange p :=
    ⟨hA,h.angular.1,by linarith [p.k_gt h.angular.2.1],ha,h.angular.2.2.2,h.β_gt⟩
  exact ⟨hA,h.angular,hr.strict hs h.angular.2.1⟩

theorem indefinite_low {p : Params} (hp : p.indefinite) (hb : p.θ < p.β)
    (ha : 0 < p.α) (hf : p.four) (hq : p.q < 1/3) : p.admissible := by
  have ht := Saddle.theta_pos p hp
  have hr : Saddle.SinkRange p := ⟨hp.1,hp.2.2.1,sub_pos.mpr hp.2.2.2,ha,ht,hb⟩
  obtain ⟨s,hs⟩ := Saddle.short_of_four p hr.regular hf
  exact ⟨hp.1,⟨hp.2.2.1,hq,hp.2.1.ne',ht⟩,hr.strict hs hq⟩

end FourCycles
