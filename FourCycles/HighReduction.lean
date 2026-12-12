module

public import FourCycles.SinkRegion
public import FourCycles.SinkExclusion
public import FourCycles.RootMarks

@[expose] public section

/-! # The remaining indefinite sink case of Lemma 10.9 -/

namespace FourCycles
open Set Filter
open scoped Topology
noncomputable section
variable {p : Params}

theorem Params.upper_of_four (hf : p.four) : p.field.upperFour := by
  obtain ⟨m,hm,hs,h⟩ := hf
  exact ⟨m,hm,hs.2.ne,h.trans (encard_mono fun _ hu => hu.1)⟩

theorem Params.alpha_of_four (hp : p.saddleRange) (hf : p.four) : 0 < p.α := by
  obtain ⟨m,hm,hs,h⟩ := hf
  have hu : 4 ≤ (p.field.hyperbolicNest m).encard := h.trans (encard_mono fun _ hu => hu.1)
  rcases Params.sign_of_upper_mark hp hm (Perko.Chart.strong_mark hu) with h₁ | h₁ | h₁
  · exact h₁.2
  · exact (hs.2.ne h₁.1).elim
  exact (hs.2.not_ge h₁.1.le).elim

theorem saddle_sink (hp : p.indefinite) (hf : p.four) : Saddle.SinkRange p :=
  ⟨hp.1,hp.2.2.1,sub_pos.mpr hp.2.2.2,
    Params.alpha_of_four (p.saddleRange_of_cases (.inl hp)) hf,Saddle.theta_pos p hp,
    Params.indefinite_four_beta hp (Params.upper_of_four hf)⟩

def Params.shiftQ (p : Params) (q : ℝ) : Params := { p with q := q }

theorem increase_index (hp : p.indefinite) (hf : p.four) :
    ∃ v : Params, v.indefinite ∧ p.q < v.q ∧ v.four := by
  have hq := hp.2.2.1
  have hc : ContinuousAt (fun t => Flow.coefficients (p.shiftQ t).field) p.q := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,Params.shiftQ,Params.field] <;> fun_prop (disch := positivity)
  have hv := Retention.normal_four (p := p.shiftQ) (x := p.q) (by simpa [Params.shiftQ] using hf) hc
  obtain ⟨t,ht,hu,hh⟩ := ((frequently_gt_nhds p.q).and_eventually
    ((eventually_lt_nhds hp.2.2.2).and hv)).exists
  exact ⟨p.shiftQ t,⟨hp.1,hp.2.1,hq.trans ht,hu⟩,ht,hh⟩

theorem avoid_high_exception (hp : p.indefinite) (hf : p.four) :
    ∃ v : Params, v.indefinite ∧ v.q = p.q ∧ v.nonexceptional ∧ v.four := by
  by_cases h : p.nonexceptional
  · exact ⟨p,hp,rfl,h,hf⟩
  have he : p.C = p.q/(1-2*p.q)^2 := not_not.mp h
  have hc : ContinuousAt (fun t => Flow.coefficients (p.shiftC t).field) p.C := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,Params.shiftC,Params.field] <;> fun_prop
  have hv := Retention.normal_four (p := p.shiftC) (x := p.C) (by simpa [Params.shiftC] using hf) hc
  obtain ⟨t,ht,hh⟩ := ((frequently_gt_nhds p.C).and_eventually hv).exists
  exact ⟨p.shiftC t,⟨hp.1,hp.2.1.trans ht,hp.2.2⟩,rfl,(he ▸ ht).ne',hh⟩

/-- The two oblique cases of §10.5. -/
def HighSinkExclusion : Prop :=
  ∀ p : Params, p.indefinite → p.nonexceptional → 1/3 < p.q → p.q < 1/2 →
    2 < p.A → 0 < p.α → p.θ < p.β → ¬ p.four

theorem sink_of_high (high : HighSinkExclusion) (hp : p.indefinite) (hf : p.four) :
    p.admissible := by
  have h := saddle_sink hp hf
  apply indefinite_low hp h.β h.α hf
  by_contra! hn
  obtain ⟨v,hv,hq,hv'⟩ := increase_index hp hf
  obtain ⟨w,hw,he,hne,hw'⟩ := avoid_high_exception hv hv'
  have hgt := (hn.trans_lt hq).trans_eq he.symm
  have hr := saddle_sink hw hw'
  obtain ⟨s,hs⟩ := Saddle.short_of_four w hr.regular hw'
  obtain ⟨hq',ha⟩ := hr.high hgt hs
  exact high w hw hne hgt hq' ha hr.α hr.β hw'

/-- Four-cycle consequence of Lemma 10.9 for a normalized indefinite sink. -/
theorem indefinite_sink (hp : p.indefinite) (hf : p.four) : p.admissible :=
  sink_of_high (fun _ h he hq hq' hA hα hβ =>
    Oblique.high_sink_no_four h he hq.le hq' hA hα hβ) hp hf

end
end FourCycles
