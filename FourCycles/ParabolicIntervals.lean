module

public import FourCycles.ParabolicTests
public import FourCycles.ParabolicCell

@[expose] public section

/-!
# Bounded durations in the impulse estimate

For durations at most one a trial at one quarter of the
duration suffices. On [1,30] the interval estimates use
rational parameters and exact rational arithmetic.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set

noncomputable section

variable {u : Data} {l b s a Q B : ℝ}

theorem Good.short_impulse (h : Good u) (hl : large u) (ht : u.1 ≤ 1) :
    0 < X u+(k u-j u)/2 := by
  obtain ⟨a,ha,hr⟩ := Tests.test0 h.Tpos h.Tpos.le
  have hh := h.prescribed (Q := 3/4) hl hr (by rw [ha]; norm_num) (by norm_num)
    (.inl (by rw [ha]; norm_num))
  have hp := h.Tpos
  have he : W₀ u/P u ≤ 4/u.1 := by
    have hv := h.force_max (B := 1) (by norm_num) (by linarith only [hh])
    have hv₁ := div_le_self (show 0≤1/u.1+1+1/2 by positivity) (Dirichlet.hr h.1.1).le
    have hv₂ : 1/(E u*u.1) ≤ 1/u.1 := one_div_le_one_div_of_le hp
      (le_mul_of_one_le_left hp.le (Real.one_le_exp (by positivity)))
    calc
      _ ≤ 1/u.1+1+1/2+1/u.1 := hv.trans (add_le_add hv₁ hv₂)
      _ ≤ _ := by field_simp; linarith only [ht]
  have hs : u.1/4 ∈ Icc 0 u.1 := by constructor <;> linarith only [hp]
  have hc := (h.speed_cap hs he).trans hh
  have hd : 7/8≤decay (u.1/4) := by
    unfold decay
    linarith only [Real.add_one_le_exp (-(u.1/4/2)),ht]
  have hi : u.1/12 ≤ u.1/4*decay (u.1/4)-4/u.1*load (u.1/4) := by
    have hi := mul_le_mul_of_nonneg_left (load_bounds hs.1).2 (show 0≤4/u.1 by positivity)
    rw [show 4/u.1*((u.1/4)^2/2)=u.1/8 by field_simp; ring] at hi
    linarith only [mul_le_mul_of_nonneg_left hd hs.1,hi,hp]
  have hb := (mul_le_mul_of_nonneg_left hi h.Ppos.le).trans_lt hc
  have hy := mul_le_mul_of_nonneg_left h.Kshort h.Ppos.le
  have hj := mul_lt_mul_of_pos_right hb hp
  refine h.complete h.immediate ?_
  have hz : 1≤1/u.1 := (one_le_div hp).mpr ht
  nlinarith only [hy,hj,hz,ht]

theorem Cell.Pass.result (c : Cell.Pass l b s a Q B) (h : Good u) (hl : large u)
    (ht : l≤u.1) (hv : u.1≤b) (hr : Tests.Check u.1 a) :
    0<X u+(k u-j u)/2 := by
  obtain ⟨a,rfl,hr⟩ := hr
  exact c.apply h hl ht hv hr

namespace Intervals

local macro "check_interval" : tactic =>
  `(tactic|
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
      norm_num [Cell.speed,Cell.force,Cell.floor,Cell.imp,Cell.cost,Cell.inv,quot,
        Pade.top,Pade.bot,Pade.a,Pade.b])

theorem step0 : Cell.Pass 1 (17/10) (3/8) (5/12) (521/1000) (73/100) := by
  check_interval

theorem step1 : Cell.Pass (17/10) 2 (1/2) (1/3) (167/500) (29/50) := by
  check_interval

theorem step2 : Cell.Pass 2 (27/10) (5/8) (1/3) (167/500) (29/50) := by
  check_interval

theorem step3 : Cell.Pass (27/10) 3 (7/8) (2/7) (49/200) (1/2) := by
  check_interval

theorem step4 : Cell.Pass 3 (191/50) (7/8) (2/7) (49/200) (1/2) := by
  check_interval

theorem step5 : Cell.Pass (191/50) (24/5) (9/8) (1/4) (47/250) (11/25) := by
  check_interval

theorem step6 : Cell.Pass (24/5) (27/5) (5/4) (1/4) (47/250) (11/25) := by
  check_interval

theorem step7 : Cell.Pass (27/5) (31/5) (11/8) (2/9) (149/1000) (39/100) := by
  check_interval

theorem step8 : Cell.Pass (31/5) (37/5) (3/2) (3/14) (69/500) (19/50) := by
  check_interval

theorem step9 : Cell.Pass (37/5) (42/5) (13/8) (3/14) (129/1000) (9/25) := by
  check_interval

theorem step10 : Cell.Pass (42/5) (48/5) (7/4) (3/14) (23/200) (17/50) := by
  check_interval

theorem step11 : Cell.Pass (48/5) 12 (15/8) (1/5) (23/250) (31/100) := by
  check_interval

theorem step12 : Cell.Pass 12 15 (15/8) (3/16) (3/40) (7/25) := by
  check_interval

theorem step13 : Cell.Pass 15 19 2 (3/16) (9/125) (27/100) := by
  check_interval

theorem step14 : Cell.Pass 19 30 2 (7/40) (31/500) (1/4) := by
  check_interval

end Intervals

theorem Good.middle_impulse (h : Good u) (hl : large u) (ha : 1≤u.1) (hb : u.1≤30) :
    0<X u+(k u-j u)/2 := by
  have he := Tests.test0 h.Tpos h.Tpos.le
  rcases le_total u.1 (17/10) with ht|ha
  · exact Intervals.step0.result h hl ha ht he
  have he := Tests.test1 h.Tpos ha
  rcases le_total u.1 2 with ht|ha
  · exact Intervals.step1.result h hl ha ht he
  rcases le_total u.1 (27/10) with ht|ha
  · exact Intervals.step2.result h hl ha ht he
  have he := Tests.test2 h.Tpos ha
  rcases le_total u.1 3 with ht|ha
  · exact Intervals.step3.result h hl ha ht he
  rcases le_total u.1 (191/50) with ht|ha
  · exact Intervals.step4.result h hl ha ht he
  have he := Tests.test3 h.Tpos ha
  rcases le_total u.1 (24/5) with ht|ha
  · exact Intervals.step5.result h hl ha ht he
  rcases le_total u.1 (27/5) with ht|ha
  · exact Intervals.step6.result h hl ha ht he
  have he := Tests.test4 h.Tpos ha
  rcases le_total u.1 (31/5) with ht|ha
  · exact Intervals.step7.result h hl ha ht he
  have he := Tests.test5 h.Tpos ha
  rcases le_total u.1 (37/5) with ht|ha
  · exact Intervals.step8.result h hl ha ht he
  rcases le_total u.1 (42/5) with ht|ha
  · exact Intervals.step9.result h hl ha ht he
  rcases le_total u.1 (48/5) with ht|ha
  · exact Intervals.step10.result h hl ha ht he
  have he := Tests.test6 h.Tpos ha
  rcases le_total u.1 12 with ht|ha
  · exact Intervals.step11.result h hl ha ht he
  have he := Tests.test7 h.Tpos ha
  rcases le_total u.1 15 with ht|ha
  · exact Intervals.step12.result h hl ha ht he
  rcases le_total u.1 19 with ht|ha
  · exact Intervals.step13.result h hl ha ht he
  have he := Tests.test8 h.Tpos ha
  exact Intervals.step14.result h hl ha hb he

end
end FourCycles.Quarter.Parabolic.Dirichlet
