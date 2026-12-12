module

public import FourCycles.ParabolicIntervals

@[expose] public section

/-!
# The impulse for arbitrarily long durations

Past elapsed time eight the height decays enough to
give a positive lower bound on the conjugated Jacobi
potential. Convexity propagates a weaker logarithmic
derivative bound to the initial segment. The resulting
exponential envelope is integrable on the half-line.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set

noncomputable section

variable {u : Data} {s B R : ℝ}

namespace Good
variable (h : Good u)
include h

theorem slow (hl : large u) (ht : 30≤u.1) : deficit u < 1/16 ∧ P u < 7/5*deficit u := by
  obtain ⟨a,he,hr⟩ := Tests.test8 h.Tpos (by linarith only [ht])
  have hc : Cell.Criterion 30 2 a.k (1/16) (1/4) := by
    rw [he]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [Cell.speed,Cell.force,Cell.floor,Pade.bot,Pade.top,Pade.a,Pade.b]
  have hp := (hc.cap h hl ht hr).1
  have hv := Cell.speed_lt h hl hc.pos ht hc.above (hp.le.trans hc.square) hc.tick hc.near hc.short
  have hz : 5/7 ≤ Cell.speed 30 (1/4) 2 := by
    norm_num [Cell.speed,Cell.force,Cell.floor,Pade.bot,Pade.top,Pade.a,Pade.b]
  exact ⟨hp,by linarith only [hv,mul_le_mul_of_nonneg_left hz h.Ppos.le]⟩

theorem tail_q (hq : 1/25≤deficit u) (hr : deficit u≤1/16) (hp : P u≤7/5*deficit u)
    (hs : s ∈ Icc 8 u.1) : 9/400 ≤ 1/4-point (s,u) := by
  have hv : s ∈ Icc 0 u.1 := ⟨by linarith only [hs.1],hs.2⟩
  have he : 7 ≤ Real.exp (s/4) := calc
    7 ≤ Pade.bot 2 := by norm_num [Pade.bot,Pade.a]
    _ ≤ Real.exp 2 := Pade.lower (by norm_num)
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hs.1])
  have hd := (mul_le_mul_of_nonneg_left he (h.nonny hv)).trans (h.dip hv hr)
  unfold y at hd
  unfold deficit at hq hp
  linarith only [hq,hp,hd]

theorem tail_rate (hs : s ∈ Icc 0 u.1)
    (hq : ∀ x ∈ Ioo s u.1, B^2≤1/4-point (x,u)) :
    turnD (eval l u) (eval ld u) s+B*turn (eval l u) s ≤ 0 := by
  let a := turn (eval l u)
  let v := turnD (eval l u) (eval ld u)
  let c := fun s => Real.exp (-B*s)*(v s+B*a s)
  have hd (x : ℝ) (hx : x ∈ Icc s u.1) : HasDerivAt c
      (Real.exp (-B*x)*((1/4-point (x,u)-B^2)*a x)) x := by
    have ha : x ∈ Icc 0 u.1 := ⟨hs.1.trans hx.1,hx.2⟩
    convert! (((hasDerivAt_id' x).const_mul (-B)).exp).mul
      ((h.left.second x ha).add ((h.left.first x ha).const_mul B)) using 1
    simp only [a,Pi.add_apply,show turn 0 x = 0 by simp [turn]]
    ring
  have hh := gain_le (a := c) hs.2 (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => ⟨_,hd x (Ioo_subset_Icc_self hx),mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (sub_nonneg.mpr (hq _ hx)) (mul_pos (Real.exp_pos _) (h.left_pos ⟨hs.1.trans hx.1.le,hx.2⟩)).le)⟩)
  have he : c u.1≤0 := by
    have hv := h.down ⟨h.Tpos.le,le_rfl⟩
    simp only [c,a,v,turn,turnD,eval,h.left1,mul_zero,add_zero,zero_div] at hv ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hv.le)
  exact nonpos_of_mul_nonpos_right (hh.trans he) (Real.exp_pos _)

theorem uniform_rate (ht : 8≤u.1) (hq : ∀ x ∈ Icc 8 u.1, 9/400≤1/4-point (x,u))
    (hs : s ∈ Icc 0 u.1) : ld (s,u)+17/30*l (s,u)≤0 := by
  let a := turn (eval l u)
  let v := turnD (eval l u) (eval ld u)
  have hi (x : ℝ) (hx : x ∈ Icc 8 u.1) : v x+3/20*a x≤0 :=
    h.tail_rate ⟨by linarith only [hx.1],hx.2⟩ (fun y hy => by
      have hz := hq y ⟨hx.1.trans hy.1.le,hy.2.le⟩
      linarith only [hz])
  have hv : v s<0 := mul_neg_of_pos_of_neg (Real.exp_pos _) (h.down hs)
  have he : v s+1/15*a s≤0 := by
    rcases le_total 8 s with hh|hh
    · linarith only [hi s ⟨hh,hs.2⟩,hv]
    have hc : (8:ℝ) ∈ Icc 0 u.1 := ⟨by norm_num,ht⟩
    have hb : (8-s)*v s ≤ a 8-a s := (h.lc.bound hs hc hh).1
    have hd : v s≤v 8 := h.lc.up hs hc hh
    nlinarith only [hb,hd,hi 8 ⟨le_rfl,ht⟩,hv,mul_nonpos_of_nonneg_of_nonpos hs.1 hv.le]
  unfold a v turn turnD eval at he
  apply nonpos_of_mul_nonpos_right _ (Real.exp_pos (s/2))
  nlinarith only [he]

theorem l_exp (hc : ∀ s ∈ Icc 0 u.1, ld (s,u)+B*l (s,u)≤0) (hs : s ∈ Icc 0 u.1) :
    l (s,u) ≤ Real.exp (-(B*s)) := by
  let a := fun x : ℝ => Real.exp (B*x)*l (x,u)
  have hd (x : ℝ) (hx : x ∈ Icc 0 s) :
      HasDerivAt a (Real.exp (B*x)*(ld (x,u)+B*l (x,u))) x := by
    convert! (((hasDerivAt_id' x).const_mul B).exp).mul
      (h.yes ⟨hx.1,hx.2.trans hs.2⟩).lx using 1
    ring
  have hh := gain_le (a := -a) hs.1
    (fun x hx => (hd x hx).neg.continuousAt.continuousWithinAt)
    (fun x hx => ⟨_,(hd x (Ioo_subset_Icc_self hx)).neg,neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hc _ ⟨hx.1.le,hx.2.le.trans hs.2⟩))⟩)
  simp only [Pi.neg_apply,neg_le_neg_iff,a,h.left0,mul_zero,Real.exp_zero,mul_one] at hh
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hh

theorem Kexp (hb : 0<B) (hc : ∀ s ∈ Icc 0 u.1, ld (s,u)+B*l (s,u)≤0) : K u < 1/B^2 := by
  let a := fun s : ℝ => -(B*s+1)*Real.exp (-(B*s))/B^2
  have hd (s : ℝ) : HasDerivAt a (s*Real.exp (-(B*s))) s := by
    have ho := (hasDerivAt_id' s).const_mul B
    convert! (((ho.add_const 1).neg.mul ho.neg.exp).div_const (B^2)) using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hi := compare_le (a := eval Ks u) (c := a) h.Tpos.le
    (fun x hx => (h.Krate hx).differentiableAt) (fun x _ => (hd x).differentiableAt)
    (fun x hx => by
      have hv := Ioo_subset_Icc_self hx
      rw [(h.Krate hv).deriv,(hd _).deriv]
      have hs := (h.green_le hx).trans (mul_le_of_le_one_right hx.1.le
        (sub_le_self _ (div_pos hx.1 h.Tpos).le))
      exact mul_le_mul hs (h.l_exp hc hv) (h.pair hx).1.le hx.1.le)
  have hh : a 0= -(1/B^2) := by simp [a,neg_div]
  have hp : a u.1<0 := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (add_pos (mul_pos hb h.Tpos) zero_lt_one)) (Real.exp_pos _))
    (sq_pos_of_pos hb)
  rw [hh] at hi
  exact hi.trans_lt (by linarith only [hp])

theorem endpoint (ht : 30≤u.1) (hc : R≤c₀ u) :
    101/200*R+99/400 ≤ c₀ u+(k u-j u)/2 := by
  have he := h.finverse (by linarith only [ht])
  have hv : 1/f u≤1/10 := he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [ht]))
  have hh : 99/100 ≤ 1-1/f u^2 := by
    rw [←one_div_pow]
    nlinarith only [hv,one_div_pos.mpr (zero_lt_one.trans (hf h.1))]
  have hb := h.cost hc (by norm_num) hh (one_div_pos.mpr h.rpos).le
  linarith only [hb]

theorem long_impulse (hl : large u) (ht : 30≤u.1) : 0<X u+(k u-j u)/2 := by
  obtain ⟨ha,hb⟩ := h.slow hl ht
  rcases le_total (deficit u) (1/25) with he|he
  · have hi := h.Kexp (B := 1/2) (by norm_num) (fun x hx => by linarith only [h.down hx])
    have hp := mul_lt_mul_of_pos_left hi h.Ppos
    refine h.complete (h.endpoint ht ((one_div_pos.mpr h.Tpos).le.trans h.cmin)) ?_
    linarith only [hp,hb,he]
  have hi (x : ℝ) (hx : x ∈ Icc 0 u.1) :=
    h.uniform_rate (by linarith only [ht]) (fun _ hy => h.tail_q he ha.le hb.le hy) hx
  have hc : 1/15≤c₀ u := by
    have hv := hi 0 ⟨le_rfl,h.Tpos.le⟩
    rw [h.left0] at hv
    unfold c₀
    linarith only [hv]
  have hk := mul_lt_mul_of_pos_left (h.Kexp (by norm_num) hi) h.Ppos
  refine h.complete (h.endpoint ht hc) ?_
  linarith only [hk,ha,hb]

end Good

/-- The Green estimate for every regular sub-quarter convex quadratic. -/
theorem impulse : Impulse := by
  intro u h hl
  rcases le_total u.1 1 with ha|ha
  · exact h.short_impulse hl ha
  rcases le_total u.1 30 with hb|hb
  · exact h.middle_impulse hl ha hb
  exact h.long_impulse hl hb

theorem comparison : Models.Comparison := of_impulse impulse

end
end FourCycles.Quarter.Parabolic.Dirichlet
