module

public import FourCycles.Duration
public import FourCycles.WeakSwitch

@[expose] public section

/-!
# Comparison from accumulated work, Lemma 7.6

The primitive is assumed continuous through the singular initial
section. Its derivative is needed only at positive heights. For
the initial comparison we use two scalar barriers, first on the
return kinetic energy difference and then on the sum of the two
energy differences. The resulting total speed and reciprocal speed
inequalities avoid a matrix integral equation.
-/

namespace FourCycles.Excursion.Flight
open Set
noncomputable section
variable {W V : ℝ → ℝ} {v : Flight W} {w : Flight V}

theorem separated_speed (v : Flight W) {x : ℝ} (hx : x ∈ Ioo 0 v.h) :
    v.n.speed x < v.p.speed x := by
  have h := v.loss_pos ⟨hx.1.le,hx.2⟩
  unfold loss at h
  nlinarith only [v.p.pos x hx,v.n.pos x hx,h]

private theorem width_time {a b c d : ℝ} (hb : 0 < b) (hba : b < a) (hbd : b < d) (hdc : d < c)
    (hs : a^2+b^2 < c^2+d^2) : a+b < c+d ∧ 1/c+1/d < 1/a+1/b := by
  have ha := hb.trans hba
  have hd := hb.trans hbd
  have hc := hd.trans hdc
  have hw : a+b < c+d := by
    have h : 0 < (c+d-a-b)*(c+a) := by
      linarith only [hs, mul_pos (sub_pos.mpr hbd) (sub_pos.mpr (add_lt_add hdc hba))]
    linarith only [pos_of_mul_pos_left h (add_pos hc ha).le]
  refine ⟨hw,?_⟩
  have h : 0 < (c-a)*b*d+(d-b)*a*c := by
    have h₁ := mul_pos (sub_pos.mpr hw) (mul_pos hb hd)
    have h₂ := mul_pos (sub_pos.mpr hbd) (sub_pos.mpr ((mul_lt_mul_of_pos_right hba hd).trans
      (mul_lt_mul_of_pos_left hdc ha)))
    linarith only [h₁,h₂]
  apply sub_pos.mp
  rw [show 1/a+1/b-(1/c+1/d) = ((c-a)*b*d+(d-b)*a*c)/(a*b*c*d) by field_simp; ring]
  positivity

/-- Work order up to a common height d. -/
structure Work (v : Flight W) (w : Flight V) (d : ℝ) where
  left : d ≤ v.h
  right : d ≤ w.h
  primitive : ℝ → ℝ
  cont : ContinuousOn primitive (Icc 0 d)
  start : primitive 0 = 0
  positive : ∀ t ∈ Ioo 0 d, 0 < primitive t
  rate : ∀ t ∈ Ioo 0 d, HasDerivAt primitive (W t - V t) t

namespace Work
variable {d : ℝ} (a : Work v w d)

private def N (v : Flight W) (w : Flight V) (x : ℝ) :=
  w.n.speed x^2/2-v.n.speed x^2/2

private def P (v : Flight W) (w : Flight V) (x : ℝ) :=
  w.p.speed x^2/2-v.p.speed x^2/2

include a

private theorem vmem {x : ℝ} (hx : x ∈ Ioo 0 d) : x ∈ Ioo 0 v.h := ⟨hx.1,hx.2.trans_le a.left⟩
private theorem wmem {x : ℝ} (hx : x ∈ Ioo 0 d) : x ∈ Ioo 0 w.h := ⟨hx.1,hx.2.trans_le a.right⟩

private theorem n_cont : ContinuousOn (N v w) (Icc 0 d) :=
  (((w.n.cont.pow 2).div_const 2).mono (Icc_subset_Icc_right a.right)).sub
    (((v.n.cont.pow 2).div_const 2).mono (Icc_subset_Icc_right a.left))

private theorem p_cont : ContinuousOn (P v w) (Icc 0 d) :=
  (((w.p.cont.pow 2).div_const 2).mono (Icc_subset_Icc_right a.right)).sub
    (((v.p.cont.pow 2).div_const 2).mono (Icc_subset_Icc_right a.left))

private theorem n_diff {x : ℝ} (hx : x ∈ Ioo 0 d) :
    HasDerivAt (N v w - a.primitive) (w.n.speed x-v.n.speed x) x := by
  convert! ((w.n.energy x (a.wmem hx)).sub (v.n.energy x (a.vmem hx))).sub (a.rate _ hx) using 1
  ring

private theorem p_diff {x : ℝ} (hx : x ∈ Ioo 0 d) :
    HasDerivAt (P v w - a.primitive) (v.p.speed x-w.p.speed x) x := by
  convert! ((w.p.energy x (a.wmem hx)).sub (v.p.energy x (a.vmem hx))).sub (a.rate _ hx) using 1
  ring

private theorem return_gap (hm : v.Match w) {x : ℝ} (hx : x ∈ Ioo 0 d) :
    a.primitive x < N v w x := by
  let f := fun t => Real.exp (-2*v.n.clock t) * (N v w t-a.primitive t)
  have h : 0 < f x := by
    have hc : ContinuousOn f (Icc 0 d) :=
      ((continuousOn_const.mul (v.n.ctime.mono (Icc_subset_Icc_right a.left))).rexp).mul
        (a.n_cont.sub a.cont)
    apply positive_after hc (by simp [f,N,hm.2,a.start]) _ x hx
    intro t ht hneg
    have hv := v.n.pos t (a.vmem ht)
    have hw := w.n.pos t (a.wmem ht)
    have he := Real.exp_pos (-2*v.n.clock t)
    have hu := nonpos_of_mul_nonpos_right hneg he
    have hh : 0 < w.n.speed t-v.n.speed t-(2/v.n.speed t)*(N v w t-a.primitive t) := by
      rcases lt_or_ge (v.n.speed t) (w.n.speed t) with h | h
      · linarith only [h,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2/v.n.speed t by positivity) hu]
      have hb := a.positive t ht
      unfold N
      field_simp
      linarith only [hb,mul_nonneg hw.le (sub_nonneg.mpr h)]
    have hd := (((v.n.time t (a.vmem ht)).const_mul (-2)).exp).mul (a.n_diff ht)
    change HasDerivAt f _ t at hd
    rw [hd.deriv]
    simp only [Pi.sub_apply, div_eq_mul_inv] at hh ⊢
    linarith only [mul_pos he hh]
  exact sub_pos.mp (pos_of_mul_pos_right h (Real.exp_pos _).le)

theorem return_speed (hm : v.Match w) {x : ℝ} (hx : x ∈ Ioo 0 d) :
    v.n.speed x < w.n.speed x := by
  have h := (a.positive x hx).trans (a.return_gap hm hx)
  unfold N at h
  nlinarith only [v.n.pos x (a.vmem hx),w.n.pos x (a.wmem hx),h]

theorem orders (hm : v.Match w) {x : ℝ} (hx : x ∈ Ioo 0 d) :
    v.p.speed x+v.n.speed x < w.p.speed x+w.n.speed x ∧
    1/w.p.speed x+1/w.n.speed x < 1/v.p.speed x+1/v.n.speed x := by
  let f := (N v w-a.primitive)+(P v w-a.primitive)
  have h : 0 < f x := by
    have hc : ContinuousOn f (Icc 0 d) := (a.n_cont.sub a.cont).add (a.p_cont.sub a.cont)
    apply positive_after hc (by simp [f,N,P,hm.1,hm.2,a.start]) _ x hx
    intro t ht hneg
    have hn := a.return_gap hm ht
    have hh : P v w t < N v w t := by
      change N v w t - a.primitive t + (P v w t - a.primitive t) ≤ 0 at hneg
      linarith only [hneg,hn]
    have hp := (a.n_diff ht).add (a.p_diff ht)
    change HasDerivAt f _ t at hp
    rw [hp.deriv]
    have hd := a.return_speed hm ht
    have hv := v.separated_speed (a.vmem ht)
    have hw := w.separated_speed (a.wmem ht)
    apply pos_of_mul_pos_left _ (add_pos (w.p.pos t (a.wmem ht)) (v.p.pos t (a.vmem ht))).le
    unfold P N at hh
    linarith only [hh, mul_pos (sub_pos.mpr hd) (sub_pos.mpr (add_lt_add hw hv))]
  apply width_time (v.n.pos x (a.vmem hx)) (v.separated_speed (a.vmem hx))
    (a.return_speed hm hx) (w.separated_speed (a.wmem hx))
  change 0 < N v w x - a.primitive x + (P v w x - a.primitive x) at h
  unfold N P at h
  linarith only [h,a.positive x hx]

theorem initial_loss (hm : v.Match w) (hd : 0 < d) : 0 < v.loss d - w.loss d := by
  have hc := (v.loss_cont.mono (Icc_subset_Icc_right a.left)).sub
    (w.loss_cont.mono (Icc_subset_Icc_right a.right))
  have h := rises hd hc (by
    intro t ht
    change 0 < deriv (v.loss - w.loss) t
    rw [((v.loss_deriv (a.vmem ht)).sub (w.loss_deriv (a.wmem ht))).deriv]
    linarith only [(a.orders hm ht).1])
  simpa [hm.loss] using h

theorem initial_time (hm : v.Match w) (hd : 0 < d) :
    w.p.clock d + w.n.clock d < v.p.clock d + v.n.clock d := by
  have hc := ((v.p.ctime.add v.n.ctime).mono (Icc_subset_Icc_right a.left)).sub
    ((w.p.ctime.add w.n.ctime).mono (Icc_subset_Icc_right a.right))
  have h := rises hd hc (by
    intro t ht
    have h₁ := (v.p.time t (a.vmem ht)).add (v.n.time t (a.vmem ht))
    have h₂ := (w.p.time t (a.wmem ht)).add (w.n.time t (a.wmem ht))
    change 0 < deriv (v.p.clock + v.n.clock - (w.p.clock+w.n.clock)) t
    rw [(h₁.sub h₂).deriv,sub_pos]
    exact (a.orders hm ht).2)
  simpa only [Pi.sub_apply,Pi.add_apply,v.p_zero,v.n_zero,w.p_zero,w.n_zero,
    add_zero,sub_self,sub_pos] using h

theorem before_turn (hm : v.Match w) (hd : 0 < d) : d < min v.h w.h := by
  have hv : d < v.h := by
    rcases a.left.eq_or_lt with h | h
    · have hf := v.loss_end w (h ▸ a.right)
      rw [← h] at hf
      exact (hf.not_gt (a.initial_loss hm hd)).elim
    exact h
  apply lt_min hv
  rcases a.right.eq_or_lt with h | h
  · have hc := (w.n.cont.mono (Icc_subset_Icc_right a.right)).sub
      (v.n.cont.mono (Icc_subset_Icc_right a.left))
    have hf := nonneg_end hd hc (fun _ hx => sub_pos.mpr (a.return_speed hm hx))
    change 0 ≤ w.n.speed d-v.n.speed d at hf
    rw [show w.n.speed d = 0 by rw [h,w.n_rest]] at hf
    linarith only [hf,v.n.pos d ⟨hd,hv⟩]
  exact h

theorem higher (hm : v.Match w) (hd : 0 < d)
    (after : ∀ x ∈ Ioo d (min v.h w.h), W x ≤ V x) : w.h < v.h := by
  by_contra! hh
  have h₀ := a.initial_loss hm hd
  have hf : ∀ x ∈ Ioo d v.h, W x ≤ V x := by simpa only [min_eq_left hh] using after
  have hp := (v.p.restrict hd.le le_rfl).weak_before (w.p.restrict hd.le hh)
    le_rfl v.p_rest hf
  have hn := (v.n.restrict hd.le le_rfl).weak_before (w.n.restrict hd.le hh)
    (by norm_num) v.n_rest hf
  have hmono : MonotoneOn (v.loss-w.loss) (Icc d v.h) := by
    dsimp only [Leg.restrict] at hp hn
    have hder (x : ℝ) (hx : x ∈ Ioo d v.h) :=
      (v.loss_deriv ⟨hd.trans hx.1,hx.2⟩).sub (w.loss_deriv ⟨hd.trans hx.1,hx.2.trans_le hh⟩)
    apply monotoneOn_of_deriv_nonneg (convex_Icc d v.h)
      ((v.loss_cont.mono (Icc_subset_Icc hd.le le_rfl)).sub
        (w.loss_cont.mono (Icc_subset_Icc hd.le hh)))
    · intro x hx; rw [interior_Icc] at hx
      exact (hder x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      change 0 ≤ deriv (v.loss-w.loss) x
      rw [(hder x hx).deriv]
      linarith only [hp x hx, hn x hx]
  exact (v.loss_end w hh).not_gt
    (h₀.trans_le (hmono ⟨le_rfl,a.left⟩ ⟨a.left,le_rfl⟩ a.left))

/-- A switch in accumulated work followed by a force comparison under
dilations about the switching height. -/
theorem duration (hm : v.Match w) (hd : 0 < d)
    (after : ∀ x ∈ Ioo d (min v.h w.h), W x ≤ V x)
    (dilate : ∀ k, 1 < k → ∀ x ∈ Ioo d w.h, stretch d k x < v.h →
      W (stretch d k x)/k < V x) : w.duration < v.duration := by
  have hl := a.higher hm hd after
  have hr := (a.before_turn hm hd).trans_le (min_le_right _ _)
  let k := (v.h - d) / (w.h - d)
  have hh := sub_pos.mpr hr
  have hk : 1 < k := (lt_div_iff₀ hh).mpr (by linarith)
  have he : stretch d k w.h = v.h := by unfold stretch k; rw [div_mul_cancel₀ _ hh.ne']; ring
  have hf (x : ℝ) (hx : x ∈ Ioo d w.h) : W (stretch d k x)/k < V x := by
    apply dilate k hk x hx
    rw [← he]
    exact (stretch_mono (by positivity : 0 < k)) hx.2
  have h₁ := (v.p.restrict hd.le le_rfl).dilated_longer (w.p.restrict hd.le le_rfl)
    hr (by positivity) he le_rfl v.p_rest hf
  have h₂ := (v.n.restrict hd.le le_rfl).dilated_longer (w.n.restrict hd.le le_rfl)
    hr (by positivity) he (by norm_num) v.n_rest hf
  dsimp only [Leg.restrict] at h₁ h₂
  unfold Flight.duration
  linarith only [h₁,h₂,a.initial_time hm hd]

/-- Strict dilation follows from decrease of force divided by height. -/
theorem duration_ratio (hm : v.Match w) (hd : 0 < d)
    (after : ∀ x ∈ Ioo d (min v.h w.h), W x ≤ V x)
    (hpos : ∀ x ∈ Ioo d v.h, 0 < W x)
    (hdec : AntitoneOn (fun x => W x / x) (Ioo d v.h)) : w.duration < v.duration := by
  apply a.duration hm hd after
  intro k hk x hx hxy
  have h : x < stretch d k x := by unfold stretch; nlinarith [hx.1]
  have hx' := hd.trans hx.1
  have hy := hx'.trans h
  have hv : x ∈ Ioo d v.h := ⟨hx.1,h.trans hxy⟩
  have hh := hdec hv ⟨hx.1.trans h,hxy⟩ h.le
  change W (stretch d k x)/(stretch d k x) ≤ W x/x at hh
  rw [div_le_div_iff₀ hy hx'] at hh
  apply lt_of_lt_of_le _ (after x ⟨hx.1,lt_min hv.2 hx.2⟩)
  rw [div_lt_iff₀ (by linarith : 0 < k)]
  apply lt_of_mul_lt_mul_right _ hx'.le
  have ho : stretch d k x < k*x := by unfold stretch; nlinarith
  linarith only [hh,mul_lt_mul_of_pos_left ho (hpos x hv)]

end Work
end
end FourCycles.Excursion.Flight
