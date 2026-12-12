module

public import FourCycles.RightAnalytic

@[expose] public section

/-!
# The negative interval of the right correction (§7.2)

Whenever the shifted slope is negative somewhere, it has
exactly two zeros, and both occur beyond the source root.
-/

namespace FourCycles.Source.Right
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile}

theorem pre_root (hp : p.saddleRange) (h : Positive.Represents p b)
    (hs : 1 < b.S) {x : ℝ} (hx : p.A < x) (hr : x ≤ b.ρ) : p.γ < Saddle.slope p x := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hu := hp.1.trans hx
  have hl := sub_pos.mpr hx
  have hS := S_pos p hu
  have hP : 0 < pole p x := div_pos hS hl
  have hP' : poleD p x < 0 := by
    unfold poleD
    have := hp.1
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hS) (by positivity)) (by positivity)
  let g := fun y => (y+b.S)/(1+y)
  let g' := (1-b.S)/(1+x)^2
  have hg : 0 < g x := by unfold g; positivity
  have hg' : g' < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hs) (by positivity)
  have hd : HasDerivAt g g' x := by
    convert! ((hasDerivAt_id x).add_const b.S).div ((hasDerivAt_id x).const_add 1)
      (show 1+x ≠ 0 by positivity) using 1
    unfold g'; simp only [id_eq]; ring
  have he : W p =ᶠ[𝓝 x] fun y => -p.γ*F p y+b.u*(pole p y*g y*(y-b.ρ)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [One.represented_force h (hp.1.trans hy) hy.ne',Positive.Profile.Q,h.A]
    unfold J g pole; ring
  have hf := (F_deriv_regular p hp.2.1 hp.2.2.1 (by linarith) hu).const_mul (-p.γ)
  have hv := (((pole_deriv p hu hx.ne').mul hd).mul ((hasDerivAt_id x).sub_const b.ρ)).const_mul b.u
  have hy := (One.W_regular hp (by linarith) hu hx.ne').unique ((hf.add hv).congr_of_eventuallyEq he)
  simp only [id_eq,Pi.mul_apply,mul_one] at hy
  have ht : poleD p x*g x+pole p x*g' < 0 :=
    add_neg (mul_neg_of_neg_of_pos hP' hg) (mul_neg_of_pos_of_neg hP hg')
  have hh := mul_pos b.u_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg_of_nonpos_of_nonpos ht.le (sub_nonpos.mpr hr)) (mul_pos hP hg))
  exact lt_of_mul_lt_mul_right (by linarith only [hy,hh]) (heightD_right p hu hx).le

theorem right_inc (hp : p.saddleRange) (h : Positive.Represents p b) :
    StrictMonoOn (right p) (Ioi 0) := by
  intro x hx y hy hxy
  obtain ⟨hu,hu',_⟩ := all_right hp (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt)) hx
  obtain ⟨hv,hv',_⟩ := all_right hp (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt)) hy
  exact ((height_mono p hp).lt_iff_lt hu.le hv.le).mp (by rwa [hu',hv'])

/-- The three numbers are the zero, the minimum, and the second zero of the shifted slope. -/
structure Interval (p : Params) where
  low : ℝ
  turn : ℝ
  high : ℝ
  pos : 0 < low
  before : low < turn
  after : turn < high
  strict : ∀ x ∈ Ioo 0 low, p.γ < deriv (rightForce p) x
  first : deriv (rightForce p) low = p.γ
  last : deriv (rightForce p) high = p.γ
  falling : StrictAntiOn (deriv (rightForce p)) (Icc low turn)
  rising : StrictMonoOn (deriv (rightForce p)) (Ici turn)
  positive : ∀ x, low ≤ x → 0 < rightForce p x
  convex : ∀ x, turn ≤ x → deriv (rightForce p) x < 2/9 →
    0 < iteratedDeriv 2 (fun y => (2/9-deriv (rightForce p) y)^(-(2/3:ℝ))) x
  tangent : 0 < p.γ*(low-high)+rightForce p high

theorem Interval.floor (v : Interval p) (x : ℝ) (hx : x ∈ Ioc 0 v.low) :
    p.γ ≤ deriv (rightForce p) x := by
  rcases hx.2.lt_or_eq with ht|rfl
  · exact (v.strict x ⟨hx.1,ht⟩).le
  exact v.first.ge

theorem Realizes.interval {a : Shape} (z : Realizes p b a) (hp : p.saddleRange)
    (hc : 1+4*p.k*p.C < 0) (d : One.SourceBounds p b) (h : Positive.Represents p b)
    (hd : 0 < b.d) (u : a.Dip (excess p b)) : Nonempty (Interval p) := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hu := mul_pos b.u_pos hk
  have he := excess_pos d h hd
  have ha : p.A < u.low := z.A ▸ a.bounds.slope.trans u.first
  have hb := ha.trans u.before
  have hg := hb.trans u.after
  have hl := height_pos p hp (hp.1.trans ha) ha.ne'
  have hlt := height_mono p hp ha.le hb.le u.before
  have hth := height_mono p hp hb.le hg.le u.after
  have ht := hl.trans hlt
  have hi := ht.trans hth
  have hm := right_inc hp h
  have hf := a.slope_before (u.first.trans u.before) he u.mid
  have hv := a.slope_after (u.first.trans u.before) he.le u.mid.ge
  have hlow {x : ℝ} (hx : height p u.low ≤ x) : u.low ≤ right p x := by
    rw [← right_inv p hp ha.le]
    exact hm.monotoneOn hl (hl.trans_le hx) hx
  have hturn {x : ℝ} (hx : height p u.turn ≤ x) : u.turn ≤ right p x := by
    rw [← right_inv p hp hb.le]
    exact hm.monotoneOn ht (ht.trans_le hx) hx
  have hρ : b.ρ < u.low := by
    have hh := d.cutoff
    rw [One.cutoff_eq h] at hh
    have hs : 1 < b.S := by nlinarith only [hh,(d.toSourceDomain.basic h).1]
    by_contra! hle
    have hh' := pre_root hp h hs ha hle
    rw [z.slope_eq hp h ha,u.lo,mul_zero,add_zero] at hh'
    exact hh'.false
  have hγ := (gamma_small hq hk).1
  have hneg : F p u.low < 0 := One.F_after hp hq hk (z.m ▸ a.bounds.low.trans u.first)
  have hpos {x : ℝ} (hx : height p u.low ≤ x) : p.γ*(x-height p u.low) < rightForce p x := by
    have hh := hlow hx
    have hn := ha.trans_le hh
    have hp' := hp.1.trans hn
    have hr' := hρ.trans_le hh
    have hw := (all_right hp hq hk (hl.trans_le hx)).2.1
    have hj : 0 < J p (right p x) := div_pos (S_pos p hp') (by positivity)
    have hQ : 0 < b.Q (right p x) := by rw [Positive.Profile.Q,h.A]; positivity
    have hH := mul_pos b.u_pos (mul_pos (mul_pos hj (add_pos hp' b.S_pos)) hQ)
    have hh' : x-height p u.low=F p u.low-F p (right p x) := by
      rw [height_eq p (by linarith)] at hw ⊢
      linarith only [hw]
    rw [rightForce,Function.comp_apply,One.represented_force h hp' hn.ne',hh']
    linarith only [hH,mul_neg_of_pos_of_neg hγ hneg]
  refine ⟨⟨_,_,_,hl,hlt,hth,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    have hh := hm hx.1 hl hx.2
    rw [right_inv p hp ha.le] at hh
    have hy : a.A < right p x := z.A.trans_lt (all_right hp hq hk hx.1).1
    rw [(z.force_deriv hp h hx.1).deriv]
    apply lt_add_of_pos_right
    apply mul_pos hu
    rcases le_or_gt (right p x) a.B with hu'|hu'
    · exact a.slope_outside hy he (.inl hu')
    rw [← u.lo]
    exact hf ⟨hu'.le,hh.le.trans u.before.le⟩ ⟨u.first.le,u.before.le⟩ hh
  · rw [(z.force_deriv hp h hl).deriv,right_inv p hp ha.le,u.lo,mul_zero,add_zero]
  · rw [(z.force_deriv hp h hi).deriv,right_inv p hp hg.le,u.hi,mul_zero,add_zero]
  · intro x hx y hy hxy
    have hh {x : ℝ} (hx : x ∈ Icc (height p u.low) (height p u.turn)) :
        right p x ∈ Icc a.B u.turn := by
      refine ⟨u.first.le.trans (hlow hx.1),?_⟩
      rw [← right_inv p hp hb.le]
      exact hm.monotoneOn (hl.trans_le hx.1) ht hx.2
    have hu' := hl.trans_le hx.1
    have hv' := hl.trans_le hy.1
    rw [(z.force_deriv hp h hu').deriv,(z.force_deriv hp h hv').deriv]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hf (hh hx) (hh hy) (hm hu' hv' hxy)) hu) _
  · intro x hx y hy hxy
    have hu' := ht.trans_le hx
    have hv' := ht.trans_le hy
    rw [(z.force_deriv hp h hu').deriv,(z.force_deriv hp h hv').deriv]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hv (hturn hx) (hturn hy) (hm hu' hv' hxy)) hu) _
  · intro x hx
    exact (mul_nonneg hγ.le (sub_nonneg.mpr hx)).trans_lt (hpos hx)
  · intro x hx hw
    have hx' := hturn hx
    apply z.power_convex hp hc h he (ht.trans_le hx) ((u.first.trans u.before).trans_le hx') _ hw
    rcases hx'.eq_or_lt with hv'|hv'
    · rw [← hv',u.mid]
    exact (u.mid.symm.trans_lt (a.R_grows (u.first.trans u.before) (he.le.trans_eq u.mid.symm) hv')).le
  linarith only [hpos (hlt.trans hth).le]

theorem dichotomy (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) :
    (∀ t, 0 < t → p.γ ≤ deriv (rightForce p) t) ∨ Nonempty (Interval p) := by
  by_cases hz : ∀ t, 0 < t → p.γ ≤ deriv (rightForce p) t
  · exact .inl hz
  right
  push Not at hz
  obtain ⟨t,ht,ht'⟩ := hz
  obtain ⟨a,z⟩ := exists_model hp d h hd
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hx := z.A.trans_lt (all_right hp hq hk ht).1
  rw [(z.force_deriv hp h ht).deriv] at ht'
  have he : a.slope (excess p b) (right p t)<0 :=
    neg_of_mul_neg_right (by linarith only [ht']) (mul_pos b.u_pos hk).le
  obtain ⟨v⟩ := a.dip (excess_pos d h hd) hx he
  exact z.interval hp hc d h hd v

theorem necessary (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) {m : Plane} (hr : RegularNest p m)
    (hn : ¬ (p.field.nest m).Subsingleton) : Nonempty (Interval p) := by
  rcases dichotomy hp hc d h hd with hy|hy
  · exfalso
    have hq := h.q ▸ b.q_pos
    have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
    have hq' : -1 < p.q := by linarith only [hq]
    apply hn
    apply hr.of_duration
    right
    intro z
    have hs : Excursion.Slopes z.i z.e := by
      refine ⟨z.restoring_left (One.shift_residue h hd).le,
        fun _ ht => (One.left_regular hp hq' z ht).differentiableAt,
        fun _ ht => (One.right_regular hp hq' z ht).differentiableAt, ?_⟩
      intro s hs t ht _ _
      have hv := ((left_conditions hp d h hd ht.1).2.1).trans_le (hy s hs.1)
      obtain ⟨hl,hl',_,hld⟩ := all_left hp hq hk ht.1
      obtain ⟨hr',_,hrd⟩ := all_right hp hq hk hs.1
      have hi := (One.W_regular hp hq' hl hl'.ne).comp t hld
      have he := (One.W_regular hp hq' (hp.1.trans hr') hr'.ne').comp s hrd
      rw [mul_inv_cancel_right₀ (heightD_left p hl hl').ne] at hi
      rw [mul_inv_cancel_right₀ (heightD_right p (hp.1.trans hr') hr').ne'] at he
      rw [leftForce,rightForce,hi.deriv,he.deriv] at hv
      obtain ⟨ha,hb,hc'⟩ := z.left t ht
      obtain ⟨hu,hw⟩ := z.right s hs
      rw [← hc',left_inv p hp ha hb.le,← hw,right_inv p hp hu.le] at hv
      rw [(One.left_regular hp hq' z ht).deriv,(One.right_regular hp hq' z hs).deriv]
      exact hv
    exact hs.duration_order z.common.symm
  exact hy

end
end FourCycles.Source.Right
