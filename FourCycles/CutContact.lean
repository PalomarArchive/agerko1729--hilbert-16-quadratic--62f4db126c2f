module

public import FourCycles.CutDuration
public import FourCycles.DoubleFlights

@[expose] public section

/-!
# Crossing criterion for a physical pair (§§6, 10 and 12)

Forces and their slopes are sampled only in the open projection.
A resting unmarked side which satisfies the quarter bound lasts
longer if every force contact is strictly upward.
-/

noncomputable section
open Set
namespace FourCycles.Excursion.CutFlight

variable {W V : ℝ → ℝ} (v : CutFlight W) (w : CutFlight V)

def loss (x : ℝ) := v.p.speed x ^ 2 / 2 - v.n.speed x ^ 2 / 2

theorem loss_cont : ContinuousOn v.loss (Icc 0 v.h) :=
  ((v.p.cont.pow 2).div_const 2).sub ((v.n.cont.pow 2).div_const 2)

theorem loss_deriv {x : ℝ} (hx : x ∈ Ioo 0 v.h) :
    HasDerivAt v.loss (-(v.p.speed x + v.n.speed x)) x := by
  refine ((v.p.energy x hx).sub (v.n.energy x hx)).congr_deriv ?_
  ring

theorem loss_nonneg (he : v.loss v.h = 0) {x : ℝ} (hx : x ∈ Icc 0 v.h) : 0 ≤ v.loss x := by
  have hh : StrictAntiOn v.loss (Icc 0 v.h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) v.loss_cont
    rw [interior_Icc]
    intro t ht
    rw [(v.loss_deriv ht).deriv]
    exact neg_neg_of_pos (add_pos (v.p.pos t ht) (v.n.pos t ht))
  exact he.symm.trans_le (hh.antitoneOn hx ⟨v.h_pos.le,le_rfl⟩ hx.2)

private theorem loss_cmp {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hv : b ≤ v.h) (hw : b ≤ w.h)
    (hp : ∀ x ∈ Ioo a b, v.p.speed x < w.p.speed x)
    (hn : ∀ x ∈ Ioo a b, v.n.speed x < w.n.speed x) :
    v.loss a - w.loss a < v.loss b - w.loss b := by
  refine rises hab ((v.loss_cont.mono (Icc_subset_Icc ha hv)).sub
    (w.loss_cont.mono (Icc_subset_Icc ha hw))) ?_
  intro t ht
  have hd := (v.loss_deriv ⟨ha.trans_lt ht.1,ht.2.trans_le hv⟩).sub
    (w.loss_deriv ⟨ha.trans_lt ht.1,ht.2.trans_le hw⟩)
  change 0 < deriv (v.loss-w.loss) t
  rw [hd.deriv]
  linarith only [hp t ht,hn t ht]

theorem longer_of_switch (hm : v.n.speed 0 = w.n.speed 0 ∧ v.p.speed 0 = w.p.speed 0)
    (hv : v.n.speed v.h = 0 ∧ v.p.speed v.h = 0) (hw : w.loss w.h = 0)
    (he : ∃ x ∈ Ioo 0 (min v.h w.h), V x ≤ W x)
    (hd : ∀ x ∈ Ioo 0 v.h, DifferentiableAt ℝ W x)
    (hi : ∀ x ∈ Ioo 0 w.h, DifferentiableAt ℝ V x)
    (ht : ∀ x ∈ Ioo 0 (min v.h w.h), W x = V x →
      deriv W x < deriv V x)
    (tail : ∀ c ∈ Ioo 0 (min v.h w.h), W c = V c → w.h < v.h →
      w.p.clock c < v.p.clock c → w.n.clock c < v.n.clock c →
      (∀ t ∈ Ioo c w.h, W t < V t) → w.duration < v.duration) :
    w.duration < v.duration := by
  have hz : v.loss 0 = w.loss 0 := by unfold loss; rw [hm.1,hm.2]
  have hv' : v.loss v.h = 0 := by simp [loss,hv.1,hv.2]
  have before (c : ℝ) (hc : 0 < c) (hv : c ≤ v.h) (hw : c ≤ w.h)
      (hf : ∀ t ∈ Ioo 0 c, V t < W t) :
      0 < v.loss c-w.loss c ∧ w.p.clock c < v.p.clock c ∧ w.n.clock c < v.n.clock c := by
    have hp := (v.p.restrict le_rfl hv).compare_after (w.p.restrict le_rfl hw)
      (by norm_num) hm.2 hf
    have hn := (v.n.restrict le_rfl hv).compare_after (w.n.restrict le_rfl hw) le_rfl hm.1 hf
    have hi := v.loss_cmp w le_rfl hc hv hw hp hn
    have h₁ := (v.p.restrict le_rfl hv).time_longer (w.p.restrict le_rfl hw) hc hp
    have h₂ := (v.n.restrict le_rfl hv).time_longer (w.n.restrict le_rfl hw) hc hn
    simpa only [hz,sub_self,Leg.restrict,v.p_zero,v.n_zero,w.p_zero,w.n_zero,sub_zero] using
      And.intro hi (And.intro h₁ h₂)
  by_cases hbefore : ∀ t ∈ Ioo 0 (min v.h w.h), V t < W t
  · rcases le_or_gt v.h w.h with h | h
    · rw [min_eq_left h] at hbefore
      have h' := (before v.h v.h_pos le_rfl h hbefore).1
      linarith only [hv',h',w.loss_nonneg hw ⟨v.h_pos.le,h⟩]
    rw [min_eq_right h.le] at hbefore
    obtain ⟨_,h₁,h₂⟩ := before w.h w.h_pos h.le le_rfl hbefore
    exact add_lt_add (h₁.trans (v.p.clock_incr ⟨w.h_pos.le,h.le⟩ ⟨v.h_pos.le,le_rfl⟩ h))
      (h₂.trans (v.n.clock_incr ⟨w.h_pos.le,h.le⟩ ⟨v.h_pos.le,le_rfl⟩ h))
  push Not at hbefore
  obtain ⟨x,hx,hx₀⟩ := he
  obtain ⟨y,hy,hy₀⟩ := hbefore
  let H := min v.h w.h
  have hr (t : ℝ) (h : t ∈ Ioo 0 H) : HasDerivAt (V-W) (deriv V t - deriv W t) t :=
    (hi t ⟨h.1,h.2.trans_le (min_le_right _ _)⟩).hasDerivAt.sub
      (hd t ⟨h.1,h.2.trans_le (min_le_left _ _)⟩).hasDerivAt
  have hcross {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < H)
      (hf : W a ≤ V a) : W b < V b := by
    have hm : Icc a b ⊆ Ioo 0 H := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
    apply sub_pos.mp
    refine upcross (f := V-W) hab (fun t h => (hr t (hm h)).differentiableAt) ?_ (sub_nonneg.mpr hf)
    intro t h he
    rw [(hr t (hm h)).deriv]
    exact sub_pos.mpr (ht t (hm h) (sub_eq_zero.mp he).symm)
  obtain ⟨c,hc,hc'⟩ := isPreconnected_Ioo.intermediate_value hx hy
    (show ContinuousOn (V-W) (Ioo 0 H) from fun t h => (hr t h).continuousAt.continuousWithinAt)
    ⟨sub_nonpos.mpr hx₀,sub_nonneg.mpr hy₀⟩
  have h₀ : W c = V c := (sub_eq_zero.mp hc').symm
  have hh := hc.2.trans_le (min_le_left _ _)
  have hh' := hc.2.trans_le (min_le_right _ _)
  obtain ⟨hl,hp,hn⟩ := before c hc.1 hh.le hh'.le (by
    intro t h
    exact lt_of_not_ge (fun he => (hcross h.1 h.2 hc.2 he).ne h₀))
  have ha (t : ℝ) (h : t ∈ Ioo c H) : W t < V t := hcross hc.1 h.1 h.2 h₀.le
  have hhi : w.h < v.h := by
    by_contra! hh₁
    have hf : ∀ t ∈ Ioo c v.h, W t < V t := by simpa only [H,min_eq_left hh₁] using ha
    have hs := (v.p.restrict hc.1.le le_rfl).compare_before (w.p.restrict hc.1.le hh₁)
      le_rfl hv.2 hf
    have hs' := (v.n.restrict hc.1.le le_rfl).compare_before (w.n.restrict hc.1.le hh₁)
      (by norm_num) hv.1 hf
    have hu := v.loss_cmp w hc.1.le hh le_rfl hh₁ hs hs'
    linarith only [hu,hl,hv',w.loss_nonneg hw ⟨v.h_pos.le,hh₁⟩]
  exact tail c hc h₀ hhi hp hn (by simpa only [H,min_eq_right hhi.le] using ha)

theorem longer_after (hm : v.n.speed 0 = w.n.speed 0 ∧ v.p.speed 0 = w.p.speed 0)
    (hv : v.n.speed v.h = 0 ∧ v.p.speed v.h = 0) (hw : w.loss w.h = 0)
    (he : ∃ x ∈ Ioo 0 (min v.h w.h), V x ≤ W x)
    (hd : ∀ x ∈ Ioo 0 v.h, DifferentiableAt ℝ W x)
    (hi : ∀ x ∈ Ioo 0 w.h, DifferentiableAt ℝ V x)
    (ht : ∀ x ∈ Ioo 0 (min v.h w.h), W x = V x →
      deriv W x < deriv V x ∧ ∀ t ∈ Ioo x v.h, deriv W t < 1/4) :
    w.duration < v.duration := by
  refine v.longer_of_switch w hm hv hw he hd hi (fun x hx h => (ht x hx h).1) ?_
  intro c hc h₀ hhi hp hn ha
  have hh' := hc.2.trans_le (min_le_right _ _)
  refine v.secant w ⟨hc.1,hh'⟩ hhi hp hn (by rw [hv.1,hv.2,zero_add])
    ha ?_
  intro a b ha hab hb
  have hm : Icc a b ⊆ Ioo 0 v.h := fun t h => ⟨(hc.1.trans ha).trans_le h.1,h.2.trans_lt hb⟩
  let f := fun t => t/4-W t
  have hf (t : ℝ) (h : t ∈ Icc a b) : HasDerivAt f (1/4-deriv W t) t :=
    ((hasDerivAt_id' t).div_const 4).sub (hd t (hm h)).hasDerivAt
  have he := rises hab (fun t h => (hf t h).continuousAt.continuousWithinAt) (by
    intro t h
    rw [(hf t (Ioo_subset_Icc_self h)).deriv]
    exact sub_pos.mpr ((ht c hc h₀).2 t ⟨ha.trans h.1,h.2.trans hb⟩))
  unfold f at he
  linarith only [he]

theorem longer (hm : v.n.speed 0 = w.n.speed 0 ∧ v.p.speed 0 = w.p.speed 0)
    (hv : v.n.speed v.h = 0 ∧ v.p.speed v.h = 0) (hw : w.loss w.h = 0)
    (he : ∃ x ∈ Ioo 0 (min v.h w.h), V x ≤ W x)
    (hd : ∀ x ∈ Ioo 0 v.h, DifferentiableAt ℝ W x ∧ deriv W x < 1/4)
    (hi : ∀ x ∈ Ioo 0 w.h, DifferentiableAt ℝ V x)
    (ht : ∀ x ∈ Ioo 0 (min v.h w.h), W x = V x → deriv W x < deriv V x) :
    w.duration < v.duration :=
  v.longer_after w hm hv hw he (fun x hx => (hd x hx).1) hi
    (fun x hx he => ⟨ht x hx he,fun t h => (hd t ⟨hx.1.trans h.1,h.2⟩).2⟩)

end FourCycles.Excursion.CutFlight
