module

public import FourCycles.Ordinary

@[expose] public section

/-!
# One force switch with non-strict inequalities

A positive initial force gap may have zeros or even an interval of
equality. A single strict witness suffices to order the heights. This
is the version of Lemma 3.1 used in Lemma 4.10.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Excursion

/-- Perturb the barrier by a positive constant. -/
private theorem nonneg_after {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (ha : 0 ≤ f a) (hd : ∀ t ∈ Ioo a b, f t < 0 → 0 < deriv f t) :
    ∀ t ∈ Ioo a b, 0 ≤ f t := by
  intro x hx
  by_contra! h
  have hb : 0 ≤ f a - f x := by linarith
  have hp := positive_after (hc.sub continuousOn_const) hb (by
    intro t ht he
    change f t - f x ≤ 0 at he
    have hder := hd t ht (by linarith)
    change 0 < deriv (fun u => f u - f x) t
    rw [((differentiableAt_of_deriv_ne_zero hder.ne').hasDerivAt.sub_const (f x)).deriv]
    exact hder) x hx
  exact (lt_irrefl (0 : ℝ)) (by simpa only [Pi.sub_apply, sub_self] using hp)

private theorem nonneg_before {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hb : 0 ≤ f b) (hd : ∀ t ∈ Ioo a b, f t < 0 → deriv f t < 0) :
    ∀ t ∈ Ioo a b, 0 ≤ f t := by
  intro x hx
  by_contra! h
  have ha : 0 ≤ f b - f x := by linarith
  have hp := positive_before (hc.sub continuousOn_const) ha (by
    intro t ht he
    change f t - f x ≤ 0 at he
    have hder := hd t ht (by linarith)
    change deriv (fun u => f u - f x) t < 0
    rw [((differentiableAt_of_deriv_ne_zero hder.ne).hasDerivAt.sub_const (f x)).deriv]
    exact hder) x hx
  exact (lt_irrefl (0 : ℝ)) (by simpa only [Pi.sub_apply, sub_self] using hp)

private theorem rising {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (fun x hx => (hd x (by rwa [interior_Icc] at hx)).1.differentiableWithinAt)
    (fun x hx => (hd x (by rwa [interior_Icc] at hx)).2)

private theorem rising_strict {f : ℝ → ℝ} {a b : ℝ}
    (hm : MonotoneOn f (Icc a b)) (hd : ∃ x ∈ Ioo a b, 0 < deriv f x) :
    f a < f b := by
  by_contra! hn
  obtain ⟨x, hx, hp⟩ := hd
  have hab := (hx.1.trans hx.2).le
  have h : f =ᶠ[𝓝 x] fun _ => f a := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact le_antisymm ((hm ⟨hy.1.le, hy.2.le⟩ ⟨hab, le_rfl⟩ hy.2.le).trans hn)
      (hm ⟨le_rfl, hab⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le)
  rw [h.deriv_eq, deriv_const] at hp
  exact lt_irrefl _ hp

namespace Leg
variable {a b ε : ℝ} {W V : ℝ → ℝ}

lemma gap_nonneg (v : Leg a b ε W) (w : Leg a b ε V) (c : ℝ) {x : ℝ} (hx : x ∈ Ioo a b) :
    0 ≤ gap v w c x ↔ v.speed x ≤ w.speed x := by
  rw [gap, mul_nonneg_iff_of_pos_left (Real.exp_pos _), sub_nonneg,
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  exact sq_le_sq₀ (v.pos x hx).le (w.pos x hx).le

theorem weak_after (v : Leg a b ε W) (w : Leg a b ε V) (hε : ε ≤ 1)
    (ha : v.speed a = w.speed a) (hf : ∀ x ∈ Ioo a b, V x ≤ W x) :
    ∀ x ∈ Ioo a b, v.speed x ≤ w.speed x := by
  intro x hx
  apply (gap_nonneg v w (-2) hx).mp
  refine nonneg_after (gap_cont v w _) (by simp [gap, ha]) ?_ x hx
  intro t ht hh
  have hv := v.pos t ht
  have hw := w.pos t ht
  have hs : w.speed t < v.speed t := lt_of_not_ge (fun h => hh.not_ge ((gap_nonneg _ _ _ ht).mpr h))
  have hp : ε + -2 * (w.speed t + v.speed t) / (2 * v.speed t) < 0 := by
    have h₁ : -2 * (w.speed t + v.speed t) / (2 * v.speed t) < -1 :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [gap_deriv _ _ _ ht]
  exact mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hf t ht))
    (mul_pos_of_neg_of_neg (sub_neg.mpr hs) hp))

theorem weak_before (v : Leg a b ε W) (w : Leg a b ε V) (hε : -1 ≤ ε)
    (hb : v.speed b = 0) (hf : ∀ x ∈ Ioo a b, W x ≤ V x) :
    ∀ x ∈ Ioo a b, v.speed x ≤ w.speed x := by
  intro x hx
  apply (gap_nonneg v w 2 hx).mp
  refine nonneg_before (gap_cont v w _) (by unfold gap; rw [hb]; simp; positivity) ?_ x hx
  intro t ht hh
  have hv := v.pos t ht
  have hw := w.pos t ht
  have hs : w.speed t < v.speed t := lt_of_not_ge (fun h => hh.not_ge ((gap_nonneg _ _ _ ht).mpr h))
  have hp : 0 < ε + 2 * (w.speed t + v.speed t) / (2 * v.speed t) := by
    have h₁ : 1 < 2 * (w.speed t + v.speed t) / (2 * v.speed t) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [gap_deriv _ _ _ ht]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (add_neg_of_nonpos_of_neg (sub_nonpos.mpr (hf t ht))
    (mul_neg_of_neg_of_pos (sub_neg.mpr hs) hp))

/-- Equal speeds throughout an open interval imply equal forces there. -/
theorem strict_somewhere (v : Leg a b ε W) (w : Leg a b ε V)
    (h : ∀ x ∈ Ioo a b, v.speed x ≤ w.speed x) (hs : ∃ x ∈ Ioo a b, V x < W x) :
    ∃ x ∈ Ioo a b, v.speed x < w.speed x := by
  by_contra! hn
  obtain ⟨x, hx, hh⟩ := hs
  have he : ∀ y ∈ Ioo a b, v.speed y = w.speed y := fun y hy =>
    le_antisymm (h y hy) (hn y hy)
  have he' : (fun y => v.speed y ^ 2 / 2) =ᶠ[𝓝 x] (fun y => w.speed y ^ 2 / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [he y hy]
  have hd := he'.deriv_eq
  rw [(v.energy x hx).deriv, (w.energy x hx).deriv, he x hx] at hd
  linarith only [hd, hh]

theorem weak_time (v : Leg a b ε W) (w : Leg a b ε V) (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, v.speed x ≤ w.speed x) :
    w.clock b - w.clock a ≤ v.clock b - v.clock a := by
  have hm := rising (v.ctime.sub w.ctime) (by
    intro x hx
    have hd := (v.time x hx).sub (w.time x hx)
    refine ⟨hd.differentiableAt, ?_⟩
    change 0 ≤ deriv (v.clock - w.clock) x
    rw [hd.deriv, sub_nonneg]
    exact one_div_le_one_div_of_le (v.pos x hx) (h x hx))
  have hh := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  change v.clock a - w.clock a ≤ v.clock b - w.clock b at hh
  linarith

end Leg

namespace Flight
variable {a b ε : ℝ} {W V : ℝ → ℝ}

private theorem loss_mono (v : Flight W) (w : Flight V) (ha : 0 ≤ a)
    (hv : b ≤ v.h) (hw : b ≤ w.h)
    (hp : ∀ x ∈ Ioo a b, v.p.speed x ≤ w.p.speed x)
    (hn : ∀ x ∈ Ioo a b, v.n.speed x ≤ w.n.speed x) :
    MonotoneOn (v.loss - w.loss) (Icc a b) := by
  apply rising ((v.loss_cont.mono (Icc_subset_Icc ha hv)).sub
    (w.loss_cont.mono (Icc_subset_Icc ha hw)))
  intro x hx
  have hd := (v.loss_deriv ⟨ha.trans_lt hx.1, hx.2.trans_le hv⟩).sub
    (w.loss_deriv ⟨ha.trans_lt hx.1, hx.2.trans_le hw⟩)
  refine ⟨hd.differentiableAt, ?_⟩
  change 0 ≤ deriv (v.loss - w.loss) x
  rw [hd.deriv]
  linarith only [hp x hx, hn x hx]

theorem Match.initial_loss_of_weak_order {v : Flight W} {w : Flight V}
    (hm : v.Match w) (hv : b ≤ v.h) (hw : b ≤ w.h)
    (hf : ∀ x ∈ Ioo 0 b, V x ≤ W x) (hs : ∃ x ∈ Ioo 0 b, V x < W x) :
    0 < v.loss b - w.loss b := by
  have hp := (v.p.restrict le_rfl hv).weak_after (w.p.restrict le_rfl hw) (by norm_num) hm.1 hf
  have hn := (v.n.restrict le_rfl hv).weak_after (w.n.restrict le_rfl hw) le_rfl hm.2 hf
  have h := v.loss_mono w le_rfl hv hw hp hn
  obtain ⟨x, hx, hlt⟩ := (v.p.restrict le_rfl hv).strict_somewhere (w.p.restrict le_rfl hw) hp hs
  have hn' := hn x hx
  dsimp only [Leg.restrict] at hlt hn'
  have hd := (v.loss_deriv ⟨hx.1, hx.2.trans_le hv⟩).sub
    (w.loss_deriv ⟨hx.1, hx.2.trans_le hw⟩)
  have hc := rising_strict h ⟨x, hx, by rw [hd.deriv]; linarith only [hlt, hn']⟩
  simpa only [Pi.sub_apply, hm.loss, sub_self] using hc

/-- Lemma 3.1 for ordinary excursions. A weak order on the common
open interval implies equality on that interval. -/
theorem Match.eq_on_of_le {v : Flight W} {w : Flight V} (h : v.Match w)
    (hf : ∀ x ∈ Ioo 0 (min v.h w.h), V x ≤ W x) :
    EqOn V W (Ioo 0 (min v.h w.h)) := by
  intro x hx
  apply le_antisymm (hf x hx)
  by_contra! hlt
  rcases le_or_gt v.h w.h with hh | hh
  · rw [min_eq_left hh] at hf hx
    exact (v.loss_end w hh).not_gt (h.initial_loss_of_weak_order le_rfl hh hf ⟨x, hx, hlt⟩)
  · rw [min_eq_right hh.le] at hf
    have hp := (v.p.restrict le_rfl hh.le).weak_after w.p (by norm_num) h.1 hf
    have hcl := closure_Ioo w.h_pos.ne
    have hm : v.p.speed w.h ≤ w.p.speed w.h := le_on_closure hp
      (by rw [hcl]; exact v.p.cont.mono (Icc_subset_Icc_right hh.le))
      (by rw [hcl]; exact w.p.cont) (by rw [hcl]; exact ⟨w.h_pos.le, le_rfl⟩)
    rw [w.p_rest] at hm
    exact (v.p.pos w.h ⟨w.h_pos, hh⟩).not_ge hm

/-- A single weak switch, with at least one strict witness before the switch.
This allows an initial equality interval and isolated equalities on either side. -/
structure WeakSwitch (v : Flight W) (w : Flight V) where
  c : ℝ
  pos : 0 < c
  left : c < v.h
  right : c < w.h
  before : ∀ x ∈ Ioo 0 c, V x ≤ W x
  strict : ∃ x ∈ Ioo 0 c, V x < W x
  after : ∀ x ∈ Ioo c (min v.h w.h), W x ≤ V x

def Switch.weak {v : Flight W} {w : Flight V} (s : Switch v w) : WeakSwitch v w where
  c := s.c
  pos := s.pos
  left := s.left
  right := s.right
  before := fun x hx => (s.before x hx).le
  strict := by
    obtain ⟨x, hx0, hxc⟩ := exists_between s.pos
    exact ⟨x, ⟨hx0, hxc⟩, s.before x ⟨hx0, hxc⟩⟩
  after := fun x hx => (s.after x ⟨hx.1, hx.2.le⟩).le

theorem WeakSwitch.higher {v : Flight W} {w : Flight V} (s : WeakSwitch v w)
    (h : v.Match w) : w.h < v.h := by
  by_contra! hh
  have h₀ := h.initial_loss_of_weak_order s.left.le s.right.le s.before s.strict
  have hf : ∀ x ∈ Ioo s.c v.h, W x ≤ V x := by simpa only [min_eq_left hh] using s.after
  have hp := (v.p.restrict s.pos.le le_rfl).weak_before (w.p.restrict s.pos.le hh)
    le_rfl v.p_rest hf
  have hn := (v.n.restrict s.pos.le le_rfl).weak_before (w.n.restrict s.pos.le hh)
    (by norm_num) v.n_rest hf
  have hmono := v.loss_mono w s.pos.le le_rfl hh hp hn
  exact (v.loss_end w hh).not_gt
    (h₀.trans_le (hmono ⟨le_rfl, s.left.le⟩ ⟨s.left.le, le_rfl⟩ s.left.le))

theorem WeakSwitch.initial_times {v : Flight W} {w : Flight V} (s : WeakSwitch v w)
    (h : v.Match w) : w.p.clock s.c ≤ v.p.clock s.c ∧ w.n.clock s.c ≤ v.n.clock s.c := by
  have hp := (v.p.restrict le_rfl s.left.le).weak_after (w.p.restrict le_rfl s.right.le)
    (by norm_num) h.1 s.before
  have hn := (v.n.restrict le_rfl s.left.le).weak_after (w.n.restrict le_rfl s.right.le)
    le_rfl h.2 s.before
  have hp' := (v.p.restrict le_rfl s.left.le).weak_time (w.p.restrict le_rfl s.right.le)
    s.pos.le hp
  have hn' := (v.n.restrict le_rfl s.left.le).weak_time (w.n.restrict le_rfl s.right.le)
    s.pos.le hn
  simpa only [Leg.restrict, v.p_zero, v.n_zero, w.p_zero, w.n_zero, sub_zero] using And.intro hp' hn'

end Flight
end FourCycles.Excursion
