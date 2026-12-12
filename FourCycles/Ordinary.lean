module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Comparison of ordinary excursions (Lemma 3.1)

The two legs have kinetic energy derivative ±v−W in height and elapsed
time derivative 1/v. No height derivative at the turn or the section is
assumed. Finite elapsed time supplies a bounded comparison factor
exp(±2t). This avoids differentiation at a possible singular endpoint.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Excursion

/-- Open-interval barrier. A nonpositive value would force a nonpositive
minimum at a point whose left-hand neighbors have lower values. -/
theorem positive_after {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (ha : 0 ≤ f a) (hd : ∀ t ∈ Ioo a b, f t ≤ 0 → 0 < deriv f t) :
    ∀ t ∈ Ioo a b, 0 < f t := by
  intro t ht
  by_contra! hn
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.1.le)
    (hc.mono (Icc_subset_Icc_right ht.2.le))
  have ht' : t ∈ Icc a t := ⟨ht.1.le, le_rfl⟩
  obtain ⟨y, hy, hmin⟩ : ∃ y ∈ Ioc a t, IsMinOn f (Icc a t) y := by
    rcases hx.1.eq_or_lt with he | hl
    · subst x
      exact ⟨t, ⟨ht.1, le_rfl⟩, fun u hu => (hn.trans ha).trans (hm hu)⟩
    · exact ⟨x, ⟨hl, hx.2⟩, hm⟩
  have hδ := hd y ⟨hy.1, hy.2.trans_lt ht.2⟩ ((hmin ht').trans hn)
  have hr := ((differentiableAt_of_deriv_ne_zero hδ.ne').hasDerivAt.sub_const (f y)).deriv
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f := fun u => f u - f y) (by rw [hr]; exact hδ) (sub_self _)
  have hl : ∀ᶠ u : ℝ in 𝓝[<] y, u ∈ Ioo a y := Ioo_mem_nhdsLT hy.1
  obtain ⟨u, hu, hu'⟩ := (hl.and (he.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_neg (sub_neg.mpr hu.2), sign_eq_neg_one_iff, sub_neg] at hu'
  exact (hmin ⟨hu.1.le, hu.2.le.trans hy.2⟩).not_gt hu'

theorem positive_before {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hb : 0 ≤ f b) (hd : ∀ t ∈ Ioo a b, f t ≤ 0 → deriv f t < 0) :
    ∀ t ∈ Ioo a b, 0 < f t := by
  have h : ContinuousOn (fun t => f (-t)) (Icc (-b) (-a)) :=
    hc.comp continuous_neg.continuousOn (by
      intro u hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  intro t ht
  have hp := positive_after h (by simpa using hb) (by
    intro x hx hx'
    have hn := hd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ hx'
    have he := ((differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt.comp x
      (hasDerivAt_id' x).neg).deriv
    change deriv (fun t => f (-t)) x = _ at he
    rw [he]
    linarith) (-t) ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
  simpa using hp

/-- The closed endpoint of a strict comparison admits weak order. -/
theorem nonneg_end {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hp : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ f b := by
  have hv : ∀ᶠ u : ℝ in 𝓝[<] b, u ∈ Ioo a b := Ioo_mem_nhdsLT hab
  have ht : Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
    (hc b (right_mem_Icc.mpr hab.le)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hv.mono fun _ h => ⟨h.1.le, h.2.le⟩)))
  exact ge_of_tendsto ht (hv.mono fun t h => (hp t h).le)

theorem rises {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hp : ∀ t ∈ Ioo a b, 0 < deriv f t) :
    f a < f b := by
  exact strictMonoOn_of_deriv_pos (convex_Icc a b) hc (by rwa [interior_Icc])
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

/-- A leg parametrized by height. The clock measures time from the
section, hence increases on both legs. -/
structure Leg (a b ε : ℝ) (W : ℝ → ℝ) where
  speed : ℝ → ℝ
  clock : ℝ → ℝ
  cont : ContinuousOn speed (Icc a b)
  ctime : ContinuousOn clock (Icc a b)
  pos : ∀ x ∈ Ioo a b, 0 < speed x
  energy : ∀ x ∈ Ioo a b, HasDerivAt (fun s => speed s ^ 2 / 2) (ε * speed x - W x) x
  time : ∀ x ∈ Ioo a b, HasDerivAt clock (1 / speed x) x

namespace Leg
variable {a b ε : ℝ} {W V : ℝ → ℝ}

def restrict (v : Leg a b ε W) {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) : Leg l r ε W where
  speed := v.speed
  clock := v.clock
  cont := v.cont.mono (Icc_subset_Icc hl hr)
  ctime := v.ctime.mono (Icc_subset_Icc hl hr)
  pos x h := v.pos x ⟨hl.trans_lt h.1, h.2.trans_le hr⟩
  energy x h := v.energy x ⟨hl.trans_lt h.1, h.2.trans_le hr⟩
  time x h := v.time x ⟨hl.trans_lt h.1, h.2.trans_le hr⟩

/-- Signed difference of kinetic energies, with a bounded exponential factor. -/
def gap (v : Leg a b ε W) (w : Leg a b ε V) (c x : ℝ) : ℝ :=
  Real.exp (c * v.clock x) * (w.speed x ^ 2 / 2 - v.speed x ^ 2 / 2)

lemma gap_cont (v : Leg a b ε W) (w : Leg a b ε V) (c : ℝ) :
    ContinuousOn (gap v w c) (Icc a b) :=
  (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul v.ctime)).mul
    (((w.cont.pow 2).div_const 2).sub ((v.cont.pow 2).div_const 2))

lemma gap_deriv (v : Leg a b ε W) (w : Leg a b ε V) (c : ℝ) {x : ℝ} (hx : x ∈ Ioo a b) :
    deriv (gap v w c) x = Real.exp (c * v.clock x) *
      (W x - V x + (w.speed x - v.speed x) *
        (ε + c * (w.speed x + v.speed x) / (2 * v.speed x))) := by
  have h := (((v.time x hx).const_mul c).exp.mul ((w.energy x hx).sub (v.energy x hx))).deriv
  change deriv (gap v w c) x = _ at h
  rw [h]
  dsimp
  ring

lemma gap_pos (v : Leg a b ε W) (w : Leg a b ε V) (c : ℝ) {x : ℝ} (hx : x ∈ Ioo a b) :
    0 < gap v w c x ↔ v.speed x < w.speed x := by
  rw [gap, mul_pos_iff_of_pos_left (Real.exp_pos _), sub_pos,
    div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  exact sq_lt_sq₀ (v.pos x hx).le (w.pos x hx).le

/-- Strict order of the speeds up to the first force switch. -/
theorem compare_after (v : Leg a b ε W) (w : Leg a b ε V) (hε : ε ≤ 1)
    (ha : v.speed a = w.speed a) (hf : ∀ x ∈ Ioo a b, V x < W x) :
    ∀ x ∈ Ioo a b, v.speed x < w.speed x := by
  intro x hx
  apply (gap_pos v w (-2) hx).mp
  refine positive_after (gap_cont v w _) (by simp [gap, ha]) ?_ x hx
  intro t ht hh
  have hv := v.pos t ht
  have hw := w.pos t ht
  have hs : w.speed t ≤ v.speed t := le_of_not_gt (fun h => hh.not_gt ((gap_pos _ _ _ ht).mpr h))
  have hp : ε + -2 * (w.speed t + v.speed t) / (2 * v.speed t) ≤ 0 := by
    have h₁ : -2 * (w.speed t + v.speed t) / (2 * v.speed t) ≤ -1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [gap_deriv _ _ _ ht]
  exact mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg (sub_pos.mpr (hf t ht))
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) hp))

/-- Backwards comparison from a turn, allowing a simultaneous turn. -/
theorem compare_before (v : Leg a b ε W) (w : Leg a b ε V) (hε : -1 ≤ ε)
    (hb : v.speed b = 0) (hf : ∀ x ∈ Ioo a b, W x < V x) :
    ∀ x ∈ Ioo a b, v.speed x < w.speed x := by
  intro x hx
  apply (gap_pos v w 2 hx).mp
  refine positive_before (gap_cont v w _) (by unfold gap; rw [hb]; simp; positivity) ?_ x hx
  intro t ht hh
  have hv := v.pos t ht
  have hw := w.pos t ht
  have hs : w.speed t ≤ v.speed t := le_of_not_gt (fun h => hh.not_gt ((gap_pos _ _ _ ht).mpr h))
  have hp : 0 ≤ ε + 2 * (w.speed t + v.speed t) / (2 * v.speed t) := by
    have h₁ : 1 ≤ 2 * (w.speed t + v.speed t) / (2 * v.speed t) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [gap_deriv _ _ _ ht]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (add_neg_of_neg_of_nonpos (sub_neg.mpr (hf t ht))
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hp))

theorem time_longer (v : Leg a b ε W) (w : Leg a b ε V) (hab : a < b)
    (hs : ∀ x ∈ Ioo a b, v.speed x < w.speed x) :
    w.clock b - w.clock a < v.clock b - v.clock a := by
  have ht := rises hab (v.ctime.sub w.ctime) (by
    intro t ht
    change 0 < deriv (v.clock - w.clock) t
    rw [((v.time t ht).sub (w.time t ht)).deriv]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (v.pos t ht) (hs t ht)))
  change v.clock a - w.clock a < v.clock b - w.clock b at ht
  linarith

end Leg

/-- Both legs start at a transverse section and end at rest. -/
structure Flight (W : ℝ → ℝ) where
  h : ℝ
  h_pos : 0 < h
  p : Leg 0 h (-1) W
  n : Leg 0 h 1 W
  p_zero : p.clock 0 = 0
  n_zero : n.clock 0 = 0
  p_rest : p.speed h = 0
  n_rest : n.speed h = 0
  p_pos : 0 < p.speed 0
  n_pos : 0 < n.speed 0
  continuous : ContinuousOn W (Ioc 0 h)

namespace Flight

variable {W V : ℝ → ℝ}

def duration (v : Flight W) : ℝ := v.p.clock v.h + v.n.clock v.h

def loss (v : Flight W) (x : ℝ) : ℝ := v.p.speed x ^ 2 / 2 - v.n.speed x ^ 2 / 2

theorem loss_cont (v : Flight W) : ContinuousOn v.loss (Icc 0 v.h) :=
  ((v.p.cont.pow 2).div_const 2).sub ((v.n.cont.pow 2).div_const 2)

theorem loss_deriv (v : Flight W) {x : ℝ} (hx : x ∈ Ioo 0 v.h) :
    HasDerivAt v.loss (-(v.p.speed x + v.n.speed x)) x := by
  convert! (v.p.energy x hx).sub (v.n.energy x hx) using 1
  ring

theorem loss_pos (v : Flight W) {x : ℝ} (hx : x ∈ Ico 0 v.h) : 0 < v.loss x := by
  have hp := rises hx.2 (v.loss_cont.neg.mono (Icc_subset_Icc_left hx.1)) (by
    intro t ht
    have ht' : t ∈ Ioo 0 v.h := ⟨hx.1.trans_lt ht.1, ht.2⟩
    change 0 < deriv (-v.loss) t
    rw [(v.loss_deriv ht').neg.deriv, neg_neg]
    exact add_pos (v.p.pos t ht') (v.n.pos t ht'))
  have hz : v.loss v.h = 0 := by simp [loss, v.p_rest, v.n_rest]
  simpa [hz] using hp

def Match (v : Flight W) (w : Flight V) : Prop :=
  v.p.speed 0 = w.p.speed 0 ∧ v.n.speed 0 = w.n.speed 0

theorem Match.symm {v : Flight W} {w : Flight V} (h : v.Match w) : w.Match v :=
  ⟨h.1.symm, h.2.symm⟩

theorem Match.loss {v : Flight W} {w : Flight V} (h : v.Match w) : v.loss 0 = w.loss 0 := by
  unfold Flight.loss
  rw [h.1, h.2]

theorem loss_comparison (v : Flight W) (w : Flight V) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hv : b ≤ v.h) (hw : b ≤ w.h)
    (hp : ∀ x ∈ Ioo a b, v.p.speed x < w.p.speed x)
    (hn : ∀ x ∈ Ioo a b, v.n.speed x < w.n.speed x) :
    v.loss a - w.loss a < v.loss b - w.loss b := by
  refine rises hab ((v.loss_cont.mono (Icc_subset_Icc ha hv)).sub
    (w.loss_cont.mono (Icc_subset_Icc ha hw))) ?_
  intro t ht
  have hd := (v.loss_deriv ⟨ha.trans_lt ht.1, ht.2.trans_le hv⟩).sub
    (w.loss_deriv ⟨ha.trans_lt ht.1, ht.2.trans_le hw⟩)
  change 0 < deriv (v.loss - w.loss) t
  rw [hd.deriv]
  linarith only [hp t ht, hn t ht]

theorem loss_end (v : Flight W) (w : Flight V) (h : v.h ≤ w.h) :
    v.loss v.h - w.loss v.h ≤ 0 := by
  have hz : v.loss v.h = 0 := by simp [loss, v.p_rest, v.n_rest]
  rw [hz, sub_nonpos]
  rcases h.eq_or_lt with he | hl
  · simp [he, loss, w.p_rest, w.n_rest]
  · exact (w.loss_pos ⟨v.h_pos.le, hl⟩).le

theorem Match.initial_loss {v : Flight W} {w : Flight V} (h : v.Match w)
    {b : ℝ} (hb : 0 < b) (hv : b ≤ v.h) (hw : b ≤ w.h)
    (hf : ∀ x ∈ Ioo 0 b, V x < W x) : 0 < v.loss b - w.loss b := by
  have hp := (v.p.restrict le_rfl hv).compare_after (w.p.restrict le_rfl hw) (by norm_num) h.1 hf
  have hn := (v.n.restrict le_rfl hv).compare_after (w.n.restrict le_rfl hw) le_rfl h.2 hf
  simpa [h.loss] using v.loss_comparison w le_rfl hb hv hw hp hn

/-- The forces cannot be in strict order throughout the common heights. -/
theorem Match.not_ordered {v : Flight W} {w : Flight V} (h : v.Match w) :
    ∃ x ∈ Ioo 0 (min v.h w.h), W x ≤ V x := by
  by_contra! hf
  rcases le_or_gt v.h w.h with hh | hh
  · rw [min_eq_left hh] at hf
    exact (v.loss_end w hh).not_gt (h.initial_loss v.h_pos le_rfl hh hf)
  · rw [min_eq_right hh.le] at hf
    have hp := (v.p.restrict le_rfl hh.le).compare_after w.p (by norm_num) h.1 hf
    have hk := nonneg_end w.h_pos
      (w.p.cont.sub (v.p.cont.mono (Icc_subset_Icc_right hh.le)))
      (fun x hx => sub_pos.mpr (hp x hx))
    change 0 ≤ w.p.speed w.h - v.p.speed w.h at hk
    rw [w.p_rest] at hk
    linarith only [hk, v.p.pos w.h ⟨w.h_pos, hh⟩]

theorem Match.equal_force {v : Flight W} {w : Flight V} (h : v.Match w) :
    ∃ x ∈ Ioo 0 (min v.h w.h), W x = V x := by
  obtain ⟨x, hx, hx'⟩ := h.not_ordered
  obtain ⟨y, hy, hy'⟩ := h.symm.not_ordered
  rw [min_comm] at hy
  exact isPreconnected_Ioo.intermediate_value₂ hx hy
    (v.continuous.mono (fun _ ht => ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩))
    (w.continuous.mono (fun _ ht => ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩)) hx' hy'

/-- Force order reverses at c. -/
structure Switch (v : Flight W) (w : Flight V) where
  c : ℝ
  pos : 0 < c
  left : c < v.h
  right : c < w.h
  before : ∀ x ∈ Ioo 0 c, V x < W x
  after : ∀ x ∈ Ioc c (min v.h w.h), W x < V x

theorem Switch.higher {v : Flight W} {w : Flight V} (s : Switch v w)
    (h : v.Match w) : w.h < v.h := by
  by_contra! hh
  have h₀ := h.initial_loss s.pos s.left.le s.right.le s.before
  have hf : ∀ x ∈ Ioo s.c v.h, W x < V x := fun x hx =>
    s.after x ⟨hx.1, le_min hx.2.le (hx.2.le.trans hh)⟩
  have hp := (v.p.restrict s.pos.le le_rfl).compare_before (w.p.restrict s.pos.le hh)
    le_rfl v.p_rest hf
  have hn := (v.n.restrict s.pos.le le_rfl).compare_before (w.n.restrict s.pos.le hh)
    (by norm_num) v.n_rest hf
  exact (v.loss_end w hh).not_gt (h₀.trans (v.loss_comparison w s.pos.le s.left le_rfl hh hp hn))

theorem Switch.initial_times {v : Flight W} {w : Flight V} (s : Switch v w)
    (h : v.Match w) : w.p.clock s.c < v.p.clock s.c ∧ w.n.clock s.c < v.n.clock s.c := by
  have hp := (v.p.restrict le_rfl s.left.le).compare_after (w.p.restrict le_rfl s.right.le)
    (by norm_num) h.1 s.before
  have hn := (v.n.restrict le_rfl s.left.le).compare_after (w.n.restrict le_rfl s.right.le)
    le_rfl h.2 s.before
  have hp' := (v.p.restrict le_rfl s.left.le).time_longer (w.p.restrict le_rfl s.right.le)
    s.pos hp
  have hn' := (v.n.restrict le_rfl s.left.le).time_longer (w.n.restrict le_rfl s.right.le)
    s.pos hn
  simpa only [Leg.restrict, v.p_zero, v.n_zero, w.p_zero, w.n_zero, sub_zero] using And.intro hp' hn'

end Flight

end FourCycles.Excursion
