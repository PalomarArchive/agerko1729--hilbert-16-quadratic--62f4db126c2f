module

public import FourCycles.DoubleArea

@[expose] public section

/-!
# Unit-damping height and comparison with a cut (§6)

A height traversal may terminate at an equal-speed cut or at a
damping zero. Only the open height interval is needed to exclude
an ordered pair of forces.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.DoubleParams.Graph

variable {p : DoubleParams} {m : ℝ} (g : Graph p m)

/-- A piece of the physical graph read in unit-damping height. -/
structure Track (ε r x y : ℝ) where
  h : ℝ
  hp : 0 < h
  u : ℝ → ℝ
  uc : ContinuousOn u (Icc 0 h)
  in_graph : MapsTo u (Icc 0 h) (Icc g.l g.h)
  in_pair : MapsTo u (Ioo 0 h) (Ioo x y)
  interior : MapsTo u (Ioo 0 h) (Ioo g.l g.h)
  ud : ∀ s ∈ Ioo 0 h, HasDerivAt u (-ε / p.Fd (u s)) s
  away : ∀ s ∈ Ioo 0 h, p.A (u s) ≠ 0
  height : ∀ s ∈ Icc 0 h, ε * (p.F r - p.F (u s)) = s
  initial : u 0 = r
  balance : g.I (u h) = 0

variable {g} {ε r x y : ℝ}

theorem Leg.track (v : g.Leg ε r x y) (hp : p.regular) (hs : ε ^ 2 = 1)
    (ha : 0 < -ε * g.I r) (hr : r ∈ Icc x y) {z : ℝ} (hz : z ∈ Icc x y)
    (hI : g.I z = 0) : ∃ w : g.Track ε r x y, w.u w.h = z := by
  let a := -ε * g.I r
  let s := v.segment hp hs
  have hm : StrictMonoOn s.α (Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) s.αc
    rw [interior_Icc]
    intro t ht
    rw [(s.αd t ht).deriv]
    exact one_div_pos.mpr (s.Wp t ht)
  have he : s.α 0 = 0 := by simp only [s, Leg.segment, v.initial hr, sub_self, mul_zero]
  let h := s.α a
  have hh : 0 < h := he ▸ hm ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha
  obtain ⟨w⟩ : Nonempty (Pullback s.α 0 a 0 h) := Pullback.of_mono ha.le s.αc hm he rfl
  have w₀ : w.x 0 = 0 := (congrArg w.x he.symm).trans (w.left _ ⟨le_rfl,ha.le⟩)
  have w₁ : w.x h = a := w.left _ ⟨ha.le,le_rfl⟩
  have hz' : (v.u ∘ w.x) h = z := by rw [Function.comp_apply, w₁, v.terminal hz hI]
  refine ⟨⟨h,hh,v.u ∘ w.x,v.inv.cont.comp w.cont w.closed,
    v.closed.comp w.closed, v.inv.interior.comp w.interior, v.interior.comp w.interior,
    ?_, fun t ht => v.away _ (v.inv.interior (w.interior ht)), fun t ht => w.right t ht,
    by rw [Function.comp_apply, w₀, v.initial hr], by rw [hz', hI]⟩, hz'⟩
  intro t ht
  have hu := w.interior ht
  have hw : 0 < s.W (w.x t) := s.Wp _ hu
  have hd := w.deriv ht (s.αd _ hu) (one_div_ne_zero hw.ne')
  simp only [one_div, inv_inv] at hd
  refine ((v.ud hs hu).comp t hd).congr_deriv ?_
  change -ε / (p.Fd (v.u (w.x t)) * s.W (w.x t)) * s.W (w.x t) = -ε / p.Fd (v.u (w.x t))
  field_simp [v.Fd_ne hu]

namespace Track

variable (v : g.Track ε r x y)

def Q (t : ℝ) := ε * p.D (v.u t)
def loss (t : ℝ) := -ε * g.I (v.u t)

theorem Fd_ne {t : ℝ} (ht : t ∈ Ioo 0 v.h) : p.Fd (v.u t) ≠ 0 :=
  div_ne_zero (mul_ne_zero (v.away t ht) (p.S_pos (g.lp.trans (v.interior ht).1)).ne')
    (pow_ne_zero _ (g.lp.trans (v.interior ht).1).ne')

theorem Qd (hp : p.regular) (hs : ε ^ 2 = 1) {t : ℝ} (ht : t ∈ Ioo 0 v.h) :
    HasDerivAt v.Q (p.slope (v.u t)) t := by
  have h := p.away (v.away t ht)
  have hd := p.D_deriv hp (g.lp.trans (v.interior ht).1) h.1 h.2
  refine ((hd.comp t (v.ud t ht)).const_mul ε).congr_deriv ?_
  field_simp [v.Fd_ne ht]
  rw [hs, one_mul]

theorem loss_cont : ContinuousOn v.loss (Icc 0 v.h) :=
  continuousOn_const.mul (g.Ic.comp v.uc v.in_graph)

theorem loss_deriv (hs : ε ^ 2 = 1) {t : ℝ} (ht : t ∈ Ioo 0 v.h) :
    HasDerivAt v.loss (-g.W (v.u t)) t := by
  refine (((g.Id (v.interior ht)).comp t (v.ud t ht)).const_mul (-ε)).congr_deriv ?_
  field_simp [v.Fd_ne ht]
  rw [hs, one_mul]

theorem loss_nonneg (hs : ε ^ 2 = 1) {t : ℝ} (ht : t ∈ Icc 0 v.h) : 0 ≤ v.loss t := by
  have hd : StrictAntiOn v.loss (Icc 0 v.h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) v.loss_cont
    rw [interior_Icc]
    intro y hy
    rw [(v.loss_deriv hs hy).deriv]
    exact neg_neg_of_pos (g.Wp (v.interior hy))
  have hh := hd.antitoneOn ht ⟨v.hp.le,le_rfl⟩ ht.2
  simpa only [loss, v.balance, mul_zero] using hh

/-- The two signed clocks yield ordinary legs in positive elapsed time. -/
def leg (b : Branch p g.l g.h) (σ : ℝ) (hs : ε ^ 2 = 1) (hh : σ ^ 2 = 1)
    (hb : ∀ t ∈ Ioo g.l g.h, 0 < σ * b.v t) : Excursion.Leg 0 v.h (σ * ε) v.Q where
  speed t := σ * b.v (v.u t)
  clock t := σ * ε * (b.τ (v.u t) - b.τ r)
  cont := continuousOn_const.mul (b.vc.comp v.uc v.in_graph)
  ctime := continuousOn_const.mul ((b.tc.comp v.uc v.in_graph).sub continuousOn_const)
  pos t ht := hb _ (v.interior ht)
  energy t ht := by
    have hw := right_ne_zero_of_mul (hb _ (v.interior ht)).ne'
    have h := p.away (v.away t ht)
    have hd := ((b.vd _ (v.interior ht)).comp t (v.ud t ht)).const_mul σ
    refine ((hd.pow 2).div_const 2).congr_deriv ?_
    dsimp only [Q, Function.comp_apply]
    rw [p.force_eq h.1 h.2]
    field_simp [v.Fd_ne ht]
    ring_nf
    rw [hh]
    ring
  time t ht := by
    have hw := right_ne_zero_of_mul (hb _ (v.interior ht)).ne'
    have hn := left_ne_zero_of_mul (hb _ (v.interior ht)).ne'
    have hd := ((b.td _ (v.interior ht)).comp t (v.ud t ht)).sub_const (b.τ r)
    refine (hd.const_mul (σ * ε)).congr_deriv ?_
    field_simp [v.Fd_ne ht]
    rw [hh,hs,one_mul]

variable {x' y' : ℝ} (w : g.Track ε r x' y')

theorem match_F (hs : ε ^ 2 = 1) {t : ℝ} (ht : t ∈ Icc 0 (min v.h w.h)) :
    p.F (v.u t) = p.F (w.u t) := by
  have hn : ε ≠ 0 := by intro he; simp [he] at hs
  have hv := v.height t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hw := w.height t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  linarith only [mul_left_cancel₀ hn (hv.trans hw.symm)]

theorem width_lt (hs : ε ^ 2 = 1)
    (hf : ∀ t ∈ Ioo 0 (min v.h w.h), w.Q t < v.Q t) :
    ∀ t ∈ Ioo 0 (min v.h w.h), g.W (v.u t) < g.W (w.u t) := by
  have h (b : Branch p g.l g.h) (σ : ℝ) (hh : σ ^ 2 = 1)
      (hb : ∀ t ∈ Ioo g.l g.h, 0 < σ * b.v t) :
      ∀ t ∈ Ioo 0 (min v.h w.h), σ * b.v (v.u t) < σ * b.v (w.u t) := by
    have hc : σ * ε ≤ 1 := by
      have he : (σ * ε)^2 = 1 := by rw [mul_pow, hh, hs, one_mul]
      nlinarith only [he]
    let i := (v.leg b σ hs hh hb).restrict le_rfl (min_le_left v.h w.h)
    let e := (w.leg b σ hs hh hb).restrict le_rfl (min_le_right v.h w.h)
    have h₀ : i.speed 0 = e.speed 0 := by
      simp only [i,e,Excursion.Leg.restrict,leg,v.initial,w.initial]
    exact i.compare_after e hc h₀ hf
  intro t ht
  have hi := h g.u 1 (by norm_num) (fun z hz => by rw [one_mul]; exact g.pos z hz) t ht
  have he := h g.d (-1) (by norm_num)
    (fun z hz => by rw [neg_one_mul,neg_pos]; exact g.neg z hz) t ht
  unfold W
  linarith only [hi,he]

/-- The smaller-force side cannot end at rest if it has smaller
force at every equal height. The other side may end at a cut. -/
theorem not_ordered (hs : ε ^ 2 = 1) (he : g.W (w.u w.h) = 0) :
    ∃ t ∈ Ioo 0 (min v.h w.h), v.Q t ≤ w.Q t := by
  by_contra! hf
  have hw := v.width_lt w hs hf
  rcases le_or_gt v.h w.h with hh | hh
  · rw [min_eq_left hh] at hw
    have h : StrictMonoOn (v.loss - w.loss) (Icc 0 v.h) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (v.loss_cont.sub (w.loss_cont.mono (Icc_subset_Icc_right hh)))
      rw [interior_Icc]
      intro y hy
      change 0 < deriv (v.loss - w.loss) y
      rw [((v.loss_deriv hs hy).sub (w.loss_deriv hs ⟨hy.1,hy.2.trans_le hh⟩)).deriv]
      linarith only [hw y hy]
    have h' := h ⟨le_rfl,v.hp.le⟩ ⟨v.hp.le,le_rfl⟩ v.hp
    have hb := w.loss_nonneg hs ⟨v.hp.le,hh⟩
    simp only [Pi.sub_apply,loss,v.initial,w.initial,v.balance,mul_zero,sub_self] at h'
    exact hb.not_gt (sub_pos.mp h')
  · rw [min_eq_right hh.le] at hw
    have h := Excursion.nonneg_end w.hp
      ((g.Wc.comp w.uc w.in_graph).sub
        ((g.Wc.comp v.uc v.in_graph).mono (Icc_subset_Icc_right hh.le)))
      (fun t ht => sub_pos.mpr (hw t ht))
    change 0 ≤ g.W (w.u w.h) - g.W (v.u w.h) at h
    rw [he] at h
    exact (g.Wp (v.interior ⟨w.hp,hh⟩)).not_ge (sub_nonneg.mp h)

end Track

theorem Low.tracks (h : g.Low y) (hp : p.regular) :
    ∃ e : g.Track 1 1 g.l 1, ∃ i : g.Track 1 1 1 y,
      e.u e.h = g.l ∧ i.u i.h = y := by
  obtain ⟨⟨e⟩,⟨i⟩⟩ := h.legs
  have ha : 0 < -(1 : ℝ) * g.I 1 := by
    simpa only [neg_one_mul, neg_pos] using g.I_low hp.1 ⟨h.start, h.stop.trans_le h.top⟩
  obtain ⟨v, hv⟩ := e.track hp (by norm_num) ha ⟨h.start.le,le_rfl⟩ ⟨le_rfl,h.start.le⟩ g.Il
  obtain ⟨w, hw⟩ := i.track hp (by norm_num) ha ⟨le_rfl,h.stop.le⟩ ⟨h.stop.le,le_rfl⟩ h.balance
  exact ⟨v,w,hv,hw⟩

theorem High.tracks (h : g.High x) (hp : p.regular) :
    ∃ e : g.Track (-1) p.K p.K g.h, ∃ i : g.Track (-1) p.K x p.K,
      e.u e.h = g.h ∧ i.u i.h = x := by
  obtain ⟨⟨e⟩,⟨i⟩⟩ := h.legs
  have ha : 0 < -(-1 : ℝ) * g.I p.K := by
    simpa only [neg_neg, one_mul] using g.I_high hp.1 ⟨h.bot.trans_lt h.start, h.stop⟩
  obtain ⟨v, hv⟩ := e.track hp (by norm_num) ha ⟨le_rfl,h.stop.le⟩ ⟨h.stop.le,le_rfl⟩ g.Ih
  obtain ⟨w, hw⟩ := i.track hp (by norm_num) ha ⟨h.start.le,le_rfl⟩ ⟨le_rfl,h.start.le⟩ h.balance
  exact ⟨v,w,hv,hw⟩

theorem Low.force (h : g.Low y) (hp : p.regular) :
    ∃ u ∈ Ioo 1 y, ∃ z ∈ Ioo g.l 1, p.F u = p.F z ∧ p.D u ≤ p.D z := by
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  obtain ⟨t,ht,ht'⟩ := i.not_ordered e (by norm_num) (by rw [he,g.Wl])
  exact ⟨i.u t,i.in_pair ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,
    e.u t,e.in_pair ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩,
    i.match_F e (by norm_num) (Ioo_subset_Icc_self ht), by simpa only [Track.Q,one_mul] using ht'⟩

theorem High.force (h : g.High x) (hp : p.regular) :
    ∃ u ∈ Ioo x p.K, ∃ z ∈ Ioo p.K g.h, p.F u = p.F z ∧ p.D z ≤ p.D u := by
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  obtain ⟨t,ht,ht'⟩ := i.not_ordered e (by norm_num) (by rw [he,g.Wh])
  exact ⟨i.u t,i.in_pair ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,
    e.u t,e.in_pair ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩,
    i.match_F e (by norm_num) (Ioo_subset_Icc_self ht),
    by simpa only [Track.Q,neg_one_mul,neg_le_neg_iff] using ht'⟩

theorem Track.equal_force {x' y' : ℝ} (i : g.Track ε r x y) (e : g.Track ε r x' y')
    (hp : p.regular) (hs : ε ^ 2 = 1) (hi : g.W (i.u i.h) = 0) (he : g.W (e.u e.h) = 0) :
    ∃ t ∈ Ioo 0 (min i.h e.h), p.D (i.u t) = p.D (e.u t) := by
  obtain ⟨s,h₁,h₂⟩ := i.not_ordered e hs he
  obtain ⟨t,h₃,h₄⟩ := e.not_ordered i hs hi
  rw [min_comm] at h₃
  have hn : ε ≠ 0 := by intro h; simp [h] at hs
  obtain ⟨u,hu,h⟩ := isPreconnected_Ioo.intermediate_value₂ h₁ h₃
    (fun _ ht => (i.Qd hp hs ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩).continuousAt.continuousWithinAt)
    (fun _ ht => (e.Qd hp hs ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩).continuousAt.continuousWithinAt)
    h₂ h₄
  exact ⟨u,hu,mul_left_cancel₀ hn h⟩

theorem Low.equal_force (h : g.Low g.h) (hp : p.regular) :
    ∃ u ∈ Ioo 1 g.h, ∃ z ∈ Ioo g.l 1, p.F u = p.F z ∧ p.D u = p.D z := by
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  obtain ⟨t,ht,ht'⟩ := i.equal_force e hp (by norm_num) (by rw [hi,g.Wh]) (by rw [he,g.Wl])
  exact ⟨i.u t,i.in_pair ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,
    e.u t,e.in_pair ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩,
    i.match_F e (by norm_num) (Ioo_subset_Icc_self ht), ht'⟩

theorem High.equal_force (h : g.High g.l) (hp : p.regular) :
    ∃ u ∈ Ioo g.l p.K, ∃ z ∈ Ioo p.K g.h, p.F u = p.F z ∧ p.D u = p.D z := by
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  obtain ⟨t,ht,ht'⟩ := i.equal_force e hp (by norm_num) (by rw [hi,g.Wl]) (by rw [he,g.Wh])
  exact ⟨i.u t,i.in_pair ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,
    e.u t,e.in_pair ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩,
    i.match_F e (by norm_num) (Ioo_subset_Icc_self ht), ht'⟩

end FourCycles.DoubleParams.Graph
