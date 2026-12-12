module

public import FourCycles.ProjectionFloor
public import FourCycles.DoubleArea
public import FourCycles.NestAnnulus
public import FourCycles.ProjectionCap

@[expose] public section

/-!
# From profile slopes to physical uniqueness (§§6 and 7.3)

A slope test is only needed where the two forces agree. It compares
the branches on a pair including a possible equal-speed cut, and
applies to every fixed point of the common return between two cycles.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.DoubleParams

namespace Graph

variable {p : DoubleParams} {m : ℝ} (g : Graph p m)

theorem W_incr : StrictMonoOn g.W (Icc g.l m) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (g.Wc.mono (Icc_subset_Icc_right g.mark.2.le))
  rw [interior_Icc]
  intro t ht
  have h : t ∈ Ioo g.l g.h := ⟨ht.1, ht.2.trans g.mark.2⟩
  rw [(g.Wd h).deriv]
  have hp := g.lp.trans h.1
  have hr := g.below t ⟨ht.1.le, ht.2⟩
  have hf : 0 < p.force t := div_pos (mul_pos (sq_pos_of_pos (p.S_pos hp)) hr) (pow_pos hp _)
  exact div_pos (mul_pos hf (g.Wp h)) (g.Zp h)

theorem W_decr : StrictAntiOn g.W (Icc m g.h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (g.Wc.mono (Icc_subset_Icc_left g.mark.1.le))
  rw [interior_Icc]
  intro t ht
  have h : t ∈ Ioo g.l g.h := ⟨g.mark.1.trans ht.1, ht.2⟩
  rw [(g.Wd h).deriv]
  have hp := g.lp.trans h.1
  have hr := g.above t ⟨ht.1, ht.2.le⟩
  have hf : p.force t < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sq_pos_of_pos (p.S_pos hp)) hr) (pow_pos hp _)
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hf (g.Wp h)) (g.Zp h)

theorem W_nonneg {t : ℝ} (ht : t ∈ Icc g.l g.h) : 0 ≤ g.W t := by
  rcases ht.1.eq_or_lt with he | hl
  · rw [← he, g.Wl]
  rcases ht.2.eq_or_lt with he | hh
  · rw [he, g.Wh]
  exact (g.Wp ⟨hl, hh⟩).le

variable {g} {ε r x y : ℝ}

private theorem Leg.limit (v : g.Leg ε r x y) (ha : 0 < -ε * g.I r)
    (hr : r ∈ Icc x y) : Tendsto v.u (𝓝[>] 0) (𝓝 r) := by
  have h : ContinuousWithinAt v.u (Icc 0 (-ε * g.I r)) 0 :=
    v.inv.cont _ ⟨le_rfl, ha.le⟩
  have hh : Icc 0 (-ε * g.I r) ∈ 𝓝[>] 0 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT ha) Ioo_subset_Icc_self
  have hl := h.tendsto.mono_left (nhdsWithin_le_of_mem hh)
  rwa [v.initial hr] at hl

private theorem initial_left (v : g.Leg ε r x r) (w : g.Leg ε r r y)
    (hr : r < m) (hy : r ≤ y) (ha : 0 < -ε * g.I r) :
    ∀ t ∈ Ioo 0 (-ε * g.I r), ∃ s ∈ Ioo 0 t, g.W (v.u s) < g.W (w.u s) := by
  intro t ht
  have hl := (w.limit ha ⟨le_rfl, hy⟩).eventually (eventually_lt_nhds hr)
  have hv : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 t := Ioo_mem_nhdsGT ht.1
  obtain ⟨s, hs, hs'⟩ := (hv.and hl).exists
  have hi : s ∈ Ioo 0 (-ε * g.I r) := ⟨hs.1, hs.2.trans ht.2⟩
  have he := (v.inv.interior hi).2.trans (w.inv.interior hi).1
  exact ⟨s, hs, g.W_incr ⟨(v.interior hi).1.le, (he.trans hs').le⟩
    ⟨(w.interior hi).1.le, hs'.le⟩ he⟩

private theorem initial_right (v : g.Leg ε r x r) (w : g.Leg ε r r y)
    (hr : m < r) (hx : x ≤ r) (ha : 0 < -ε * g.I r) :
    ∀ t ∈ Ioo 0 (-ε * g.I r), ∃ s ∈ Ioo 0 t, g.W (w.u s) < g.W (v.u s) := by
  intro t ht
  have hl := (v.limit ha ⟨hx, le_rfl⟩).eventually (eventually_gt_nhds hr)
  have hv : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 t := Ioo_mem_nhdsGT ht.1
  obtain ⟨s, hs, hs'⟩ := (hv.and hl).exists
  have hi : s ∈ Ioo 0 (-ε * g.I r) := ⟨hs.1, hs.2.trans ht.2⟩
  have he := (v.inv.interior hi).2.trans (w.inv.interior hi).1
  exact ⟨s, hs, g.W_decr ⟨hs'.le, (v.interior hi).2.le⟩
    ⟨(hs'.trans he).le, (w.interior hi).2.le⟩ he⟩

private theorem compare {x' y' : ℝ} (v : g.Leg ε r x y) (w : g.Leg ε r x' y')
    (hp : p.regular) (hs : ε ^ 2 = 1) (ha : 0 < -ε * g.I r)
    (hQ : ∀ z ∈ Ioo x y, 0 < ε * p.D z)
    (hi : ∀ t ∈ Ioo 0 (-ε * g.I r), ∃ s ∈ Ioo 0 t, g.W (v.u s) < g.W (w.u s))
    (he : g.W (v.u (-ε * g.I r)) ≤ g.W (w.u (-ε * g.I r)))
    (test : ∀ z ∈ Ioo x y, ∀ u ∈ Ioo x' y', p.D u = p.D z →
      0 < p.slope u ∧ p.slope z < p.slope u) :
    (w.segment hp hs).duration < (v.segment hp hs).duration := by
  have hn : ε ≠ 0 := by intro h; simp [h] at hs
  apply Width.Segment.duration_lt _ _ ha
  apply Width.Segment.lt_of_slope _ _ (fun t ht => hQ _ (v.inv.interior ht)) hi he
  intro t ht _ h
  exact test _ (v.inv.interior ht) _ (w.inv.interior ht) (mul_left_cancel₀ hn h)

theorem Low.attracts (h : g.Low y) (hp : p.regular) (hm : 1 < m)
    (htest : ∀ z ∈ Ioo g.l 1, ∀ u ∈ Ioo 1 y, p.D u = p.D z →
      0 < p.slope u ∧ p.slope z < p.slope u) : g.τ y < g.τ g.l := by
  obtain ⟨⟨e⟩, ⟨i⟩⟩ := h.legs
  have ha : 0 < -(1 : ℝ) * g.I 1 := by
    simpa only [neg_one_mul, neg_pos] using g.I_low hp.1 ⟨h.start, h.stop.trans_le h.top⟩
  have hQ (z : ℝ) (hz : z ∈ Ioo g.l 1) : 0 < (1 : ℝ) * p.D z := by
    rw [one_mul]
    exact mul_pos (p.S_pos (g.lp.trans hz.1))
      (div_pos (g.below z ⟨hz.1.le, hz.2.trans hm⟩) (p.A_low hp.1 hz.2))
  have h₁ := e.initial ⟨h.start.le, le_rfl⟩
  have h₂ := i.initial ⟨le_rfl, h.stop.le⟩
  have h₃ := e.terminal ⟨le_rfl, h.start.le⟩ g.Il
  have h₄ := i.terminal ⟨h.stop.le, le_rfl⟩ h.balance
  have hd := compare e i hp (by norm_num) ha hQ (initial_left e i hm h.stop.le ha)
    (by rw [h₃, h₄, g.Wl]; exact g.W_nonneg ⟨(h.start.trans h.stop).le, h.top⟩) htest
  simp only [Width.Segment.duration, Leg.segment, h₁, h₂, h₃, h₄] at hd
  linarith only [hd]

theorem High.attracts (h : g.High x) (hp : p.regular) (hm : m < p.K)
    (htest : ∀ z ∈ Ioo p.K g.h, ∀ u ∈ Ioo x p.K, p.D u = p.D z →
      0 < p.slope u ∧ p.slope z < p.slope u) : g.τ g.h < g.τ x := by
  obtain ⟨⟨e⟩, ⟨i⟩⟩ := h.legs
  have ha : 0 < -(-1 : ℝ) * g.I p.K := by
    simpa only [neg_neg, one_mul] using g.I_high hp.1 ⟨h.bot.trans_lt h.start, h.stop⟩
  have hQ (z : ℝ) (hz : z ∈ Ioo p.K g.h) : 0 < (-1 : ℝ) * p.D z := by
    rw [neg_one_mul, neg_pos]
    exact mul_neg_of_pos_of_neg (p.S_pos (zero_lt_one.trans (hp.1.trans hz.1)))
      (div_neg_of_neg_of_pos (g.above z ⟨hm.trans hz.1, hz.2.le⟩) (p.A_high hp.1 hz.1))
  have h₁ := e.initial ⟨le_rfl, h.stop.le⟩
  have h₂ := i.initial ⟨h.start.le, le_rfl⟩
  have h₃ := e.terminal ⟨h.stop.le, le_rfl⟩ g.Ih
  have h₄ := i.terminal ⟨le_rfl, h.start.le⟩ h.balance
  have hd := compare e i hp (by norm_num) ha hQ (initial_right i e hm h.start.le ha)
    (by rw [h₃, h₄, g.Wh]; exact g.W_nonneg ⟨h.bot, (h.start.trans h.stop).le⟩) htest
  simp only [Width.Segment.duration, Leg.segment, h₁, h₂, h₃, h₄] at hd
  linarith only [hd]

theorem Low.repels (h : g.Low g.h) (hp : p.regular) (hm : m < 1)
    (htest : ∀ z ∈ Ioo 1 g.h, ∀ u ∈ Ioo g.l 1, p.D u = p.D z →
      0 < p.slope u ∧ p.slope z < p.slope u) : 0 < g.exponent := by
  obtain ⟨⟨e⟩, ⟨i⟩⟩ := h.legs
  have ha : 0 < -(1 : ℝ) * g.I 1 := by
    simpa only [neg_one_mul, neg_pos] using g.I_low hp.1 ⟨h.start, h.stop⟩
  have hQ (z : ℝ) (hz : z ∈ Ioo 1 g.h) : 0 < (1 : ℝ) * p.D z := by
    rw [one_mul]
    exact mul_pos (p.S_pos (zero_lt_one.trans hz.1))
      (div_pos_of_neg_of_neg (g.above z ⟨hm.trans hz.1, hz.2.le⟩)
        (p.A_middle ⟨hz.1, hz.2.trans_le h.cap⟩))
  have h₁ := e.initial ⟨h.start.le, le_rfl⟩
  have h₂ := i.initial ⟨le_rfl, h.stop.le⟩
  have h₃ := e.terminal ⟨le_rfl, h.start.le⟩ g.Il
  have h₄ := i.terminal ⟨h.stop.le, le_rfl⟩ g.Ih
  have hd := compare i e hp (by norm_num) ha hQ (initial_right e i hm h.start.le ha)
    (by rw [h₃, h₄, g.Wl, g.Wh]) htest
  simp only [Width.Segment.duration, Leg.segment, h₁, h₂, h₃, h₄] at hd
  unfold exponent
  linarith only [hd]

theorem High.repels (h : g.High g.l) (hp : p.regular) (hm : p.K < m)
    (htest : ∀ z ∈ Ioo g.l p.K, ∀ u ∈ Ioo p.K g.h, p.D u = p.D z →
      0 < p.slope u ∧ p.slope z < p.slope u) : 0 < g.exponent := by
  obtain ⟨⟨e⟩, ⟨i⟩⟩ := h.legs
  have ha : 0 < -(-1 : ℝ) * g.I p.K := by
    simpa only [neg_neg, one_mul] using g.I_high hp.1 ⟨h.start, h.stop⟩
  have hQ (z : ℝ) (hz : z ∈ Ioo g.l p.K) : 0 < (-1 : ℝ) * p.D z := by
    rw [neg_one_mul, neg_pos]
    exact mul_neg_of_pos_of_neg (p.S_pos (g.lp.trans hz.1))
      (div_neg_of_pos_of_neg (g.below z ⟨hz.1.le, hz.2.trans hm⟩)
        (p.A_middle ⟨h.floor.trans_lt hz.1, hz.2⟩))
  have h₁ := e.initial ⟨le_rfl, h.stop.le⟩
  have h₂ := i.initial ⟨h.start.le, le_rfl⟩
  have h₃ := e.terminal ⟨h.stop.le, le_rfl⟩ g.Ih
  have h₄ := i.terminal ⟨le_rfl, h.start.le⟩ g.Il
  have hd := compare i e hp (by norm_num) ha hQ (initial_left i e hm h.stop.le ha)
    (by rw [h₃, h₄, g.Wl, g.Wh]) htest
  simp only [Width.Segment.duration, Leg.segment, h₁, h₂, h₃, h₄] at hd
  unfold exponent
  linarith only [hd]

end Graph

open Perko.Chart

variable (p : DoubleParams)

/-- The geometric cap is available whenever the index is negative. -/
def Graph.capped {p : DoubleParams} {m : ℝ} (g : Graph p m) : Prop :=
  p.q < 0 → -p.q * g.h < (1 - p.q) * p.K

/-- Both projection bounds, each in its applicable index range. -/
def Graph.confined {p : DoubleParams} {m : ℝ} (g : Graph p m) : Prop :=
  g.capped ∧ (1/2 < p.q → 2*p.q-1 < (2*p.q+1)*g.l)

theorem graph_of_upper_confined (hp : p.regular) (L : Loop p.chart.field) {m : Plane}
    (hpos : 0 < m.2) (hm : Surrounds (range L.z) m) (he : p.chart.field.eval m = 0) :
    ∃ s : frame.Span L, ∃ g : Graph p m.2, g.confined ∧
      g.exponent = ∫ t in s.a..s.c, p.chart.field.trace (L.z t) := by
  have hy : ∀ t, 0 < (L.z t).2 := by
    rcases half_plane L with hy | hy
    · exact hy
    obtain ⟨t, ht⟩ := (frame.surrounds_level hm).2
    simp only [height] at ht
    exact ((hy t).not_gt (hpos.trans ht)).elim
  obtain ⟨s⟩ := frame.nonempty_span L p.chart.hor_T
  obtain ⟨g,hl,hh,hd⟩ := p.graph_of_span hp L s hy hm he
  refine ⟨s,g,⟨fun hq => ?_, fun hq => ?_⟩,hd⟩
  · rw [hh]
    exact projection_cap hp hq L hy s.b
  rw [hl]
  exact projection_floor hp hq L hy s.a

theorem graph_of_nest_confined (hp : p.regular) {m : Plane} (hpos : 0 < m.2)
    {Γ : Orbit} (hc : Γ ∈ p.field.nest m) : ∃ g : Graph p m.2, g.confined := by
  obtain ⟨z,hz,hz',⟨T,hT,ht⟩,he⟩ := hc.1.1
  let L : Loop p.chart.field := ⟨z,hz,hz',T,hT,ht⟩
  obtain ⟨_,g,hs,_⟩ := p.graph_of_upper_confined hp L hpos (he.symm ▸ hc.2.2) hc.2.1
  exact ⟨g,hs⟩

/-- A graph computes the derivative on the very same section at
every intervening fixed point, including a possibly neutral one. -/
theorem graph_of_match_confined (hp : p.regular) {m : Plane} (hm : 0 < m.2)
    (he : p.field.eval m = 0) (A : Annulus p.field m) {x : ℝ}
    (hx : x ∈ Icc A.a A.b) (hfix : rayReturn p.field m x = x) :
    ∃ g : Graph p m.2, g.confined ∧ deriv (rayReturn p.field m) x = Real.exp g.exponent := by
  obtain ⟨L,⟨t,ht⟩,hno,hd⟩ := A.fixed_loop he hx hfix
  have hmc : Surrounds (range L.z) m := by
    apply frame.projected_enclosed p.chart.hor_T L he
    exact ⟨t, by simp [ht, launch]⟩
  obtain ⟨s,g,hg,hg'⟩ := p.graph_of_upper_confined hp L hm hmc he
  refine ⟨g,hg,?_⟩
  rw [hg', span_integral_eq s hno]
  exact hd

/-- A common strict multiplier sign implies physical uniqueness. -/
theorem unique_of_sign_confined (hp : p.regular) {m : Plane} (hm : 0 < m.2) (ε : ℝ)
    (sign : ∀ g : Graph p m.2, g.confined → 0 < ε * g.exponent) :
    (p.field.nest m).Subsingleton := by
  intro Γ hΓ Λ hΛ
  by_contra! hne
  obtain ⟨A⟩ := nest_annulus (F := p.field) p.chart.hor_T hΓ hΛ hne
  have he := hΓ.2.1
  let P := rayReturn p.field m
  let d := fun x : ℝ => ε * (P x - x)
  have ha : P A.a = A.a := A.endpoint ⟨le_rfl,A.ab.le⟩ A.left
  have hb : P A.b = A.b := A.endpoint ⟨A.ab.le,le_rfl⟩ A.right
  have hd (x : ℝ) (hx : x ∈ Icc A.a A.b) : HasDerivAt d (ε * (deriv P x - 1)) x :=
    (((A.regular he hx).1.differentiableAt.hasDerivAt).sub (hasDerivAt_id' x)).const_mul ε
  have hε : ε ≠ 0 := by
    obtain ⟨g,hg⟩ := p.graph_of_nest_confined hp hm hΓ
    exact left_ne_zero_of_mul (sign g hg).ne'
  have hcross (x : ℝ) (hx : x ∈ Icc A.a A.b) (h : d x = 0) : 0 < deriv d x := by
    have hf : P x = x := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hε)
    obtain ⟨g,hg,hmul⟩ := p.graph_of_match_confined hp hm he A hx hf
    rw [(hd x hx).deriv, show deriv P x = _ from hmul]
    rcases mul_pos_iff.mp (sign g hg) with h | h
    · exact mul_pos h.1 (sub_pos.mpr (Real.one_lt_exp_iff.mpr h.2))
    · exact mul_pos_of_neg_of_neg h.1 (sub_neg.mpr (Real.exp_lt_one_iff.mpr h.2))
  have H := Excursion.upcross (f := d) A.ab (fun x hx => (hd x hx).differentiableAt)
    hcross (by simp [d,ha])
  simp [d,hb] at H

theorem graph_of_upper (hp : p.regular) (L : Loop p.chart.field) {m : Plane}
    (hpos : 0 < m.2) (hm : Surrounds (range L.z) m) (he : p.chart.field.eval m = 0) :
    ∃ s : frame.Span L, ∃ g : Graph p m.2, g.capped ∧
      g.exponent = ∫ t in s.a..s.c, p.chart.field.trace (L.z t) := by
  obtain ⟨s,g,hg,h'⟩ := p.graph_of_upper_confined hp L hpos hm he
  exact ⟨s,g,hg.1,h'⟩

theorem graph_of_nest (hp : p.regular) {m : Plane} (hpos : 0 < m.2)
    {Γ : Orbit} (hc : Γ ∈ p.field.nest m) : ∃ g : Graph p m.2, g.capped := by
  obtain ⟨g,hg⟩ := p.graph_of_nest_confined hp hpos hc
  exact ⟨g,hg.1⟩

theorem graph_of_match (hp : p.regular) {m : Plane} (hm : 0 < m.2)
    (he : p.field.eval m = 0) (A : Annulus p.field m) {x : ℝ}
    (hx : x ∈ Icc A.a A.b) (hfix : rayReturn p.field m x = x) :
    ∃ g : Graph p m.2, g.capped ∧ deriv (rayReturn p.field m) x = Real.exp g.exponent := by
  obtain ⟨g,hg,h⟩ := p.graph_of_match_confined hp hm he A hx hfix
  exact ⟨g,hg.1,h⟩

theorem unique_of_sign (hp : p.regular) {m : Plane} (hm : 0 < m.2) (ε : ℝ)
    (sign : ∀ g : Graph p m.2, g.capped → 0 < ε * g.exponent) :
    (p.field.nest m).Subsingleton := by
  exact p.unique_of_sign_confined hp hm ε (fun g hg => sign g hg.1)

end FourCycles.DoubleParams
