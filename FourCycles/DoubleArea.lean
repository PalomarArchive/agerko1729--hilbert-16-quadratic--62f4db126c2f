module

public import FourCycles.DoubleGraph
public import FourCycles.Width

@[expose] public section

/-!
# Equal-speed cuts and the common area (§6)

I is half the difference of the squared physical speeds. Its
monotonicity partitions each periodic orbit into one or two balanced
pairs. On the low pair the area is I − I(1), and on the high pair
it is I(K) − I. The terminal value is shared across the pair.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

theorem Fd_pos {y : ℝ} (hy : 0 < y) (h : 0 < p.A y) : 0 < p.Fd y :=
  div_pos (mul_pos h (p.S_pos hy)) (pow_pos hy _)

theorem Fd_neg {y : ℝ} (hy : 0 < y) (h : p.A y < 0) : p.Fd y < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (p.S_pos hy)) (pow_pos hy _)

theorem A_middle {y : ℝ} (h : y ∈ Ioo 1 p.K) : p.A y < 0 :=
  mul_neg_of_pos_of_neg (sub_pos.mpr h.1) (sub_neg.mpr h.2)

theorem A_low (hk : 1 < p.K) {y : ℝ} (hy : y < 1) : 0 < p.A y :=
  mul_pos_of_neg_of_neg (sub_neg.mpr hy) (sub_neg.mpr (hy.trans hk))

theorem A_high (hk : 1 < p.K) {y : ℝ} (hy : p.K < y) : 0 < p.A y :=
  mul_pos (sub_pos.mpr (hk.trans hy)) (sub_pos.mpr hy)

theorem away {y : ℝ} (hn : p.A y ≠ 0) : y ≠ 1 ∧ y ≠ p.K := by
  constructor <;> intro he <;> simp [A, he] at hn

namespace Graph

variable {p} {m : ℝ} (g : Graph p m)

theorem Idecr {x y : ℝ} (hl : g.l ≤ x) (hh : y ≤ g.h)
    (hp : ∀ s ∈ Ioo x y, 0 < p.A s) : StrictAntiOn g.I (Icc x y) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (g.Ic.mono (Icc_subset_Icc hl hh))
  rw [interior_Icc]
  intro t ht
  have hy : t ∈ Ioo g.l g.h := ⟨hl.trans_lt ht.1, ht.2.trans_le hh⟩
  rw [(g.Id hy).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (p.Fd_pos (g.lp.trans hy.1) (hp t ht))) (g.Wp hy)

theorem Iincr {x y : ℝ} (hl : g.l ≤ x) (hh : y ≤ g.h)
    (ha : 1 ≤ x) (hb : y ≤ p.K) : StrictMonoOn g.I (Icc x y) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (g.Ic.mono (Icc_subset_Icc hl hh))
  rw [interior_Icc]
  intro t ht
  have hy : t ∈ Ioo g.l g.h := ⟨hl.trans_lt ht.1, ht.2.trans_le hh⟩
  rw [(g.Id hy).deriv]
  exact mul_pos (neg_pos.mpr (p.Fd_neg (g.lp.trans hy.1)
    (p.A_middle ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩))) (g.Wp hy)

theorem activity (hk : 1 < p.K) : 1 ∈ Ioo g.l g.h ∨ p.K ∈ Ioo g.l g.h := by
  have hneg : ¬ StrictAntiOn g.I (Icc g.l g.h) := fun h => by
    simpa using h ⟨le_rfl, g.lh.le⟩ ⟨g.lh.le, le_rfl⟩ g.lh
  have hpos : ¬ StrictMonoOn g.I (Icc g.l g.h) := fun h => by
    simpa using h ⟨le_rfl, g.lh.le⟩ ⟨g.lh.le, le_rfl⟩ g.lh
  rcases lt_or_ge g.l 1 with h | h
  · rcases lt_or_ge 1 g.h with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact (hneg (g.Idecr le_rfl le_rfl (fun t ht => p.A_low hk (ht.2.trans_le h')))).elim
  rcases lt_or_ge g.l p.K with h' | h'
  · rcases lt_or_ge p.K g.h with h'' | h''
    · exact Or.inr ⟨h', h''⟩
    · exact (hpos (g.Iincr le_rfl le_rfl h h'')).elim
  · exact (hneg (g.Idecr le_rfl le_rfl (fun t ht => p.A_high hk (h'.trans_lt ht.1)))).elim

theorem I_low (hk : 1 < p.K) (h : 1 ∈ Ioo g.l g.h) : g.I 1 < 0 := by
  have hm := g.Idecr le_rfl h.2.le (fun t ht => p.A_low hk ht.2)
  simpa using hm ⟨le_rfl, h.1.le⟩ ⟨h.1.le, le_rfl⟩ h.1

theorem I_high (hk : 1 < p.K) (h : p.K ∈ Ioo g.l g.h) : 0 < g.I p.K := by
  have hm := g.Idecr h.1.le le_rfl (fun t ht => p.A_high hk ht.1)
  simpa using hm ⟨le_rfl, h.2.le⟩ ⟨h.2.le, le_rfl⟩ h.2

theorem cut (hk : 1 < p.K) (hl : g.l < 1) (hh : p.K < g.h) :
    ∃! c, c ∈ Ioo 1 p.K ∧ g.I c = 0 := by
  have ha := g.I_low hk ⟨hl, hk.trans hh⟩
  have hb := g.I_high hk ⟨hl.trans hk, hh⟩
  obtain ⟨c,hc,hz⟩ := intermediate_value_Icc hk.le
    (g.Ic.mono (Icc_subset_Icc hl.le hh.le)) ⟨ha.le, hb.le⟩
  refine ⟨c, ⟨⟨hc.1.lt_of_ne (fun e => ha.ne ((congrArg g.I e).trans hz)),
    hc.2.lt_of_ne (fun e => hb.ne' ((congrArg g.I e.symm).trans hz))⟩, hz⟩, ?_⟩
  exact fun x hx => (g.Iincr hl.le hh.le le_rfl le_rfl).injOn
    (Ioo_subset_Icc_self hx.1) hc (hx.2.trans hz.symm)

/-- A low pair ends either at the top or at the common cut. -/
structure Low (c : ℝ) : Prop where
  start : g.l < 1
  stop : 1 < c
  cap : c ≤ p.K
  top : c ≤ g.h
  balance : g.I c = 0

/-- A high pair starts either at the bottom or at the common cut. -/
structure High (c : ℝ) : Prop where
  start : c < p.K
  stop : p.K < g.h
  floor : 1 ≤ c
  bot : g.l ≤ c
  balance : g.I c = 0

theorem split (hk : 1 < p.K) :
    g.Low g.h ∨ g.High g.l ∨ ∃ c, g.Low c ∧ g.High c := by
  have hboth (hl : g.l < 1) (hh : p.K < g.h) : ∃ c, g.Low c ∧ g.High c := by
    obtain ⟨c, ⟨⟨h₁,h₂⟩, h₃⟩, _⟩ := g.cut hk hl hh
    exact ⟨c, ⟨hl, h₁, h₂.le, (h₂.trans hh).le, h₃⟩,
      ⟨h₂, hh, h₁.le, (hl.trans h₁).le, h₃⟩⟩
  rcases g.activity hk with h | h
  · rcases le_or_gt g.h p.K with hh | hh
    · exact Or.inl ⟨h.1, h.2, hh, le_rfl, g.Ih⟩
    · exact Or.inr (Or.inr (hboth h.1 hh))
  · rcases le_or_gt 1 g.l with hl | hl
    · exact Or.inr (Or.inl ⟨h.1, h.2, hl, le_rfl, g.Il⟩)
    · exact Or.inr (Or.inr (hboth hl h.2))

theorem exponent_neg (hk : 1 < p.K)
    (hl : ∀ c, g.Low c → g.τ c < g.τ g.l)
    (hh : ∀ c, g.High c → g.τ g.h < g.τ c) : g.exponent < 0 := by
  rcases g.split hk with h | h | ⟨c, h₁, h₂⟩
  · exact sub_neg.mpr (hl _ h)
  · exact sub_neg.mpr (hh _ h)
  · exact sub_neg.mpr ((hh c h₂).trans (hl c h₁))

def area (ε r y : ℝ) : ℝ := ε * (g.I y - g.I r)

theorem area_cont (ε r : ℝ) : ContinuousOn (g.area ε r) (Icc g.l g.h) :=
  continuousOn_const.mul (g.Ic.sub continuousOn_const)

theorem area_deriv (ε r : ℝ) {y : ℝ} (hy : y ∈ Ioo g.l g.h) :
    HasDerivAt (g.area ε r) (ε * (-p.Fd y * g.W y)) y :=
  ((g.Id hy).sub_const _).const_mul _

/-- An oriented segment inside the orbit. The inverse maps the common
area variable to physical ordinate. -/
structure Leg (ε r x y : ℝ) where
  lo : g.l ≤ x
  hi : y ≤ g.h
  away : ∀ t ∈ Ioo x y, p.A t ≠ 0
  inv : Pullback (g.area ε r) x y 0 (-ε * g.I r)

namespace Leg

variable {g} {ε r x y : ℝ} (v : g.Leg ε r x y)

abbrev u (t : ℝ) := v.inv.x t

theorem closed : MapsTo v.u (Icc 0 (-ε * g.I r)) (Icc g.l g.h) :=
  fun _ ht => Icc_subset_Icc v.lo v.hi (v.inv.closed ht)

theorem interior : MapsTo v.u (Ioo 0 (-ε * g.I r)) (Ioo g.l g.h) :=
  fun _ ht => Ioo_subset_Ioo v.lo v.hi (v.inv.interior ht)

theorem Fd_ne {t : ℝ} (ht : t ∈ Ioo 0 (-ε * g.I r)) : p.Fd (v.u t) ≠ 0 :=
  div_ne_zero (mul_ne_zero (v.away _ (v.inv.interior ht))
    (p.S_pos (g.lp.trans (v.interior ht).1)).ne')
    (pow_ne_zero _ (g.lp.trans (v.interior ht).1).ne')

theorem ud (hs : ε ^ 2 = 1) {t : ℝ} (ht : t ∈ Ioo 0 (-ε * g.I r)) :
    HasDerivAt v.u (-ε / (p.Fd (v.u t) * g.W (v.u t))) t := by
  have he : ε ≠ 0 := by intro e; simp [e] at hs
  have hw := (g.Wp (v.interior ht)).ne'
  have hf := v.Fd_ne ht
  have hd := g.area_deriv ε r (v.interior ht)
  refine (v.inv.deriv ht hd (mul_ne_zero he (mul_ne_zero (neg_ne_zero.mpr hf) hw))).congr_deriv ?_
  field_simp
  nlinarith only [hs]

/-- The normalized area equations hold without assuming either
segment ends at a turn. -/
def segment (hp : p.regular) (hs : ε ^ 2 = 1) : Width.Segment (-ε * g.I r) where
  W := g.W ∘ v.u
  Z := g.Z ∘ v.u
  Q t := ε * p.D (v.u t)
  slope := p.slope ∘ v.u
  α t := ε * (p.F r - p.F (v.u t))
  τ t := ε * g.τ (v.u t)
  Wc := g.Wc.comp v.inv.cont v.closed
  αc := by
    have hf : ContinuousOn p.F (Icc g.l g.h) := fun t ht =>
      (p.F_deriv hp (g.lp.trans_le ht.1)).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (continuousOn_const.sub (hf.comp v.inv.cont v.closed))
  τc := continuousOn_const.mul (g.τc.comp v.inv.cont v.closed)
  Wp t ht := g.Wp (v.interior ht)
  Zp t ht := g.Zp (v.interior ht)
  Ze t ht := by
    have he : ε * (g.I (v.u t) - g.I r) = t :=
      v.inv.right t (Ioo_subset_Icc_self ht)
    have h : (-ε * g.I r - t) ^ 2 = g.I (v.u t) ^ 2 := by
      rw [show -ε * g.I r - t = -ε * g.I (v.u t) by linarith only [he], mul_pow, neg_sq, hs,
        one_mul]
    rw [h]
    exact g.Z_eq (v.interior ht)
  Wd t ht := by
    have h := v.interior ht
    have ha := p.away (v.away _ (v.inv.interior ht))
    have hw := (g.Wp h).ne'
    have hf := v.Fd_ne ht
    have hz := (g.Zp h).ne'
    refine ((g.Wd h).comp t (v.ud hs ht)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [p.force_eq ha.1 ha.2]
    field_simp
  Qd t ht := by
    have h := v.interior ht
    have ha := p.away (v.away _ (v.inv.interior ht))
    have hw := (g.Wp h).ne'
    have hf := v.Fd_ne ht
    refine (((p.D_deriv hp (g.lp.trans h.1) ha.1 ha.2).comp t (v.ud hs ht)).const_mul ε).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    rw [hs, one_mul]
  αd t ht := by
    have h := v.interior ht
    have hw := (g.Wp h).ne'
    have hf := v.Fd_ne ht
    have hd := (p.F_deriv hp (g.lp.trans h.1)).comp t (v.ud hs ht)
    refine ((hd.const_sub (p.F r)).const_mul ε).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    exact hs
  τd t ht := by
    have h := v.interior ht
    have hw := (g.Wp h).ne'
    have hf := v.Fd_ne ht
    have hz := (g.Zp h).ne'
    refine (((g.τd h).comp t (v.ud hs ht)).const_mul ε).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    exact hs

theorem initial (hr : r ∈ Icc x y) : v.u 0 = r := by
  simpa only [area, sub_self, mul_zero] using v.inv.left r hr

theorem terminal {z : ℝ} (hz : z ∈ Icc x y) (he : g.I z = 0) :
    v.u (-ε * g.I r) = z := by
  simpa only [area, he, zero_sub, mul_neg, neg_mul] using v.inv.left z hz

end Leg

private theorem left_leg {x ε r : ℝ} (hx : g.l ≤ x) (hr : r ≤ g.h) (hl : x < r)
    (hz : g.I x = 0) (h : ∀ t ∈ Ioo x r, 0 < ε * p.A t) :
    Nonempty (g.Leg ε r x r) := by
  have hc := (g.area_cont ε r).mono (Icc_subset_Icc hx hr)
  have hm : StrictAntiOn (g.area ε r) (Icc x r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    rw [interior_Icc]
    intro t ht
    have ht' := Ioo_subset_Ioo hx hr ht
    have hp := g.lp.trans ht'.1
    rw [(g.area_deriv ε r ht').deriv, Fd,
      show ε * (-(p.A t * p.S t / t ^ 3) * g.W t) =
        -(ε * p.A t * p.S t / t ^ 3 * g.W t) by ring]
    exact neg_neg_of_pos (mul_pos (div_pos (mul_pos (h t ht) (p.S_pos hp))
      (pow_pos hp _)) (g.Wp ht'))
  obtain ⟨v⟩ : Nonempty (Pullback (g.area ε r) x r 0 (-ε * g.I r)) :=
    Pullback.of_anti hl.le hc hm (by simp [area, hz]) (by simp [area])
  exact ⟨⟨hx, hr, fun t ht he => (h t ht).ne' (by simp [he]), v⟩⟩

private theorem right_leg {y ε r : ℝ} (hr : g.l ≤ r) (hy : y ≤ g.h) (hl : r < y)
    (hz : g.I y = 0) (h : ∀ t ∈ Ioo r y, ε * p.A t < 0) :
    Nonempty (g.Leg ε r r y) := by
  have hc := (g.area_cont ε r).mono (Icc_subset_Icc hr hy)
  have hm : StrictMonoOn (g.area ε r) (Icc r y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    intro t ht
    have ht' := Ioo_subset_Ioo hr hy ht
    have hp := g.lp.trans ht'.1
    rw [(g.area_deriv ε r ht').deriv, Fd,
      show ε * (-(p.A t * p.S t / t ^ 3) * g.W t) =
        -(ε * p.A t) * p.S t / t ^ 3 * g.W t by ring]
    exact mul_pos (div_pos (mul_pos (neg_pos.mpr (h t ht)) (p.S_pos hp))
      (pow_pos hp _)) (g.Wp ht')
  obtain ⟨v⟩ : Nonempty (Pullback (g.area ε r) r y 0 (-ε * g.I r)) :=
    Pullback.of_mono hl.le hc hm (by simp [area]) (by simp [area, hz])
  exact ⟨⟨hr, hy, fun t ht he => (h t ht).ne (by simp [he]), v⟩⟩

variable {g} {c : ℝ}

theorem Low.legs (h : g.Low c) :
    Nonempty (g.Leg 1 1 g.l 1) ∧ Nonempty (g.Leg 1 1 1 c) := by
  have hk := h.stop.trans_le h.cap
  exact ⟨g.left_leg le_rfl (h.stop.trans_le h.top).le h.start g.Il
    (fun t ht => by rw [one_mul]; exact p.A_low hk ht.2),
    g.right_leg h.start.le h.top h.stop h.balance
    (fun t ht => by rw [one_mul]; exact p.A_middle ⟨ht.1, ht.2.trans_le h.cap⟩)⟩

theorem High.legs (h : g.High c) :
    Nonempty (g.Leg (-1) p.K p.K g.h) ∧ Nonempty (g.Leg (-1) p.K c p.K) := by
  have hk := h.floor.trans_lt h.start
  exact ⟨g.right_leg (h.bot.trans_lt h.start).le le_rfl h.stop g.Ih
    (fun t ht => by rw [neg_one_mul]; exact neg_neg_of_pos (p.A_high hk ht.1)),
    g.left_leg h.bot h.stop.le h.start h.balance
    (fun t ht => by rw [neg_one_mul]; exact neg_pos.mpr (p.A_middle ⟨h.floor.trans_lt ht.1, ht.2⟩))⟩

end Graph
end FourCycles.DoubleParams
