module

public import FourCycles.DoubleProfiles
public import FourCycles.MechanicalArcs
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Signed velocity graphs in the two-positive-root chart (§6)

The ascending and descending arcs are parameterized by the original
ordinate. The two signed damping clocks retain the divergence integral
independently of any further change to height or loss area.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.DoubleParams

/-- Continuous inverse on a closed interval, in either orientation. -/
structure Pullback (f : ℝ → ℝ) (a b l h : ℝ) where
  x : ℝ → ℝ
  cont : ContinuousOn x (Icc l h)
  closed : MapsTo x (Icc l h) (Icc a b)
  interior : MapsTo x (Ioo l h) (Ioo a b)
  left : ∀ y ∈ Icc a b, x (f y) = y
  right : ∀ t ∈ Icc l h, f (x t) = t

namespace Pullback

variable {a b l h : ℝ} {f : ℝ → ℝ}

theorem of_inj (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hj : InjOn f (Icc a b)) (hm : MapsTo f (Icc a b) (Icc l h))
    (he : (f a = l ∧ f b = h) ∨ (f a = h ∧ f b = l)) :
    Nonempty (Pullback f a b l h) := by
  classical
  have hs (t : ℝ) (ht : t ∈ Icc l h) : ∃ y ∈ Icc a b, f y = t := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact intermediate_value_Icc hab hc ht
    · exact intermediate_value_Icc' hab hc ht
  let x := fun t => if ht : t ∈ Icc l h then (hs t ht).choose else a
  have hx (t : ℝ) (ht : t ∈ Icc l h) : x t ∈ Icc a b ∧ f (x t) = t := by
    simp only [x, dif_pos ht]
    exact (hs t ht).choose_spec
  have hl (y : ℝ) (hy : y ∈ Icc a b) : x (f y) = y :=
    hj (hx _ (hm hy)).1 hy (hx _ (hm hy)).2
  refine ⟨⟨x, ?_, fun t ht => (hx t ht).1, ?_, hl, fun t ht => (hx t ht).2⟩⟩
  · rw [continuousOn_iff_isClosed]
    intro s hs'
    refine ⟨f '' (Icc a b ∩ s),
      ((isCompact_Icc.inter_right hs').image_of_continuousOn (hc.mono inter_subset_left)).isClosed,
      ?_⟩
    ext t
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨x t, ⟨(hx t h₂).1, h₁⟩, (hx t h₂).2⟩, h₂⟩
    · rintro ⟨⟨y, ⟨hy, hys⟩, rfl⟩, ht⟩
      exact ⟨by simpa only [mem_preimage, hl y hy] using hys, ht⟩
  · intro t ht
    obtain ⟨hy, hf⟩ := hx t (Ioo_subset_Icc_self ht)
    have ha : f a ≠ t := by
      rcases he with he | he <;> rw [he.1]
      · exact ht.1.ne
      · exact ht.2.ne'
    have hb : t ≠ f b := by
      rcases he with he | he <;> rw [he.2]
      · exact ht.2.ne
      · exact ht.1.ne'
    exact ⟨hy.1.lt_of_ne (fun e => ha ((congrArg f e).trans hf)),
      hy.2.lt_of_ne (fun e => hb (hf.symm.trans (congrArg f e)))⟩

theorem of_mono (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) (ha : f a = l) (hb : f b = h) :
    Nonempty (Pullback f a b l h) := by
  refine of_inj hab hc hm.injOn (fun y hy => ?_) (Or.inl ⟨ha, hb⟩)
  rw [← ha, ← hb]
  exact ⟨hm.monotoneOn ⟨le_rfl, hab⟩ hy hy.1, hm.monotoneOn hy ⟨hab, le_rfl⟩ hy.2⟩

theorem of_anti (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hm : StrictAntiOn f (Icc a b)) (ha : f a = h) (hb : f b = l) :
    Nonempty (Pullback f a b l h) := by
  refine of_inj hab hc hm.injOn (fun y hy => ?_) (Or.inr ⟨ha, hb⟩)
  rw [← ha, ← hb]
  exact ⟨hm.antitoneOn hy ⟨hab, le_rfl⟩ hy.2, hm.antitoneOn ⟨le_rfl, hab⟩ hy hy.1⟩

theorem deriv (i : Pullback f a b l h) {t d : ℝ} (ht : t ∈ Ioo l h)
    (hd : HasDerivAt f d (i.x t)) (hn : d ≠ 0) : HasDerivAt i.x d⁻¹ t := by
  have hm := Icc_mem_nhds ht.1 ht.2
  exact HasDerivAt.of_local_left_inverse (i.cont.continuousAt hm) hd hn
    (by filter_upwards [hm] with s hs; exact i.right s hs)

end Pullback

variable (p : DoubleParams)

def force (y : ℝ) := p.S y ^ 2 * p.R y / y ^ 3

theorem S_pos {y : ℝ} (hy : 0 < y) : 0 < p.S y := Real.rpow_pos_of_pos hy _

theorem force_eq {y : ℝ} (h₁ : y ≠ 1) (hK : y ≠ p.K) :
    p.force y = p.Fd y * p.D y := by
  have h : p.A y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr hK)
  unfold force Fd D N
  rw [show p.A y * p.S y / y ^ 3 * (p.S y * (p.R y / p.A y)) =
    p.S y ^ 2 * p.R y / y ^ 3 * (p.A y / p.A y) by ring, div_self h, mul_one]

structure Branch (l h : ℝ) where
  v : ℝ → ℝ
  τ : ℝ → ℝ
  vc : ContinuousOn v (Icc l h)
  tc : ContinuousOn τ (Icc l h)
  vd : ∀ y ∈ Ioo l h, HasDerivAt v (p.force y / v y - p.Fd y) y
  td : ∀ y ∈ Ioo l h, HasDerivAt τ (-p.Fd y / v y) y

structure Graph (m : ℝ) where
  l : ℝ
  h : ℝ
  lp : 0 < l
  mark : m ∈ Ioo l h
  below : ∀ y ∈ Ico l m, 0 < p.R y
  above : ∀ y ∈ Ioc m h, p.R y < 0
  u : Branch p l h
  d : Branch p l h
  pos : ∀ y ∈ Ioo l h, 0 < u.v y
  neg : ∀ y ∈ Ioo l h, d.v y < 0
  ul : u.v l = 0
  dl : d.v l = 0
  uh : u.v h = 0
  dh : d.v h = 0

variable {p}

namespace Graph

variable {m : ℝ} (g : Graph p m)

def W (y : ℝ) : ℝ := g.u.v y - g.d.v y
def Z (y : ℝ) : ℝ := -(g.u.v y * g.d.v y)
def I (y : ℝ) : ℝ := (g.u.v y ^ 2 - g.d.v y ^ 2) / 2
def τ (y : ℝ) : ℝ := g.u.τ y - g.d.τ y
def exponent : ℝ := g.τ g.h - g.τ g.l

theorem lh : g.l < g.h := g.mark.1.trans g.mark.2

theorem Wc : ContinuousOn g.W (Icc g.l g.h) := g.u.vc.sub g.d.vc
theorem Ic : ContinuousOn g.I (Icc g.l g.h) := ((g.u.vc.pow 2).sub (g.d.vc.pow 2)).div_const 2
theorem τc : ContinuousOn g.τ (Icc g.l g.h) := g.u.tc.sub g.d.tc

theorem Wp {y : ℝ} (hy : y ∈ Ioo g.l g.h) : 0 < g.W y :=
  sub_pos.mpr ((g.neg y hy).trans (g.pos y hy))

theorem Zp {y : ℝ} (hy : y ∈ Ioo g.l g.h) : 0 < g.Z y :=
  neg_pos.mpr (mul_neg_of_pos_of_neg (g.pos y hy) (g.neg y hy))

theorem Z_eq {y : ℝ} (hy : y ∈ Ioo g.l g.h) :
    g.Z y = g.W y ^ 2 / 4 - g.I y ^ 2 / g.W y ^ 2 := by
  have hw := (g.Wp hy).ne'
  field_simp
  unfold W I Z
  ring

@[simp] theorem Il : g.I g.l = 0 := by simp [I, g.ul, g.dl]
@[simp] theorem Ih : g.I g.h = 0 := by simp [I, g.uh, g.dh]
@[simp] theorem Wl : g.W g.l = 0 := by simp [W, g.ul, g.dl]
@[simp] theorem Wh : g.W g.h = 0 := by simp [W, g.uh, g.dh]

theorem Wd {y : ℝ} (hy : y ∈ Ioo g.l g.h) :
    HasDerivAt g.W (p.force y * g.W y / g.Z y) y := by
  refine ((g.u.vd y hy).sub (g.d.vd y hy)).congr_deriv ?_
  unfold W Z
  field_simp [(g.pos y hy).ne', (g.neg y hy).ne]
  ring

theorem Id {y : ℝ} (hy : y ∈ Ioo g.l g.h) :
    HasDerivAt g.I (-p.Fd y * g.W y) y := by
  refine ((((g.u.vd y hy).pow 2).sub ((g.d.vd y hy).pow 2)).div_const 2).congr_deriv ?_
  unfold W
  field_simp [(g.pos y hy).ne', (g.neg y hy).ne]
  ring

theorem τd {y : ℝ} (hy : y ∈ Ioo g.l g.h) :
    HasDerivAt g.τ (-p.Fd y * g.W y / g.Z y) y := by
  refine ((g.u.td y hy).sub (g.d.td y hy)).congr_deriv ?_
  unfold W Z
  field_simp [(g.pos y hy).ne', (g.neg y hy).ne]
  ring

end Graph

open Perko.Chart

private theorem exp_eq_S {y : ℝ} (hy : 0 < y) :
    Real.exp (-p.chart.q * Real.log y) = p.S y / y := by
  unfold S k
  rw [Real.rpow_def_of_pos hy,
    show Real.log y * (1 - p.q) = -p.chart.q * Real.log y + Real.log y by
      change _ = -p.q * _ + _
      ring, Real.exp_add, Real.exp_log hy, mul_div_cancel_right₀ _ hy.ne']

variable (L : Loop p.chart.field)

def clock (a t : ℝ) : ℝ :=
  (∫ s in a..t, p.chart.field.trace (L.z s)) - (1 + 2 * p.q) * u L t

theorem clock_deriv (a t : ℝ) : HasDerivAt (clock L a) (p.chart.damping (y L t)) t := by
  have hc : Continuous (fun t => p.chart.field.trace (L.z t)) := by
    have := L.continuous
    unfold Field.trace Poly.dx Poly.dy
    fun_prop
  refine ((hc.integral_hasStrictDerivAt a t).hasDerivAt.sub
    ((u_velocity L t).const_mul (1 + 2 * p.q))).congr_deriv ?_
  rw [trace_eq, (u_velocity L t).deriv]
  change _ + (1 + 2 * p.q) * _ - _ = _
  ring

theorem scaled_eq {t : ℝ} (hy : 0 < y L t) :
    scaled L t = p.S (y L t) / (y L t) ^ 2 * (p.chart.field.eval (L.z t)).2 := by
  have h : HasDerivAt (y L) (p.chart.field.eval (L.z t)).2 t := (L.ode t).snd
  have he := h.unique (y_velocity L t)
  rw [he, scaled, u, exp_eq_S hy]
  field_simp

private theorem branch_of_inverse (hp : p.regular) (hy : ∀ t, 0 < y L t)
    {a b l h : ℝ} (z : Pullback (y L) a b l h)
    (hn : ∀ t ∈ Ioo a b, scaled L t ≠ 0) (t₀ : ℝ) :
    ∃ d : Branch p l h, d.v = scaled L ∘ z.x ∧ d.τ = clock L t₀ ∘ z.x := by
  have hv : Continuous (scaled L) :=
    continuous_iff_continuousAt.mpr fun t => (scaled_velocity L t).continuousAt
  have hc : Continuous (clock L t₀) :=
    continuous_iff_continuousAt.mpr fun t => (clock_deriv L t₀ t).continuousAt
  have hd (r : ℝ) (hr : r ∈ Ioo l h) :
      HasDerivAt z.x (p.S r / (r ^ 2 * scaled L (z.x r))) r := by
    have he := z.right r (Ioo_subset_Icc_self hr)
    have hw := hn _ (z.interior hr)
    have hpr : 0 < r := he ▸ hy (z.x r)
    have hs := (p.S_pos hpr).ne'
    have hh := scaled_eq L (hy (z.x r))
    rw [he] at hh
    have hne : (p.chart.field.eval (L.z (z.x r))).2 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hh
      exact hw hh
    refine (z.deriv hr (L.ode _).snd hne).congr_deriv ?_
    rw [hh]
    field_simp
  refine ⟨⟨_, _, hv.comp_continuousOn z.cont, hc.comp_continuousOn z.cont, ?_, ?_⟩, rfl, rfl⟩
  · intro r hr
    have he := z.right r (Ioo_subset_Icc_self hr)
    have hw := hn _ (z.interior hr)
    have hpr : 0 < r := he ▸ hy (z.x r)
    refine ((scaled_velocity L _).comp r (hd r hr)).congr_deriv ?_
    rw [u, he, exp_eq_S hpr, p.damping_eq hp hpr.ne']
    unfold force Fd DoubleParams.R
    simp only [Function.comp_apply]
    field_simp
    ring
  · intro r hr
    have he := z.right r (Ioo_subset_Icc_self hr)
    have hw := hn _ (z.interior hr)
    have hpr : 0 < r := he ▸ hy (z.x r)
    refine ((clock_deriv L t₀ _).comp r (hd r hr)).congr_deriv ?_
    rw [he, p.damping_eq hp hpr.ne']
    unfold Fd
    simp only [Function.comp_apply]
    field_simp

/-- A divergence traversal from the actual physical turns. -/
theorem graph_of_span (p : DoubleParams) (hp : p.regular)
    (L : Loop p.chart.field) (s : frame.Span L) (hy : ∀ t, 0 < (L.z t).2) {m : Plane}
    (hm : Surrounds (range L.z) m) (he : p.chart.field.eval m = 0) :
    ∃ g : Graph p m.2, g.l = (L.z s.a).2 ∧ g.h = (L.z s.b).2 ∧
      g.exponent = ∫ t in s.a..s.c, p.chart.field.trace (L.z t) := by
  let l := y L s.a
  let h := y L s.b
  have hcl : y L s.c = l := congrArg Prod.snd s.closed
  have hmc : m.2 ∈ Ioo l h := by
    obtain ⟨⟨r, hr⟩, ⟨t, ht⟩⟩ := frame.surrounds_level hm
    simpa only [height] using! And.intro ((s.lo r).trans_lt hr) (ht.trans_le (s.hi t))
  obtain ⟨h₁,h₂⟩ := restoring_signs L hy s m hm he
  have ha : StrictMonoOn (y L) (Icc s.a s.b) := by simpa only [height] using s.mono
  have hb : StrictAntiOn (y L) (Icc s.b s.c) := by simpa only [height] using s.anti
  obtain ⟨i⟩ : Nonempty (Pullback (y L) s.a s.b l h) :=
    Pullback.of_mono s.ab.le L.continuous.snd.continuousOn ha rfl rfl
  obtain ⟨j⟩ : Nonempty (Pullback (y L) s.b s.c l h) :=
    Pullback.of_anti s.bc.le L.continuous.snd.continuousOn hb rfl hcl
  have hi₁ : i.x l = s.a := i.left _ ⟨le_rfl, s.ab.le⟩
  have hi₂ : i.x h = s.b := i.left _ ⟨s.ab.le, le_rfl⟩
  have hj₁ : j.x l = s.c :=
    (congrArg j.x hcl.symm).trans (j.left _ ⟨s.bc.le, le_rfl⟩)
  have hj₂ : j.x h = s.b := j.left _ ⟨le_rfl, s.bc.le⟩
  have hs (t : ℝ) : 0 < p.S (y L t) / (y L t) ^ 2 :=
    div_pos (p.S_pos (hy t)) (sq_pos_of_pos (hy t))
  have hpos (t : ℝ) (ht : t ∈ Ioo s.a s.b) : 0 < scaled L t := by
    rw [scaled_eq L (hy t), ← height (p.chart.field.eval _)]
    exact mul_pos (hs t) (s.up t ht)
  have hneg (t : ℝ) (ht : t ∈ Ioo s.b s.c) : scaled L t < 0 := by
    rw [scaled_eq L (hy t), ← height (p.chart.field.eval _)]
    exact mul_neg_of_pos_of_neg (hs t) (s.down t ht)
  have va : scaled L s.a = 0 := by
    rw [scaled_eq L (hy _), ← height (p.chart.field.eval _), s.bottom, mul_zero]
  have vb : scaled L s.b = 0 := by
    rw [scaled_eq L (hy _), ← height (p.chart.field.eval _), s.top, mul_zero]
  have vc : scaled L s.c = 0 := by simpa only [scaled, u, v, y, s.closed] using va
  obtain ⟨r, hr, hr'⟩ := branch_of_inverse L hp hy i (fun t ht => (hpos t ht).ne') s.a
  obtain ⟨d, hd, hd'⟩ := branch_of_inverse L hp hy j (fun t ht => (hneg t ht).ne) s.a
  let g : Graph p m.2 := ⟨l, h, hy s.a, hmc, h₁, h₂, r, d,
    fun t ht => by rw [hr]; exact hpos _ (i.interior ht),
    fun t ht => by rw [hd]; exact hneg _ (j.interior ht),
    by rw [hr, Function.comp_apply, hi₁, va], by rw [hd, Function.comp_apply, hj₁, vc],
    by rw [hr, Function.comp_apply, hi₂, vb], by rw [hd, Function.comp_apply, hj₂, vb]⟩
  refine ⟨g, rfl, rfl, ?_⟩
  change (r.τ h - d.τ h) - (r.τ l - d.τ l) = _
  simp only [hr', hd', Function.comp_apply, hi₁, hj₁, hi₂, hj₂, sub_self,
    clock, u, y, s.closed, intervalIntegral.integral_same]
  ring

/-- A complete two-arc traversal is a primitive period. -/
theorem span_period_eq {F : Field} {L : Loop F} {B : Frame} (s : B.Span L)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) : s.c - s.a = L.T := by
  rcases lt_trichotomy (s.c - s.a) L.T with h | h | h
  · exact (hno _ ⟨sub_pos.mpr (s.ab.trans s.bc), h⟩ (by simpa using s.periodic 0)).elim
  · exact h
  · have hlt : s.a + L.T < s.c := by linarith
    rcases lt_trichotomy (s.a + L.T) s.b with hb | hb | hb
    · have hh := s.up _ ⟨lt_add_of_pos_right _ L.pos, hb⟩
      rw [L.per, s.bottom] at hh
      exact (lt_irrefl _ hh).elim
    · have hh := s.strict
      rw [← hb, L.per] at hh
      exact (lt_irrefl _ hh).elim
    · have hh := s.down _ ⟨hb, hlt⟩
      rw [L.per, s.bottom] at hh
      exact (lt_irrefl _ hh).elim

theorem span_integral_eq {F : Field} {L : Loop F} {B : Frame} (s : B.Span L)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) :
    (∫ t in s.a..s.c, F.trace (L.z t)) = ∫ t in 0..L.T, F.trace (L.z t) := by
  have ht : Function.Periodic (fun t => F.trace (L.z t)) L.T :=
    fun t => congrArg F.trace (L.per t)
  have he : s.a + L.T = s.c := by linarith [span_period_eq s hno]
  simpa only [he, zero_add] using ht.intervalIntegral_add_eq s.a 0

end FourCycles.DoubleParams
