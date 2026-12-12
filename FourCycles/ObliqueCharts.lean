module

public import FourCycles.Oblique
public import FourCycles.Geometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Section 12. Oblique projection of a periodic disk

An alternative argument for positivity of Y uses the sign of rotation at
the enclosed mark, the linear equation for Y along a trajectory and the
boundedness condition in `Surrounds`. No chord convexity is required.
-/

namespace FourCycles.Oblique
noncomputable section
open Set

variable (p : Params) (r : ℝ)

/-- Sign of the determinant when it is nonzero. -/
def σ : ℝ := if c p r < 0 then -1 else 1

def f : ℝ := -((1 - p.A) * r + p.e) / c p r

/-- Linear part of the oblique coordinate map. -/
def lin (v : Plane) : Plane :=
  (p.q * v.1 + (1 - p.k * r) * v.2, σ p r * (r * v.2 - v.1))

/-- The coordinates of Lemma 12.1, before time rescaling. -/
def chart (z : Plane) : Plane :=
  ((lin p r z).1 + (1 - p.A) + p.q * f p r, σ p r * (r * z.2 - z.1 + f p r))

def G : ℝ := σ p r * (r * p.A * p.t - p.j - f p r * (1 - p.A + p.q * f p r))

def dampingNumerator (z : Plane) : ℝ :=
  (chart p r z).2 * p.field.trace z - (1 + 2 * Q p r) * (lin p r (p.field.eval z)).2

def zeroTraceLine (y : ℝ) : Plane := (-p.t * (1 - p.A + y), y)

theorem σ_sq : σ p r ^ 2 = 1 := by unfold σ; split <;> norm_num
theorem σ_ne : σ p r ≠ 0 := by unfold σ; split <;> norm_num

theorem σ_c : σ p r * c p r = |c p r| := by
  unfold σ
  split
  · rw [abs_of_neg ‹_›, neg_one_mul]
  · rw [abs_of_nonneg (le_of_not_gt ‹_›), one_mul]

theorem f_mul (hc : c p r ≠ 0) : f p r * c p r = -((1 - p.A) * r + p.e) :=
  div_mul_cancel₀ _ hc

theorem lin_wedge (u v : Plane) :
    wedge (lin p r u) (lin p r v) = |c p r| * wedge u v := by
  rw [← σ_c]
  unfold wedge lin c Params.k
  ring

theorem vertical (hr : p.k * r ^ 2 - r = p.C) (hc : c p r ≠ 0) (z : Plane) :
    (lin p r (p.field.eval z)).2 = (chart p r z).1 * (chart p r z).2 + G p r := by
  have hf := f_mul p r hc
  rw [Params.field_eval]
  simp only [chart, lin, G, div_eq_mul_inv, Params.t, Params.k, c] at hf hr ⊢
  linear_combination σ p r * z.2 ^ 2 * hr - σ p r * z.2 * hf

theorem horizontal_quad (hr : p.k * r ^ 2 - r = p.C) (hc : c p r ≠ 0) (z : Plane) :
    (lin p r (p.field.quad.eval z)).1 =
      Q p r * (lin p r z).1 ^ 2 +
      σ p r * (2 * p.q * Q p r - 1 - p.q) * (lin p r z).1 * (lin p r z).2 +
      p.q * (p.q * Q p r - 1) * (lin p r z).2 ^ 2 := by
  simp only [Field.eval, Field.quad, Poly.quad, Poly.eval, Params.field, lin, Q]
  rw [← hr]
  field_simp
  have hs : σ p r = -1 ∨ σ p r = 1 := by unfold σ; split <;> simp
  rcases hs with hs | hs <;> rw [hs] <;> simp only [c, Params.k] <;> ring

theorem zeroTrace (hq : 1 + 2 * p.q ≠ 0) (y : ℝ) :
    p.field.trace (zeroTraceLine p y) = 0 := by
  simp only [Field.trace, Params.field, Poly.dx, Poly.dy, zeroTraceLine]
  linear_combination -(1 - p.A + y) * p.t_mul hq

/-- The velocity at either projected damping zero on the divergence line. -/
theorem velocity_at_zero (hq : 1 + 2 * p.q ≠ 0) (hQ : Q p r ≠ -(1 / 2))
    (y : ℝ) (hz : dampingNumerator p r (zeroTraceLine p y) = 0) :
    lin p r (p.field.eval (zeroTraceLine p y)) =
      (-c p r * p.t * (y - p.A) * (1 + y), 0) := by
  rw [dampingNumerator, zeroTrace p hq, mul_zero, zero_sub, neg_eq_zero] at hz
  have hv := (mul_eq_zero.mp hz).resolve_left (by intro he; apply hQ; linarith)
  refine Prod.ext ?_ hv
  have hi := (mul_eq_zero.mp hv).resolve_left (σ_ne p r)
  change r * (p.field.eval (zeroTraceLine p y)).2 -
    (p.field.eval (zeroTraceLine p y)).1 = 0 at hi
  simp only [lin, (sub_eq_zero.mp hi).symm]
  rw [Params.field_eval]
  simp only [zeroTraceLine, c, Params.k, Params.t, div_eq_mul_inv]
  ring

/-- Affine conjugacy on solutions, in the original time variable. -/
theorem along {z : ℝ → Plane} (hz : p.field.Solution z) (x : ℝ) :
    HasDerivAt (fun t => chart p r (z t)) (lin p r (p.field.eval (z x))) x := by
  have hd := (hz x).hasFDerivAt
  have hx : HasDerivAt (fun t => (z t).1) (p.field.eval (z x)).1 x := by
    simpa using hd.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (z t).2) (p.field.eval (z x)).2 x := by
    simpa using hd.snd.hasDerivAt
  exact ((((hx.const_mul p.q).add (hy.const_mul (1 - p.k * r))).add_const
    (1 - p.A)).add_const (p.q * f p r)).prodMk
      ((((hy.const_mul r).sub hx).add_const (f p r)).const_mul (σ p r))

theorem rotation (hr : p.k * r ^ 2 - r = p.C) (hc : c p r ≠ 0) (z : Plane) :
    p.field.rotation z (r, 1) = |c p r| * (chart p r z).2 := by
  have he : |c p r| * (chart p r z).2 = c p r * (r * z.2 - z.1 + f p r) := by
    rw [← σ_c]
    unfold chart
    linear_combination c p r * (r * z.2 - z.1 + f p r) * σ_sq p r
  rw [he]
  have hf := f_mul p r hc
  simp only [Params.field, Field.rotation, Poly.tangent, Poly.dx, Poly.dy,
    c, Params.k] at hr hf ⊢
  linear_combination 2 * z.2 * hr - hf

theorem ordinate_mark_pos (hr : p.k * r ^ 2 - r = p.C) (hc : c p r ≠ 0)
    {m : Plane} (hm : m ∈ p.field.good) (hy : 0 < m.2) :
    0 < (chart p r m).2 := by
  have hv : ((r, 1) : Plane) ≠ 0 := by simp
  have h := good_rotation hm hv
  have hdx : p.field.Y.dx m = m.2 := by simp [Params.field, Poly.dx]
  rw [hdx, rotation p r hr hc, ← mul_assoc] at h
  exact (mul_pos_iff_of_pos_left (mul_pos hy (abs_pos.mpr hc))).mp h

/-- An affine line through a surrounded point meets the surrounding set.
Only the topology of the complement is used here. -/
theorem ordinate_attained {Γ : Orbit} {z : Plane} (hz : Surrounds Γ z) :
    ∃ u ∈ Γ, (chart p r u).2 = (chart p r z).2 := by
  let L : ℝ → Plane := fun y => (z.1 + r * (y - z.2), y)
  have hL : Continuous L := by unfold L; fun_prop
  have hmem : z ∈ range L := ⟨z.2, by simp [L]⟩
  have hmeet : ∃ y, L y ∈ Γ := by
    by_contra! h
    have hsub : range L ⊆ Γᶜ := by rintro _ ⟨x, rfl⟩; exact h x
    have hcomp := (isPreconnected_range hL).subset_connectedComponentIn hmem hsub
    obtain ⟨b, hb⟩ := (hz.2.subset hcomp).image_snd.bddAbove
    have hlt : b + 1 ≤ b := hb ⟨L (b + 1), mem_range_self _, rfl⟩
    linarith
  obtain ⟨y, hy⟩ := hmeet
  refine ⟨L y, hy, ?_⟩
  simp only [L, chart]
  ring

/-- Along a periodic solution of Y' = XY + G, a positive value forces
positivity everywhere. A zero repeated after one period and Rolle's theorem
for the integrating factor would give G = 0 and identically zero Y. -/
theorem periodic_affine_pos {X Y : ℝ → ℝ} {T g s : ℝ}
    (hX : Continuous X) (hY : ∀ t, HasDerivAt Y (X t * Y t + g) t)
    (hT : 0 < T) (hper : Function.Periodic Y T) (hs : 0 < Y s) (t : ℝ) :
    0 < Y t := by
  by_contra! ht
  have hcont : Continuous Y := continuous_iff_continuousAt.mpr fun x => (hY x).continuousAt
  obtain ⟨v, hv⟩ := intermediate_value_univ t s hcont (show 0 ∈ Icc (Y t) (Y s) from ⟨ht, hs.le⟩)
  let W := fun x => Real.exp (-(∫ u in v..x, X u))
  let Z := fun x => W x * Y x
  have hW (x : ℝ) : HasDerivAt W (W x * (-X x)) x :=
    (intervalIntegral.integral_hasDerivAt_right (hX.intervalIntegrable v x)
      hX.aestronglyMeasurable.stronglyMeasurableAtFilter hX.continuousAt).neg.exp
  have hWp (x : ℝ) : 0 < W x := Real.exp_pos _
  have hZ (x : ℝ) : HasDerivAt Z (W x * g) x := by
    convert! (hW x).mul (hY x) using 1
    ring
  have hd : Differentiable ℝ Z := fun x => (hZ x).differentiableAt
  have hz : Z v = Z (v + T) := by simp [Z, hper v, hv]
  obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_zero (lt_add_of_pos_right v hT)
    hd.continuous.continuousOn hz (fun u _ => hZ u)
  have hg := (mul_eq_zero.mp hx).resolve_left (hWp x).ne'
  have he : Z s = Z v :=
    is_const_of_deriv_eq_zero hd (by intro u; rw [(hZ u).deriv, hg, mul_zero]) s v
  have hp : 0 < Z s := mul_pos (hWp s) hs
  rw [he, show Z v = 0 by simp [Z, hv]] at hp
  exact lt_irrefl _ hp

/-- Lemma 12.1. The entire closed periodic disk projects into Y > 0. -/
theorem ordinate_pos (hr : p.k * r ^ 2 - r = p.C) (hc : c p r ≠ 0)
    {Γ : Orbit} (hΓ : p.field.PeriodicOrbit Γ)
    {m : Plane} (hm : m ∈ p.field.good) (hy : 0 < m.2) (hs : Surrounds Γ m)
    {z : Plane} (hz : z ∈ Γ ∨ Surrounds Γ z) : 0 < (chart p r z).2 := by
  obtain ⟨x, hx, _, ⟨T, hT, hper⟩, rfl⟩ := hΓ
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := ordinate_attained p r hs
  have hpos : 0 < (chart p r (x v)).2 := hv.symm ▸ ordinate_mark_pos p r hr hc hm hy
  let X := fun u => (chart p r (x u)).1
  let Y := fun u => (chart p r (x u)).2
  have hd (u : ℝ) := along p r hx u
  have hX : Continuous X := (continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)).fst
  have hY (u : ℝ) : HasDerivAt Y (X u * Y u + G p r) u := by
    rw [← vertical p r hr hc]
    simpa using (hd u).hasFDerivAt.snd.hasDerivAt
  have hperiodic : Function.Periodic Y T := fun u => by simp only [Y, hper u]
  have horbit (u : ℝ) : 0 < Y u := periodic_affine_pos hX hY hT hperiodic hpos u
  rcases hz with ⟨u, rfl⟩ | hinside
  · exact horbit u
  · obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ordinate_attained p r hinside
    rw [← hu]
    exact horbit u

/-- Inverse coordinates on the full affine plane. -/
def unchart (z : Plane) : Plane :=
  let b := σ p r * z.2 - f p r
  let y := (z.1 - (1 - p.A) - p.q * f p r + p.q * b) / c p r
  (r * y - b, y)

theorem unchart_chart (hc : c p r ≠ 0) (z : Plane) :
    unchart p r (chart p r z) = z := by
  have hb : σ p r * (chart p r z).2 - f p r = r * z.2 - z.1 := by
    unfold chart
    linear_combination (r * z.2 - z.1 + f p r) * σ_sq p r
  unfold unchart
  rw [hb]
  have he : ((chart p r z).1 - (1 - p.A) - p.q * f p r + p.q * (r * z.2 - z.1)) /
      c p r = z.2 := by
    rw [div_eq_iff hc]
    simp only [chart, lin, Params.k, c]
    ring
  dsimp only
  rw [he, sub_sub_cancel]

theorem chart_unchart (hc : c p r ≠ 0) (z : Plane) :
    chart p r (unchart p r z) = z := by
  apply Prod.ext
  · simp only [chart, lin, unchart]
    field_simp
    unfold c Params.k
    ring
  · simp only [chart, unchart]
    linear_combination z.2 * σ_sq p r

/-- The projected mixed coefficient and linear coefficient of X. -/
def mixed : ℝ := σ p r * (2 * p.q * Q p r - 1 - p.q)

def offset : ℝ :=
  1 - p.A - (1 + 2 * Q p r) * (1 - p.A + p.q * f p r) - mixed p r * σ p r * f p r

theorem projected_trace (hc : c p r ≠ 0) (z : Plane) :
    p.field.trace z = (1 + 2 * Q p r) * (chart p r z).1 +
      mixed p r * (chart p r z).2 + offset p r := by
  simp only [Field.trace, Params.field, Poly.dx, Poly.dy, chart, lin, offset, mixed, Q]
  field_simp
  have hs : σ p r = -1 ∨ σ p r = 1 := by unfold σ; split <;> simp
  rcases hs with hs | hs <;> rw [hs] <;> simp only [c, Params.k] <;> ring

/-- A polynomial valid also at the singular ordinate Y = 0. -/
theorem damping_eq (hr : p.k * r ^ 2 - r = p.C) (hc : c p r ≠ 0) (z : Plane) :
    dampingNumerator p r z = mixed p r * (chart p r z).2 ^ 2 +
      offset p r * (chart p r z).2 - (1 + 2 * Q p r) * G p r := by
  rw [dampingNumerator, projected_trace p r hc, vertical p r hr hc]
  ring

def ordinate (y : ℝ) : ℝ := (chart p r (zeroTraceLine p y)).2

theorem ordinate_sub (hq : 1 + 2 * p.q ≠ 0) (hc : c p r ≠ 0) (u v : ℝ) :
    ordinate p r u - ordinate p r v = p.t * |c p r| * (1 + 2 * Q p r) * (u - v) := by
  have he : c p r * Q p r = r := mul_div_cancel₀ _ hc
  rw [← σ_c]
  simp only [ordinate, chart, zeroTraceLine, c] at he ⊢
  linear_combination -2 * p.t * σ p r * (u - v) * he -
    r * σ p r * (u - v) * p.t_mul hq

/-- Evaluate the new damping polynomial at the two zeros of the old one. -/
theorem old_zeros (ha : 0 < p.A) (hq : 1 + 2 * p.q ≠ 0) {y : ℝ}
    (hy : y = -1 ∨ y = p.A) :
    dampingNumerator p r (zeroTraceLine p y) = (1 + 2 * Q p r) * σ p r * p.R y := by
  have hne : y ≠ 0 := by rcases hy with rfl | rfl <;> linarith
  have he : zeroTraceLine p y = (p.xNull y, y) := by
    rw [Params.xNull_eq]
    refine Prod.ext ?_ rfl
    change -p.t * (1 - p.A + y) = -p.A * p.t / y
    rw [eq_div_iff hne]
    rcases hy with rfl | rfl <;> ring
  rw [dampingNumerator, zeroTrace p hq, he, p.field_nullcline hne]
  unfold lin
  ring

/-- Two projected zeros, labelled by their original ordinates. The assumption
on the leading coefficient covers the positive and negative exponents used in
the proof. The factorization holds throughout the plane. -/
theorem damping_roots_of_signs (hpos : 0 < p.A) (hq₀ : 0 < p.q)
    (hα : 0 < p.α) (hβ : 0 < p.β) (hr : p.k * r ^ 2 - r = p.C) (hc : c p r ≠ 0)
    (hB : 0 < (1 + 2 * Q p r) * σ p r * mixed p r) :
    ∃ v l : ℝ, -1 < v ∧ v < p.A ∧ p.A < l ∧ ∀ z : Plane,
      dampingNumerator p r z = mixed p r *
        ((chart p r z).2 - ordinate p r v) * ((chart p r z).2 - ordinate p r l) := by
  have hq : 0 < 1 + 2 * p.q := by linarith [hq₀]
  have hD := (mul_ne_zero_iff.mp hB.ne').2
  have hQ := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hB.ne').1).1
  let m := p.t * |c p r| * (1 + 2 * Q p r)
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hq.ne') (abs_ne_zero.mpr hc)) hQ
  let H := fun y => dampingNumerator p r (zeroTraceLine p y) * mixed p r
  have hcont : Continuous H := by
    unfold H dampingNumerator zeroTraceLine chart lin Field.eval Field.trace Poly.eval Poly.dx Poly.dy
    fun_prop
  have hA : 0 < 1 + p.A := by linarith [hpos]
  have hminus : 0 < H (-1) := by
    have hR : 0 < p.R (-1) := (div_pos_iff_of_pos_right hA).mp
      hβ
    dsimp only [H]
    rw [old_zeros p r hpos hq.ne' (.inl rfl), mul_right_comm]
    exact mul_pos hB hR
  have hplus : H p.A < 0 := by
    have hR : p.R p.A < 0 := neg_pos.mp ((div_pos_iff_of_pos_right hA).mp hα)
    dsimp only [H]
    rw [old_zeros p r hpos hq.ne' (.inr rfl), mul_right_comm]
    exact mul_neg_of_pos_of_neg hB hR
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ p.A by linarith)
    hcont.continuousOn (show 0 ∈ Icc (H p.A) (H (-1)) from ⟨hplus.le, hminus.le⟩)
  have hv₁ : -1 < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact hminus.ne' hv')
  have hv₂ : v < p.A := lt_of_le_of_ne hv.2 (by rintro rfl; exact hplus.ne hv')
  have hv₀ := (mul_eq_zero.mp hv').resolve_right hD
  let l := v + (-offset p r / mixed p r - 2 * ordinate p r v) / m
  have hsum : mixed p r * (ordinate p r l + ordinate p r v) = -offset p r := by
    have he : ordinate p r l - ordinate p r v = m * (l - v) := ordinate_sub p r hq.ne' hc l v
    have he' : m * (l - v) = -offset p r / mixed p r - 2 * ordinate p r v := by
      rw [show l - v = (-offset p r / mixed p r - 2 * ordinate p r v) / m by
        dsimp only [l]; ring, mul_div_cancel₀ _ hm]
    rw [he'] at he
    have ht : ordinate p r l + ordinate p r v = -offset p r / mixed p r := by linarith only [he]
    rw [ht, mul_div_cancel₀ _ hD]
  have hfac (z : Plane) :
      dampingNumerator p r z = mixed p r *
        ((chart p r z).2 - ordinate p r v) * ((chart p r z).2 - ordinate p r l) := by
    rw [damping_eq p r hr hc] at hv₀ ⊢
    unfold ordinate at hsum ⊢
    linear_combination hv₀ + ((chart p r z).2 - (chart p r (zeroTraceLine p v)).2) * hsum
  refine ⟨v, l, hv₁, hv₂, ?_, hfac⟩
  have he : H p.A = (mixed p r * m) ^ 2 * (p.A - v) * (p.A - l) := by
    dsimp only [H]
    rw [hfac]
    change mixed p r * (ordinate p r p.A - ordinate p r v) *
      (ordinate p r p.A - ordinate p r l) * mixed p r = _
    rw [ordinate_sub p r hq.ne' hc, ordinate_sub p r hq.ne' hc]
    unfold m
    ring
  rw [he] at hplus
  apply sub_neg.mp
  exact neg_of_mul_neg_right hplus (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv₂.le))

theorem damping_roots (ha : p.admissible) (hr : p.k * r ^ 2 - r = p.C) (hc : c p r ≠ 0)
    (hB : 0 < (1 + 2 * Q p r) * σ p r * mixed p r) :
    ∃ v l : ℝ, -1 < v ∧ v < p.A ∧ p.A < l ∧ ∀ z : Plane,
      dampingNumerator p r z = mixed p r *
        ((chart p r z).2 - ordinate p r v) * ((chart p r z).2 - ordinate p r l) :=
  damping_roots_of_signs p r ha.1 ha.2.1.1 ha.2.2.1 (ha.2.1.2.2.2.trans ha.2.2.2.1) hr hc hB

theorem plus_criterion (hp : p.angular) :
    (1 + p.q) * c p (plus p) < 2 * p.q * plus p := by
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have hq : 0 < 1 + 2 * p.q := by linarith [hp.1]
  have ht : 0 < p.t := inv_pos.mpr hq
  have hd := Real.sqrt_lt_sqrt (sq_nonneg p.t) (disc_gt p hp)
  rw [Real.sqrt_sq ht.le] at hd
  have he : 2 * (2 * p.q * plus p - (1 + p.q) * c p (plus p)) =
      Real.sqrt (disc p) * (1 + 2 * p.q) - 1 := by
    unfold plus c
    field_simp
    unfold Params.k
    ring
  linarith only [he, p.t_mul hq.ne', mul_lt_mul_of_pos_right hd hq]

/-- Positive-exponent chart (§12.2). -/
def lowerH : ℝ := Q p (plus p) - 1
def lowerB : ℝ := 2 * lowerH p * p.q + p.q - 1
def lowerP : ℝ := 2 * lowerH p + 3
def uN : ℝ := lowerH p * p.q / lowerB p
def lowerGamma : ℝ := (lowerH p + 1) * (lowerH p + 2) / lowerP p ^ 2
def lowerB₁ : ℝ := (lowerGamma p - uN p * (1 - uN p)) / lowerH p

theorem lower_exponent (hp : p.angular) (hl : p.C < crit p) :
    1 < p.k / (2 * p.q) ∧ p.k / (2 * p.q) < lowerH p ∧ 0 < lowerB p := by
  have hq : 0 < 2 * p.q := by linarith [hp.1]
  have hc := (cPlus_sign p hp).1.mpr hl
  have h1 : 1 < p.k / (2 * p.q) := by
    rw [lt_div_iff₀ hq, Params.k]
    linarith [hp.2.1]
  have hb : 1 + p.q < 2 * p.q * Q p (plus p) := by
    rw [Q, ← mul_div_assoc, lt_div_iff₀ hc]
    exact plus_criterion p hp
  refine ⟨h1, ?_, ?_⟩
  · rw [div_lt_iff₀ hq, lowerH, Params.k]
    linarith only [hb]
  · unfold lowerB lowerH
    linarith only [hb]

theorem lower_coefficients (hp : p.angular) (hl : p.C < crit p) :
    0 < lowerP p ∧ lowerH p + 2 < lowerP p * uN p ∧
      0 < lowerB₁ p ∧ lowerGamma p < 1 / 4 := by
  obtain ⟨h₁, h₂, hB⟩ := lower_exponent p hp hl
  have hH := h₁.trans h₂
  have hP : 0 < lowerP p := by unfold lowerP; linarith
  have hq : 0 < 1 - 2 * p.q := by linarith [hp.2.1]
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have he : lowerP p * uN p - lowerH p - 2 =
      ((1 - 2 * p.q) * lowerH p + 2 * p.k) / lowerB p := by
    unfold uN
    field_simp
    unfold lowerP lowerB Params.k
    ring
  have hu : lowerH p + 2 < lowerP p * uN p := by
    have ht : 0 < ((1 - 2 * p.q) * lowerH p + 2 * p.k) / lowerB p := by positivity
    linarith
  refine ⟨hP, hu, ?_, ?_⟩
  · have ht : lowerB₁ p = ((lowerP p * uN p - lowerH p - 1) *
        (lowerP p * uN p - lowerH p - 2)) / (lowerP p ^ 2 * lowerH p) := by
      unfold lowerB₁ lowerGamma
      field_simp
      unfold lowerP
      ring
    rw [ht]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  · rw [lowerGamma, div_lt_iff₀ (sq_pos_of_pos hP), lowerP]
    nlinarith only []

/-- The reflected exponent can enter the proof only when q > 1/4. -/
theorem reflected_range (hp : p.angular) (hu : crit p < p.C)
    (ht : 1 - 2 * p.q ≤ aMinus p * p.q) :
    1 / 4 < p.q ∧ 1 < aMinus p ∧ aMinus p < 3 := by
  obtain ⟨_, hm, _⟩ := upper_exponents p hp hu
  have hq : 0 < 1 - 2 * p.q := by linarith [hp.2.1]
  have hm' := (lt_div_iff₀ hq).mp hm
  have hprod : (1 - p.q) * (1 - 4 * p.q) < 0 := by
    nlinarith only [mul_lt_mul_of_pos_right hm' hp.1, mul_le_mul_of_nonneg_right ht hq.le]
  have h4 := neg_of_mul_neg_right hprod (show 0 ≤ 1 - p.q by linarith [hp.2.1])
  refine ⟨by linarith, ?_, hm.trans ((div_lt_iff₀ hq).mpr (by linarith [hp.2.1]))⟩
  apply lt_of_mul_lt_mul_right _ hp.1.le
  linarith [hp.2.1]

/-- Direction tests in the five rows of §12.7. -/
def used : Prop := r = plus p ∨
  (r = minus p ∧ crit p < p.C ∧ 1 - 2 * p.q ≤ aMinus p * p.q)

theorem used_data (hp : p.angular) (hn : p.nonexceptional) (hu : used p r) :
    p.k * r ^ 2 - r = p.C ∧ c p r ≠ 0 ∧ 0 < (1 + 2 * Q p r) * σ p r * mixed p r := by
  have hq := hp.1
  have he : (1 + 2 * Q p r) * σ p r * mixed p r =
      (1 + 2 * Q p r) * (2 * p.q * Q p r - 1 - p.q) := by
    unfold mixed
    linear_combination (1 + 2 * Q p r) * (2 * p.q * Q p r - 1 - p.q) * σ_sq p r
  rw [he]
  have hneg (x : ℝ) (hx : x < -1) : 0 < (1 + 2 * x) * (2 * p.q * x - 1 - p.q) := by
    have hqx := mul_neg_of_pos_of_neg hq (show x < 0 by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  obtain ⟨_, _, hplus, hminus, _⟩ := roots p hp
  rcases hu with rfl | ⟨rfl, hu, ht⟩
  · refine ⟨hplus, mt (cPlus_sign p hp).2.2.mp hn, ?_⟩
    rcases lt_or_gt_of_ne (show p.C ≠ crit p from hn) with hl | hu
    · obtain ⟨hh, hh', hB⟩ := lower_exponent p hp hl
      unfold lowerB lowerH at hB
      unfold lowerH at hh'
      exact mul_pos (by linarith) (by linarith)
    · have ha := (upper_exponents p hp hu).2.2.2
      unfold a at ha
      exact hneg _ (by linarith)
  · have hm := (reflected_range p hp hu ht).2.1
    unfold aMinus at hm
    exact ⟨hminus, (cMinus_pos p hp).ne', hneg _ (by linarith)⟩

/-- For either direction used by the single-orbit test, the projected
quadratic has distinct damping zeros straddling the old upper section.
No hypothesis on the shape of the disk is needed. -/
theorem used_roots (ha : p.admissible) (hn : p.nonexceptional) (hu : used p r) :
    ∃ v l : ℝ, -1 < v ∧ v < p.A ∧ p.A < l ∧ ∀ z : Plane,
      dampingNumerator p r z = mixed p r *
        ((chart p r z).2 - ordinate p r v) * ((chart p r z).2 - ordinate p r l) := by
  obtain ⟨hr, hc, hB⟩ := used_data p r ha.2.1 hn hu
  exact damping_roots p r ha hr hc hB

end
end FourCycles.Oblique
