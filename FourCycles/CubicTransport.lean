module

public import FourCycles.CubicIntervals
public import FourCycles.Response

@[expose] public section

/-!
# Transport of the section polynomial

We compute the tangent variation of a frozen normalized model
directly in velocity coordinates. The differential laws hold at
a regular section. A nonzero residue of the tangent variation
gives the one-sided comparison inequality at the pole.
-/

noncomputable section

namespace FourCycles.Cubic.Closure

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Coordinates

variable {z : ℝ} (c : Coordinates z)

def α := c.p * c.n
def μ := 1 / (2 * c.d)
def force := c.a₀ / c.coeff.a₁
def speed := (1 - z ^ 2) / 2 - 2 * z * c.force / (c.p + c.n)

theorem alpha_eq : c.α = (1 - z ^ 2) / (4 * z) := by
  have hd := c.d_pos
  have hz := c.z_pos
  have ho := sub_pos.mpr c.z_lt_one
  unfold α p n
  field_simp
  linarith only [c.normalized]

theorem mu_eq : c.μ = c.α * (c.p - c.n) := by
  have hd := c.d_pos
  have hz := c.z_pos
  have ho := sub_pos.mpr c.z_lt_one
  unfold μ α p n
  field_simp
  linarith only [c.normalized]

theorem mu_pos : 0 < c.μ := one_div_pos.mpr (mul_pos (by norm_num) c.d_pos)

theorem mu_ratios :
    c.μ / c.p = (1 - z) / 2 ∧ c.μ / c.n = (1 + z) / 2 ∧
    c.μ / c.p ^ 3 = 2 * z * (1 - z) / (1 + z) ^ 2 ∧
    c.μ / c.n ^ 3 = 2 * z * (1 + z) / (1 - z) ^ 2 ∧
    3 * c.μ / c.p ^ 5 = 24 * z ^ 2 * (1 - z) / (1 + z) ^ 4 ∧
    3 * c.μ / c.n ^ 5 = 24 * z ^ 2 * (1 + z) / (1 - z) ^ 4 := by
  have hd := c.d_pos
  have hz := c.z_pos
  have ho := sub_pos.mpr c.z_lt_one
  have h₂ := c.normalized
  have h₄ := congrArg (fun a : ℝ => a ^ 2) h₂
  unfold μ p n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> linarith only [h₂, h₄]

/-- Variation (z/2 + μ/v)f + αL Df of the normalized polynomial.
The velocity multiple is a polynomial at zero. -/
def tangent : Variation :=
  let a := c.coeff
  ⟨c.μ * a.a₀ - c.α ^ 2 * a.a₁,
    z / 2 * a.a₀ - 2 * c.α ^ 2 * a.a₂,
    (z / 2 + c.α) * a.a₁ - c.μ * a.a₂ - 3 * c.α ^ 2 * a.a₃,
    (z / 2 + 2 * c.α) * a.a₂ - 2 * c.μ * a.a₃,
    (z / 2 + 3 * c.α) * a.a₃⟩

theorem weighted_tangent (v : ℝ) : c.tangent.weighted v =
    (z / 2 * v + c.μ) * c.f v + c.α * c.L v *
      (c.coeff.a₁ + 2 * c.coeff.a₂ * v + 3 * c.coeff.a₃ * v ^ 2) := by
  rw [← c.coeff_value]
  simp only [tangent, Variation.weighted, Variation.value, show c.coeff.res = 0 from rfl,
    zero_div, zero_add, c.mu_eq, L, α]
  ring

/-- The moving section changes both kinetic energies by the same
amount. The tangent residue records that rate times a₁. -/
theorem residue (hr : c.coeff.a₁ ≠ 0) :
    c.tangent.res = -(1 - z ^ 2) / (8 * z ^ 2) * c.speed * c.coeff.a₁ := by
  have hA : c.coeff.a₀ = c.a₀ := rfl
  have h : c.μ * (c.p + c.n) = c.α := by
    rw [c.mu_eq]
    linear_combination c.α * c.normalized_energy.1
  have hp := c.p_pos
  have hn := c.n_pos
  have hz := c.z_pos
  simp only [tangent, hA, speed, force, (eq_div_iff (add_pos hp hn).ne').mpr h, c.alpha_eq]
  field_simp
  ring

theorem end_tangent {v : ℝ} (hv : v ≠ 0) (he : c.L v = 0) :
    c.tangent.value v = (z / 2 + c.μ / v) * c.f v ∧
    c.tangent.D v = -c.μ / v ^ 3 * c.f v + (z / 2 + 2 * c.α) * c.coeff.D v ∧
    c.tangent.DD v = 3 * c.μ / v ^ 5 * c.f v - c.μ / v ^ 3 * c.coeff.D v +
      (z / 2 + 4 * c.α - c.μ / v) * c.coeff.DD v := by
  have h : c.μ = (c.α * v ^ 2 - c.α ^ 2) / v := by
    apply (eq_div_iff hv).mpr
    rw [c.mu_eq]
    unfold L at he
    unfold α
    linear_combination -c.p * c.n * he
  rw [← c.coeff_value]
  simp only [tangent, Variation.value, Variation.D, Variation.DD,
    show c.coeff.res = 0 from rfl, zero_div, zero_add, h]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

def linearG (g : Variation) (v : ℝ) :=
  g.value v * c.coeff.DD v + c.f v * g.DD v - c.coeff.D v * g.D v

theorem G_tangent {v : ℝ} (hv : v ≠ 0) (he : c.L v = 0) :
    c.linearG c.tangent v =
      (c.f v * c.coeff.DD v - c.coeff.D v ^ 2 / 2) / z + 3 * c.μ / v ^ 5 * c.f v ^ 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := c.end_tangent hv he
  have hz := c.z_pos
  rw [linearG, h₀, h₁, h₂, c.alpha_eq]
  field_simp
  ring

/-- The normalized tangent preserves the linearized closure equation. -/
theorem tangent_moment (hp : c.Positive) (hc : c.Closed) : c.moment c.tangent = 0 := by
  have hm := (neg_nonpos.mpr c.n_pos.le).trans c.p_pos.le
  let g := fun x => c.α * c.L x / c.f x
  have hg (x : ℝ) (hx : x ∈ uIcc (-c.n) c.p) :
      HasDerivAt g ((z / 2 + 2 * c.α) * (x / c.f x) - c.tangent.weighted x / c.f x ^ 2) x := by
    rw [uIcc_of_le hm] at hx
    have hz := hp _ hx
    have hv := hasDerivAt_id' x
    have hl : HasDerivAt c.L (2 * x + c.n - c.p) x := by
      apply ((hv.sub_const c.p).mul (hv.add_const c.n)).congr_deriv
      ring
    have hf : HasDerivAt c.f (c.coeff.a₁ + 2 * c.coeff.a₂ * x + 3 * c.coeff.a₃ * x ^ 2) x := by
      rw [← c.coeff_value]
      unfold Variation.value
      simp only [show c.coeff.res = 0 from rfl, zero_div, zero_add]
      apply ((((hv.const_mul c.coeff.a₁).const_add c.coeff.a₀).add
        ((hv.pow 2).const_mul c.coeff.a₂)).add ((hv.pow 3).const_mul c.coeff.a₃)).congr_deriv
      dsimp
      ring
    apply ((hl.const_mul c.α).fun_div hf hz.ne').congr_deriv
    rw [c.weighted_tangent, c.mu_eq]
    field_simp
    ring
  have hh : Continuous c.tangent.weighted := by unfold Variation.weighted; fun_prop
  have h₁ : IntervalIntegrable (fun x => x / c.f x) volume (-c.n) c.p :=
    (continuousOn_id.div c.continuous_f.continuousOn (fun x hx => (hp _ hx).ne')).intervalIntegrable_of_Icc hm
  have h₂ : IntervalIntegrable (fun x => c.tangent.weighted x / c.f x ^ 2) volume (-c.n) c.p :=
    (hh.continuousOn.div (c.continuous_f.continuousOn.pow 2)
      (fun x hx => pow_ne_zero 2 (hp x hx).ne')).intervalIntegrable_of_Icc hm
  have hi := h₁.const_mul (z / 2 + 2 * c.α)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hi.sub h₂)
  rw [intervalIntegral.integral_sub hi h₂, intervalIntegral.integral_const_mul,
    show (∫ x in (-c.n)..c.p, x / c.f x) = 0 from hc] at he
  simpa [g, L, moment] using he

/-- Frozen-model rates of the two endpoint values and both responses. -/
theorem tangent_laws {t : ℝ} (hE : c.E = Real.exp (t / 2)) (hM : c.M = Real.exp (-t / 2)) :
    c.tangent.value c.p = c.E / 2 ∧ c.tangent.value (-c.n) = -c.M / 2 ∧
    c.tangent.D c.p - c.tangent.D (-c.n) = c.T / (2 * z) - Response.B t z ∧
    c.linearG c.tangent c.p - c.linearG c.tangent (-c.n) = c.G / z + Response.C t z := by
  have hp := c.p_pos.ne'
  have hn := neg_ne_zero.mpr c.n_pos.ne'
  have hl : c.L c.p = 0 := by simp [L]
  have hr : c.L (-c.n) = 0 := by simp [L]
  obtain ⟨ep, dp, _⟩ := c.end_tangent hp hl
  obtain ⟨en, dn, _⟩ := c.end_tangent hn hr
  obtain ⟨u, v, u₃, v₃, u₅, v₅⟩ := c.mu_ratios
  have he := c.end_values
  have hα : z / 2 + 2 * c.α = 1 / (2 * z) := by
    rw [c.alpha_eq]
    field_simp [c.z_pos.ne']
    ring
  have hs (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ep, he.1, u]
    ring
  · rw [en, he.2, div_neg, v]
    ring
  · rw [dp, dn, he.1, he.2, hα, show (-c.n) ^ 3 = -(c.n ^ 3) by ring, neg_div_neg_eq,
      neg_div, u₃, v₃, T, Response.B, ← hE, ← hM]
    ring
  · rw [c.G_tangent hp hl, c.G_tangent hn hr, he.1, he.2,
      show (-c.n) ^ 5 = -(c.n ^ 5) by ring, div_neg, u₅, v₅, G, Response.C,
      ← hs t, ← hs (-t), ← hE, ← hM]
    ring

/-- Difference of tangent variations with free residue. It need not
be divisible by a₁ at the pole. -/
structure Change (g : Variation) (r rate : ℝ) : Prop where
  residue : g.res = r
  launch : g.weighted c.p = 0
  terminal : g.weighted (-c.n) = 0
  first : g.D c.p - g.D (-c.n) = rate
  closure : c.moment g = 0

theorem change_shape (hf : c.Positive) (hc : c.Closed) {g : Variation} {s t : ℝ}
    (hg : c.Change g s t) :
    g = c.shape (s / (c.p * c.n) ^ 2) (t / (2 * (c.p + c.n)))
      (s * z * c.d ^ 2 * c.w.I₂ / (c.p * c.n * c.N) -
        t * z * c.w.I₁ / (2 * (c.p + c.n) * c.N)) := by
  obtain ⟨C, he⟩ := c.endpoint_shape g t hg.launch hg.terminal hg.first
  rw [hg.residue] at he
  have hh := hg.closure
  rw [he, c.moment_shape hf] at hh
  have hp := c.p_pos
  have hn := c.n_pos
  have hz := c.z_pos
  have hd := c.d_pos
  have ha := c.a₀_pos
  have hN := c.N_ne hf hc
  rw [he]
  congr 1
  field_simp at hh ⊢
  linarith only [hh]

/-- A free residue is essential for the comparison at the pole. -/
theorem change_response (hf : c.Positive) (hc : c.Closed) {g : Variation} {s t : ℝ}
    (hg : c.Change g s t) :
    c.S g - t * c.coeff.D (-c.n) =
      -s * (2 * (c.p + c.n) * c.a₀ * c.d ^ 4 / (c.p * c.n)) * c.w.secondRatio +
        t * (c.a₀ * c.d ^ 2 * c.w.firstRatio) := by
  rw [c.change_shape hf hc hg, c.S_shape, c.S_basis.1, c.S_basis.2.1, c.S_basis.2.2]
  have hp := c.p_pos
  have hn := c.n_pos
  have hz := c.z_pos
  have hb := c.b_ne
  have hw := c.w.b_pos
  have hN := (c.w.integral_inequalities (c.admissible hf) ((c.closed_iff hf).mp hc)).1
  unfold N Weights.firstRatio Weights.secondRatio
  field_simp
  ring

private def diff (g k : Variation) := Variation.combination 1 (-1) 0 g k k

private theorem diff_eq (g k : Variation) (v : ℝ) :
    (diff g k).weighted v = g.weighted v - k.weighted v ∧
    (diff g k).D v = g.D v - k.D v ∧ (diff g k).DD v = g.DD v - k.DD v := by
  simp only [diff, Variation.weighted_combination, Variation.D_combination,
    Variation.DD_combination, one_mul, neg_one_mul, zero_mul, add_zero, sub_eq_add_neg]
  exact ⟨True.intro, True.intro, True.intro⟩

private theorem moment_diff (hp : c.Positive) (g k : Variation) :
    c.moment (diff g k) = c.moment g - c.moment k := by
  have hi (v : Variation) :
      IntervalIntegrable (fun y => v.weighted y / c.f y ^ 2) volume (-c.n) c.p := by
    have hh : Continuous v.weighted := by unfold Variation.weighted; fun_prop
    exact (hh.continuousOn.div (c.continuous_f.continuousOn.pow 2)
      (fun x hx => pow_ne_zero 2 (hp x hx).ne')).intervalIntegrable_of_Icc
        ((neg_nonpos.mpr c.n_pos.le).trans c.p_pos.le)
  unfold moment
  rw [← intervalIntegral.integral_sub (hi g) (hi k)]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [(diff_eq g k v).1, sub_div]

def gain := (2 * (c.p + c.n) * c.a₀ * c.d ^ 4 / (c.p * c.n)) * c.w.secondRatio
def rateT := c.a₀ * c.d ^ 2 * c.w.firstRatio

theorem gain_pos (hp : c.Positive) (hc : c.Closed) : 0 < c.gain := by
  have h := (c.w.ratios (c.admissible hp) ((c.closed_iff hp).mp hc)).1
  have h₁ := c.p_pos
  have h₂ := c.n_pos
  have h₃ := c.a₀_pos
  have h₄ := c.d_pos
  unfold gain
  positivity

private theorem tangent_change {t y : ℝ} {g : Variation} (hp : c.Positive) (hc : c.Closed)
    (hE : c.E = Real.exp (t / 2)) (hM : c.M = Real.exp (-t / 2))
    (hl : g.value c.p = c.E / 2) (hr : g.value (-c.n) = -c.M / 2)
    (hT : g.D c.p - g.D (-c.n) = y) (hm : c.moment g = 0) :
    c.Change (diff g c.tangent) (g.res - c.tangent.res)
      (y - (c.T / (2 * z) - Response.B t z)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.tangent_laws hE hM
  let j := diff g c.tangent
  let d := y - (c.T / (2 * z) - Response.B t z)
  have heq : c.Change j (g.res - c.tangent.res) d := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold j diff Variation.combination
      ring
    · rw [show j.weighted c.p = _ from (diff_eq _ _ _).1, ← g.regular c.p_pos.ne',
        ← c.tangent.regular c.p_pos.ne', hl, h₁, sub_self]
    · have hn := neg_ne_zero.mpr c.n_pos.ne'
      rw [show j.weighted (-c.n) = _ from (diff_eq _ _ _).1,
        ← g.regular hn, ← c.tangent.regular hn, hr, h₂, sub_self]
    · unfold d j
      rw [(diff_eq _ _ _).2.1, (diff_eq _ _ _).2.1]
      linarith only [hT, h₃]
    · unfold j
      rw [c.moment_diff hp, hm, c.tangent_moment hp hc, sub_self]
  exact heq

/-- At the frozen-model rates the actual coefficient variation
must equal the frozen one. In particular a₃ is transported by a
homogeneous equation, which preserves the affine edge. -/
theorem tangent_coeffs {t : ℝ} {g : Variation} (hp : c.Positive) (hc : c.Closed)
    (hE : c.E = Real.exp (t / 2)) (hM : c.M = Real.exp (-t / 2))
    (hl : g.value c.p = c.E / 2) (hr : g.value (-c.n) = -c.M / 2)
    (hT : g.D c.p - g.D (-c.n) = c.T / (2 * z) - Response.B t z) (hm : c.moment g = 0)
    (hs : g.res = c.tangent.res) :
    g.a₀ = c.tangent.a₀ ∧ g.a₁ = c.tangent.a₁ ∧ g.a₃ = (z / 2 + 3 * c.α) * c.coeff.a₃ := by
  have h := c.tangent_change hp hc hE hM hl hr hT hm
  rw [hs, sub_self, sub_self] at h
  have hv := c.change_shape hp hc h
  have h₀ := congrArg Variation.a₀ hv
  have h₁ := congrArg Variation.a₁ hv
  have h₃ := congrArg Variation.a₃ hv
  simp only [diff, shape, Variation.combination, one_mul, neg_one_mul, zero_div,
    zero_mul, add_zero, sub_zero] at h₀ h₁ h₃
  simp only [tangent] at h₃
  exact ⟨by linarith only [h₀],by linarith only [h₁],by linarith only [h₃]⟩

theorem tangent_cubic {t : ℝ} {g : Variation} (hp : c.Positive) (hc : c.Closed)
    (hE : c.E = Real.exp (t / 2)) (hM : c.M = Real.exp (-t / 2))
    (hl : g.value c.p = c.E / 2) (hr : g.value (-c.n) = -c.M / 2)
    (hT : g.D c.p - g.D (-c.n) = c.T / (2 * z) - Response.B t z) (hm : c.moment g = 0)
    (hs : g.res = c.tangent.res) :
    g.a₃ = (z / 2 + 3 * c.α) * c.coeff.a₃ :=
  (c.tangent_coeffs hp hc hE hM hl hr hT hm hs).2.2

/-- Linear response along any varying family. At both endpoints
the value of the section polynomial changes as in the frozen model. -/
theorem tangent_comparison {t y : ℝ} {g : Variation} (hp : c.Positive) (hc : c.Closed)
    (hE : c.E = Real.exp (t / 2)) (hM : c.M = Real.exp (-t / 2))
    (hl : g.value c.p = c.E / 2) (hr : g.value (-c.n) = -c.M / 2)
    (hT : g.D c.p - g.D (-c.n) = y) (hm : c.moment g = 0) :
    c.linearG g c.p - c.linearG g (-c.n) = c.G / z + Response.C t z +
      (c.tangent.res - g.res) * c.gain + (y - (c.T / (2 * z) - Response.B t z)) * c.rateT := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.tangent_laws hE hM
  let j := diff g c.tangent
  let d := y - (c.T / (2 * z) - Response.B t z)
  have heq : c.Change j (g.res - c.tangent.res) d := c.tangent_change hp hc hE hM hl hr hT hm
  have hi : c.linearG g c.p - c.linearG g (-c.n) =
      (c.linearG c.tangent c.p - c.linearG c.tangent (-c.n)) + (c.S j - d * c.coeff.D (-c.n)) := by
    rw [← heq.first]
    unfold linearG S T j
    rw [hl, hr, h₁, h₂, c.end_values.1, c.end_values.2,
      (diff_eq _ _ _).2.1, (diff_eq _ _ _).2.1,
      (diff_eq _ _ _).2.2, (diff_eq _ _ _).2.2]
    ring
  rw [hi, h₄, c.change_response hp hc heq]
  unfold gain rateT d
  ring

end Coordinates
end FourCycles.Cubic.Closure
