module

public import FourCycles.CubicModelLeg
public import FourCycles.CubicClip

@[expose] public section

/-!
# Realization of both open strips and the pole

The section coefficients determine the force and the two legs.
This establishes the recovered slope and the normalized duration
of the polynomial models used in both direct comparisons.
-/

noncomputable section

namespace FourCycles.Cubic.ModelFlight

open Set Filter Closure
open scoped Topology

variable {t z T : ℝ}

structure Datum (t z T : ℝ) extends Chart.Match (Motion.E t) (Motion.M t) z T where
  linear : 0 ≤ c.coeff.a₁
  cubic : 0 ≤ c.coeff.a₃

namespace Datum

theorem exists_iff : Nonempty (Datum t z T) ↔ (t, z, T) ∈ Strip.strip := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.toMatch.domain, ?_⟩
    change 0 ≤ (Chart.coeff _ _ _ _).a₁ ∧ 0 ≤ (Chart.coeff _ _ _ _).a₃
    rw [p.toMatch.coeff_eq]
    exact ⟨p.linear, p.cubic⟩
  · rintro ⟨h, hl, hc⟩
    obtain ⟨p⟩ := h.exists_match
    exact ⟨⟨p, p.coeff_eq ▸ hl, p.coeff_eq ▸ hc⟩⟩

theorem regular (h : ModelDomain t z T) : ∃ p : Datum t z T, 0 < p.c.coeff.a₁ := by
  obtain ⟨q, hq⟩ := h.polynomial
  have hl : Chart.Allowed (Motion.E t) (Motion.M t) z T := by
    apply (Strip.allowed h.1).mpr
    exact h.2.imp_left (fun h => ⟨h.1, Ioc_subset_Icc_self h.2⟩)
  exact ⟨⟨q, hq.le, q.coeff_eq ▸ hl.2.2⟩, hq⟩

variable (m : Datum t z T)

def poly : Polynomial where
  A := Real.sqrt m.c.a₀
  s := m.c.coeff.a₁ / (3 * Real.sqrt m.c.a₀)
  c := m.c.coeff.a₂
  d := m.c.coeff.a₃
  A_pos := Real.sqrt_pos.mpr m.c.a₀_pos
  s_nonneg := div_nonneg m.linear (by positivity)
  d_nonneg := m.cubic
  regular := by
    rcases m.cubic.eq_or_lt with he | he
    · exact Or.inl (div_pos (m.toMatch.affine_signs he.symm).1
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr m.c.a₀_pos)))
    · exact Or.inr he

theorem square : m.poly.A ^ 2 = m.c.a₀ := Real.sq_sqrt m.c.a₀_pos.le

theorem linear_eq : 3 * m.poly.A * m.poly.s = m.c.coeff.a₁ :=
  mul_div_cancel₀ _ (mul_ne_zero (by norm_num) m.poly.A_pos.ne')

theorem polynomial : m.poly.f = m.c.f := by
  rw [← m.c.coeff_value]
  funext v
  simp only [Polynomial.f, m.square, m.linear_eq, Variation.value, show m.c.coeff.res = 0 from rfl,
    zero_div, zero_add]
  rfl

theorem speed : m.poly.W 0 = m.c.force := by
  simp only [Polynomial.W, Polynomial.R_zero, Polynomial.a_zero, Polynomial.b, mul_zero, add_zero,
    Coordinates.force, ← m.square, ← m.linear_eq]
  have h := m.poly.A_pos
  by_cases he : m.poly.s = 0
  · simp [he]
  field_simp

theorem launch_eq : m.poly.f m.c.p = Motion.E t := by rw [m.polynomial, m.c.end_values.1, m.launch]
theorem terminal_eq : m.poly.f (-m.c.n) = Motion.M t := by rw [m.polynomial, m.c.end_values.2, m.terminal]

def pair : m.poly.Pair m.c.p m.c.n := Classical.choice
  (Polynomial.pair m.c.p_pos m.c.n_pos (by rw [m.polynomial]; exact m.positive)
    (by rw [m.polynomial]; exact m.closed))

def flight := m.pair.flight

theorem speeds : m.flight.p.speed 0 = m.c.p ∧ m.flight.n.speed 0 = m.c.n := m.pair.speeds

theorem duration : m.flight.duration = t := by
  rw [flight, m.pair.duration, m.launch_eq, m.terminal_eq, Motion.E, Motion.M, Real.log_exp, Real.log_exp]
  ring

theorem force (x : ℝ) (hx : x ∈ Ioc 0 m.flight.h) : 0 < m.poly.W x := m.pair.force hx

theorem section_force (h : 0 < m.c.coeff.a₁) : 0 < m.poly.W 0 := by
  rw [m.speed]
  exact div_pos m.c.a₀_pos h

theorem normalized : m.flight.p.speed 0 ^ 2 - m.flight.n.speed 0 ^ 2 = 1 := by
  rw [m.speeds.1, m.speeds.2]
  exact m.c.normalized_energy.1

theorem slope_factor : m.poly.s = m.poly.A * m.c.d * (z - m.c.b / 3) := by
  have he := m.linear_eq
  change 3 * m.poly.A * m.poly.s = m.c.a₀ * m.c.d * (3 * z - m.c.b) at he
  rw [← m.square] at he
  apply mul_left_cancel₀ m.poly.A_pos.ne'
  linarith only [he]

def U := (m.c.w.a + 2) / 3 + m.c.w.r - 2 * m.c.b ^ 2 / 27

theorem defect_eq : m.poly.defect = (m.poly.A * m.c.d) ^ 3 * m.c.b * m.U / 9 := by
  rw [Polynomial.defect, m.slope_factor]
  change (2 * _ ^ 3 - _ * (m.c.a₀ * m.c.d ^ 2 * (3 * z ^ 2 - 2 * m.c.b * z + m.c.w.a - 1)) +
    m.c.a₀ * m.c.d ^ 3 * (z ^ 3 - m.c.b * z ^ 2 + (m.c.w.a - 1) * z + m.c.b * (1 + m.c.w.r)) *
    m.poly.A) / 9 = _
  rw [← m.square, U]
  ring

theorem U_pos : 0 < m.U := by
  have hp := m.c.w.a_pos
  have hr := m.c.w.r_pos
  have hle : m.c.b ≤ 3 * z := by
    have h := (mul_nonneg_iff_of_pos_left (mul_pos m.c.a₀_pos m.c.d_pos)).mp m.linear
    exact sub_nonneg.mp h
  have hu : m.c.b < 3 := by linarith only [hle, m.c.z_lt_one]
  by_cases hn : -3 < m.c.b
  · unfold U
    nlinarith only [hp, hr, mul_pos (sub_pos.mpr hu) (sub_pos.mpr hn)]
  have hl := le_of_not_gt hn
  have hb : m.c.b < 0 := by linarith
  have hv : 3 / m.c.b ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · apply (le_div_iff_of_neg hb).mpr; linarith
    · apply (div_le_iff_of_neg hb).mpr; linarith
  have he : m.c.poly (3 / m.c.b) = 27 * m.U / m.c.b ^ 2 := by
    unfold Coordinates.poly Weights.s Weights.δ Weights.h U
    field_simp [hb.ne]
    ring
  have h := m.c.poly_pos m.positive hv
  rw [he, div_pos_iff_of_pos_right (sq_pos_of_ne_zero hb.ne)] at h
  linarith

theorem sign (ht : 0 < t) :
    (0 < m.poly.defect ↔ z < zStar t) ∧ (m.poly.defect < 0 ↔ zStar t < z) := by
  obtain ⟨hl, hu, _⟩ := Strip.signs ht m.c.z_pos.le m.c.z_lt_one
  have hA := m.poly.A_pos
  have hd := m.c.d_pos
  have hU := m.U_pos
  have hp := m.c.a₀_pos
  have hr := m.c.w.r_pos
  have hH := m.toMatch.H_pos
  have he : Strip.σ t z = m.c.a₀ * m.c.b * m.c.w.r / Strip.H t z := by
    unfold Strip.σ Chart.sigma Strip.H
    rw [m.toMatch.data.2.1]
  have he' : m.poly.defect = ((m.poly.A * m.c.d) ^ 3 * m.U / 9 * Strip.H t z / (m.c.a₀ * m.c.w.r)) *
      Strip.σ t z := by
    rw [he, m.defect_eq]
    have hn : Strip.H t z ≠ 0 := hH.ne'
    field_simp
  have h₀ : 0 < Strip.H t z := hH
  have hv : 0 < (m.poly.A * m.c.d) ^ 3 * m.U / 9 * Strip.H t z / (m.c.a₀ * m.c.w.r) := by positivity
  rw [he', mul_pos_iff_of_pos_left hv]
  refine ⟨hl, Iff.trans ?_ hu⟩
  rw [← not_le, ← not_le, mul_nonneg_iff_of_pos_left hv]

end Datum
end FourCycles.Cubic.ModelFlight
