module

public import FourCycles.CubicLimits

@[expose] public section

/-!
# Range of the normalized polynomial chart

In the nonneutral case the raw polynomial chart admits a match
exactly when J and K have the same strict sign. The force family
imposes extra restrictions on the cubic and linear coefficients.
This result describes the closure data before these restrictions.
-/

noncomputable section

namespace FourCycles.Cubic.Closure.Chart

open Set Filter
open scoped Topology ContDiff

variable {E M z T : ℝ}

/-- The domain of the nonneutral comparison chart. -/
structure Domain (E M z T : ℝ) : Prop where
  launch : 0 < E
  terminal : 0 < M
  lower : 0 < z
  upper : z < 1
  sign : 0 < J E M z * K E M z T

theorem Match.domain (q : Match E M z T) : Domain E M z T := by
  refine ⟨q.E_pos, q.M_pos, q.c.z_pos, q.c.z_lt_one, ?_⟩
  rw [q.data.2.1, q.data.2.2]
  have hb := sq_pos_of_ne_zero (mul_ne_zero q.c.a₀_pos.ne' q.c.b_ne)
  linarith only [mul_pos hb q.c.w.r_pos]

theorem Domain.exists_match (q : Domain E M z T) : Nonempty (Match E M z T) := by
  let h := H E M z
  let j := J E M z
  let k := K E M z T
  let σ := j / h
  have hj : |j| < h := J_bound q.launch q.terminal q.lower q.upper
  have hh := (abs_nonneg j).trans_lt hj
  have hs : |σ| < 1 := by rw [show σ = j / h from rfl, abs_div, abs_of_pos hh, div_lt_one hh]; exact hj
  have hp : 0 < σ * (k / h) := by
    rw [show σ = j / h from rfl, div_mul_div_comm]
    exact div_pos q.sign (mul_pos hh hh)
  obtain ⟨a, ⟨ha, he⟩, _⟩ := Root.ratio_surjective hs hp
  have hm := Root.solves (Root.branch_domain hs ha)
  let A := h / a
  have hA : 0 < A := div_pos hh ha
  have h₁ : H E M z / A = a := by change h / (h / a) = a; field_simp
  have h₂ : J E M z / A = σ * a := by change j / (h / a) = j / h * a; field_simp
  have h₃ : K E M z T / A = Root.branch σ a := by
    change k / (h / a) = _
    rw [Root.ratio] at he
    field_simp at he ⊢
    linarith only [he]
  have hJ : J E M z ≠ 0 := left_ne_zero_of_mul q.sign.ne'
  obtain ⟨p, _⟩ := to_match q.launch q.terminal q.lower q.upper hA hJ
    (by rw [h₁, h₂, h₃]; exact hm)
  exact ⟨p⟩

theorem exists_match_iff : Nonempty (Match E M z T) ↔ Domain E M z T :=
  ⟨fun h => h.some.domain, Domain.exists_match⟩

theorem Domain.regular (q : Domain E M z T) (h₁ : 0 < (coeff E M z T).a₁) :
    0 < deriv (fun y => response E M y T) z := by
  obtain ⟨p⟩ := q.exists_match
  rw [p.coeff_eq] at h₁
  exact p.regular h₁

theorem Domain.pole (q : Domain E M z T) (h₁ : (coeff E M z T).a₁ = 0) :
    HasDerivAt (fun y => response E M y T) 0 z ∧
    max 0 (2 * response E M z T / T + z * E) < deriv (response E M z) T ∧
    response E M z T = T * (T / (6 * z) - 2 * (E / (1 + z) - M / (1 - z))) := by
  obtain ⟨p⟩ := q.exists_match
  rw [p.coeff_eq] at h₁
  have hb : p.c.b = 3 * z :=
    (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (mul_pos p.c.a₀_pos p.c.d_pos).ne')).symm
  exact ⟨(p.pole hb).1, (p.pole hb).2, p.pole_value hb⟩

/-- Endpoint normalization, away from the common neutral point. -/
structure Section (E M z : ℝ) : Prop where
  launch : 0 < E
  terminal : 0 < M
  lower : 0 < z
  upper : z < 1
  nonneutral : J E M z ≠ 0

def sigma (E M z : ℝ) := J E M z / H E M z

def first (E M z a : ℝ) :=
  8 * z * H E M z / (1 - z ^ 2) ^ 3 *
    (3 * (sigma E M z + z) + 2 * Root.ratio (sigma E M z) a * (1 - z ^ 2))

def P (σ z a : ℝ) := a * (σ + z) + (Root.branch σ a - z) * (1 - z ^ 2)

theorem Section.H_pos (q : Section E M z) : 0 < H E M z :=
  (abs_nonneg _).trans_lt (J_bound q.launch q.terminal q.lower q.upper)

theorem Section.sigma (q : Section E M z) : |Chart.sigma E M z| < 1 := by
  rw [Chart.sigma, abs_div, abs_of_pos q.H_pos, div_lt_one q.H_pos]
  exact J_bound q.launch q.terminal q.lower q.upper

theorem Section.h_pos (q : Section E M z) : 0 < 1 - z ^ 2 := by
  nlinarith only [q.lower, q.upper]

theorem Match.section_data (q : Match E M z T) : Section E M z :=
  ⟨q.E_pos, q.M_pos, q.c.z_pos, q.c.z_lt_one, q.J_ne⟩

theorem Match.parameter (q : Match E M z T) :
    Root.branch (Chart.sigma E M z) q.c.w.a = q.c.b ∧
    Chart.first E M z q.c.w.a = T ∧
    q.c.coeff.a₃ = q.c.a₀ * q.c.d ^ 3 * P (Chart.sigma E M z) z q.c.w.a := by
  have ha := q.c.w.a_pos
  have hA := q.c.a₀_pos
  have hh := q.section_data.h_pos
  have he : Chart.sigma E M z * q.c.w.a = q.c.b * q.c.w.r := by
    rw [Chart.sigma, q.data.1, q.data.2.1]
    field_simp
  have hb : Root.branch (Chart.sigma E M z) q.c.w.a = q.c.b := by
    have h := q.ratio
    change Root.ratio (Chart.sigma E M z) q.c.w.a = _ at h
    rw [Root.ratio, q.data.1, q.data.2.2] at h
    field_simp at h
    exact h
  refine ⟨hb, ?_, ?_⟩
  · refine Eq.trans ?_ q.first
    rw [Chart.first, Root.ratio, hb, q.data.1, coord_first, ← he]
    field_simp
  · simp only [Coordinates.coeff, P, hb]
    linear_combination -q.c.a₀ * q.c.d ^ 3 * he

theorem Section.at_parameter (q : Section E M z) {a : ℝ} (ha : 0 < a) :
    ∃ m : Match E M z (first E M z a), m.c.w.a = a := by
  let A := H E M z / a
  have hA := div_pos q.H_pos ha
  have hH := q.H_pos
  have hz := q.lower
  have hz' := q.h_pos
  have he₁ : H E M z / A = a := by unfold A; field_simp
  have he₂ : J E M z / A = Chart.sigma E M z * a := by unfold A Chart.sigma; field_simp
  have he₃ : K E M z (first E M z a) / A = Root.branch (Chart.sigma E M z) a := by
    unfold K first Root.ratio A Chart.sigma
    field_simp
    ring
  obtain ⟨m, hm⟩ := to_match (A := A) (T := first E M z a) q.launch q.terminal q.lower q.upper hA
    q.nonneutral (by rw [he₁, he₂, he₃]; exact Root.solves (Root.branch_domain q.sigma ha))
  refine ⟨m, ?_⟩
  have h := m.data.1
  rw [hm] at h
  unfold A at h
  field_simp at h
  exact h.symm

theorem Section.first_smooth (q : Section E M z) {a : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ ∞ (first E M z) a := by
  have h := Root.ratio_smooth q.sigma ha
  unfold first
  fun_prop

theorem Section.first_deriv (q : Section E M z) {a : ℝ} (ha : 0 < a) :
    deriv (first E M z) a =
      16 * z * H E M z / (1 - z ^ 2) ^ 2 * deriv (Root.ratio (Chart.sigma E M z)) a := by
  have h := ((Root.ratio_smooth q.sigma ha).differentiableAt (by simp)).hasDerivAt
  have hi := ((((h.const_mul 2).mul_const (1 - z ^ 2)).const_add
    (3 * (Chart.sigma E M z + z))).const_mul (8 * z * H E M z / (1 - z ^ 2) ^ 3))
  have hp := q.h_pos
  apply HasDerivAt.deriv
  apply hi.congr_deriv
  field_simp
  ring

end FourCycles.Cubic.Closure.Chart
