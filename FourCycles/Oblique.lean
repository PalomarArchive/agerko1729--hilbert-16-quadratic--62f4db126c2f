module

public import FourCycles.Normal
public import Mathlib.Data.Real.Sqrt

@[expose] public section

/-!
# Section 12. Oblique coordinates and coefficient cases

Here `p` denotes the original normalized field and `r` an oblique
direction. The angular root calculations and case split use only the
coefficients. The crossover value for C is excluded by Theorem 16.1.
-/

namespace FourCycles.Oblique
noncomputable section

variable (p : Params)

def disc : ℝ := 1 + 4 * p.k * p.C
def plus : ℝ := (1 + Real.sqrt (disc p)) / (2 * p.k)
def minus : ℝ := (1 - Real.sqrt (disc p)) / (2 * p.k)
def crit : ℝ := p.q / (1 - 2 * p.q) ^ 2
def c (r : ℝ) : ℝ := 1 - (1 - 2 * p.q) * r
def Q (r : ℝ) : ℝ := r / c p r

theorem disc_eq (hp : p.angular) : disc p = p.t ^ 2 + 4 * p.k * p.θ := by
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have he := p.t_mul (show 1 + 2 * p.q ≠ 0 by linarith [hp.1])
  have ht : p.θ = p.C + p.q * (1 + p.q) * p.t ^ 2 / p.k := by
    simp only [Params.θ, Params.t, inv_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [ht, disc]
  field_simp
  linear_combination -(p.t * (1 + 2 * p.q) + 1) * he

theorem disc_gt (hp : p.angular) : p.t ^ 2 < disc p := by
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have hθ := hp.2.2.2
  rw [disc_eq p hp]
  exact lt_add_of_pos_right _ (by positivity)

theorem roots (hp : p.angular) :
    minus p < plus p ∧ 0 < plus p ∧
    p.k * plus p ^ 2 - plus p = p.C ∧ p.k * minus p ^ 2 - minus p = p.C ∧
    p.k * (plus p + minus p) = 1 := by
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have hd : 0 < disc p := (sq_nonneg p.t).trans_lt (disc_gt p hp)
  have hs : 0 < Real.sqrt (disc p) := Real.sqrt_pos.mpr hd
  have hs' : Real.sqrt (disc p) ^ 2 = 1 + 4 * p.k * p.C := Real.sq_sqrt hd.le
  unfold plus minus
  refine ⟨div_lt_div_of_pos_right (by linarith) (by positivity), by positivity, ?_, ?_, ?_⟩
  · field_simp
    nlinarith only [hs']
  · field_simp
    nlinarith only [hs']
  · field_simp
    ring

theorem cMinus_pos (hp : p.angular) : 0 < c p (minus p) := by
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have hq : 0 < 1 - 2 * p.q := by linarith [hp.2.1]
  have he : c p (minus p) = (1 + (1 - 2 * p.q) * Real.sqrt (disc p)) / (2 * p.k) := by
    unfold c minus
    field_simp
    unfold Params.k
    ring
  rw [he]
  positivity

/-- Determinants of the two changes of direction before orienting the ordinate. -/
theorem cProduct (hp : p.angular) :
    p.k * c p (minus p) * c p (plus p) = (crit p - p.C) * (1 - 2 * p.q) ^ 2 := by
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have hq : 0 < 1 - 2 * p.q := by linarith [hp.2.1]
  obtain ⟨_, _, he, _, hs⟩ := roots p hp
  have hprod : p.k * minus p * plus p = -p.C := by
    linear_combination plus p * hs - he
  have hc : crit p * (1 - 2 * p.q) ^ 2 = p.q :=
    div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')
  unfold c
  simp only [Params.k] at hs hprod ⊢
  linear_combination (2 * p.q - 1) * hs + (1 - 2 * p.q) ^ 2 * hprod - hc

theorem cPlus_sign (hp : p.angular) :
    (0 < c p (plus p) ↔ p.C < crit p) ∧
    (c p (plus p) < 0 ↔ crit p < p.C) ∧
    (c p (plus p) = 0 ↔ p.C = crit p) := by
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have hk' := mul_pos hk (cMinus_pos p hp)
  have hq : 0 < 1 - 2 * p.q := by linarith [hp.2.1]
  have hq' := sq_pos_of_pos hq
  have he := cProduct p hp
  have h1 : (0 < c p (plus p)) = (0 < crit p - p.C) := by
    rw [← mul_pos_iff_of_pos_left hk', he, mul_pos_iff_of_pos_right hq']
  have h2 : (0 ≤ c p (plus p)) = (0 ≤ crit p - p.C) := by
    rw [← mul_nonneg_iff_of_pos_left hk', he, mul_nonneg_iff_of_pos_right hq']
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, sub_pos]
  · rw [← not_le, h2, not_le, sub_neg]
  · rw [le_antisymm_iff, ← not_lt, h1, h2, not_lt, sub_nonpos, sub_nonneg]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-! ## The upper-section exponents (§12.3 and Proposition 12.9) -/

def a : ℝ := -Q p (plus p)
def aMinus : ℝ := -Q p (minus p)
def w (x : ℝ) : ℝ := (1 - 2 * p.q) * x - 1
def B (x : ℝ) : ℝ := 1 + (1 + 2 * x) * p.q
def slope (x : ℝ) : ℝ := (x + 1) * p.q * (1 + x * p.q) / B p x ^ 2
def P : ℝ := 2 * a p - 1
def μ : ℝ := slope p (a p)
def b₀ : ℝ := p.t * p.q * P p

/-- Residual upper-chart range, equation (12.24). -/
def remaining (b : ℝ) : Prop :=
  2 / 9 < μ p ∧ p.q < a p / (3 * a p + 2) ∧
    max (P p / 7) (P p / (a p + 4)) < b ∧ b < P p / 5

theorem w_eq {r : ℝ} (hc : c p r ≠ 0) : w p (-Q p r) = -1 / c p r := by
  unfold w Q
  field_simp
  unfold c
  ring

theorem upper_exponents (hp : p.angular) (hu : crit p < p.C) :
    0 < aMinus p ∧ aMinus p < 1 / (1 - 2 * p.q) ∧
    1 / (1 - 2 * p.q) < a p ∧ 1 < a p := by
  have hq := hp.1
  have hq' : 0 < 1 - 2 * p.q := by linarith [hp.2.1]
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have hC : 0 < p.C := (div_pos hq (sq_pos_of_pos hq')).trans hu
  have hc := (cPlus_sign p hp).2.1.mpr hu
  have hm := cMinus_pos p hp
  have hw : 0 < w p (a p) := by
    rw [a, w_eq p hc.ne]
    exact div_pos_of_neg_of_neg (by norm_num) hc
  have hw' : w p (aMinus p) < 0 := by
    rw [aMinus, w_eq p hm.ne']
    exact div_neg_of_neg_of_pos (by norm_num) hm
  have hd : 1 < disc p := by unfold disc; exact lt_add_of_pos_right 1 (by positivity)
  have hr : minus p < 0 := by
    unfold minus
    apply div_neg_of_neg_of_pos _ (by positivity)
    have he := Real.sq_sqrt (show 0 ≤ disc p by linarith)
    nlinarith only [hd, he, Real.sqrt_nonneg (disc p)]
  unfold w at hw hw'
  have hb : 1 / (1 - 2 * p.q) < a p := (div_lt_iff₀ hq').mpr (by linarith)
  refine ⟨neg_pos.mpr (div_neg_of_neg_of_pos hr hm), (lt_div_iff₀ hq').mpr ?_, hb, ?_⟩
  · linarith
  · exact lt_trans ((lt_div_iff₀ hq').mpr (by linarith)) hb

theorem slope_eq {x : ℝ} (hB : B p x ≠ 0) :
    slope p x = 1 / 4 - p.k ^ 2 / (4 * B p x ^ 2) := by
  unfold slope
  field_simp
  unfold B Params.k
  ring

theorem slope_bounds (hp : p.angular) {x : ℝ} (hx : 0 < x) :
    0 < slope p x ∧ slope p x < 1 / 4 := by
  have hq := hp.1
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have hB : 0 < B p x := by unfold B; positivity
  constructor
  · unfold slope
    positivity
  · rw [slope_eq p hB.ne']
    exact sub_lt_self _ (by positivity)

/-- The weak test is needed for the reflected chart, including equality. -/
theorem slope_test (hp : p.angular) {x : ℝ} (hx : 0 < x) :
    (2 / 9 < slope p x ↔ 1 - 2 * p.q < x * p.q) ∧
    (2 / 9 ≤ slope p x ↔ 1 - 2 * p.q ≤ x * p.q) := by
  have hq := hp.1
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  have hB : 0 < B p x := by unfold B; positivity
  have he : slope p x - 2 / 9 =
      (x * p.q - (1 - 2 * p.q)) * ((B p x + 3 * p.k) / (18 * B p x ^ 2)) := by
    unfold slope
    field_simp
    unfold B Params.k
    ring
  have hz : 0 < (B p x + 3 * p.k) / (18 * B p x ^ 2) := by positivity
  constructor
  · rw [← sub_pos, he, mul_pos_iff_of_pos_right hz, sub_pos]
  · rw [← sub_nonneg, he, mul_nonneg_iff_of_pos_right hz, sub_nonneg]

theorem reflected_eq (hp : p.angular) (hu : crit p < p.C) :
    ((1 - 2 * p.q) * a p - p.q) * aMinus p = 1 + p.q * a p := by
  have h1 := ((cPlus_sign p hp).2.1.mpr hu).ne
  have h2 := (cMinus_pos p hp).ne'
  have hs := (roots p hp).2.2.2.2
  unfold a aMinus Q
  field_simp
  unfold c
  unfold Params.k at hs
  linear_combination hs

/-- Failure of the reflected test gives the strict q-bound in (12.24). -/
theorem reflected_test (hp : p.angular) (hu : crit p < p.C) :
    aMinus p * p.q < 1 - 2 * p.q ↔ p.q < a p / (3 * a p + 2) := by
  have hq : 0 < 1 - 2 * p.q := by linarith [hp.2.1]
  have hk : 0 < p.k := by linarith [p.k_gt hp.2.1]
  obtain ⟨_, _, h, ha⟩ := upper_exponents p hp hu
  have h1 : 0 < (1 - 2 * p.q) * a p - p.q := by
    linarith [(div_lt_iff₀ hq).mp h, hp.2.1]
  have h2 : 0 < 3 * a p + 2 := by linarith
  have he : ((1 - 2 * p.q) * a p - p.q) * (1 - 2 * p.q - aMinus p * p.q) =
      p.k * (a p - p.q * (3 * a p + 2)) := by
    unfold Params.k
    linear_combination -p.q * reflected_eq p hp hu
  rw [lt_div_iff₀ h2, ← sub_pos, ← mul_pos_iff_of_pos_left h1, he,
    mul_pos_iff_of_pos_left hk, sub_pos]

theorem b₀_gt (hp : p.angular) (hu : crit p < p.C) (hm : 2 / 9 < μ p) :
    P p / (a p + 4) < b₀ p := by
  have ha := (upper_exponents p hp hu).2.2.2
  have hP : 0 < P p := by unfold P; linarith
  have hq := hp.1
  have hb := (slope_test p hp (by linarith : 0 < a p)).1.mp hm
  have h : 1 / (a p + 4) < p.q / (1 + 2 * p.q) := by
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  unfold b₀ Params.t
  convert! mul_lt_mul_of_pos_left h hP using 1 <;> ring

/-- Exhaustion in the order of the table in §12.7. The two geometric
bounds on b are inputs from Lemmas 12.4 and 12.5 for the upper chart. -/
theorem cases (ha : p.admissible) (hne : p.nonexceptional) (b : ℝ)
    (hb : crit p < p.C → b₀ p < b ∧ b < P p / 5) :
    p.C < crit p ∨ crit p < p.C ∧
      (μ p ≤ 2 / 9 ∨ (2 / 9 < μ p ∧ b ≤ P p / 7) ∨
        (2 / 9 < μ p ∧ P p / 7 < b ∧ 1 - 2 * p.q ≤ aMinus p * p.q) ∨ remaining p b) := by
  rcases lt_or_gt_of_ne (show p.C ≠ crit p from hne) with hl | hu
  · exact .inl hl
  refine .inr ⟨hu, ?_⟩
  rcases le_or_gt (μ p) (2 / 9) with hm | hm
  · exact .inl hm
  rcases le_or_gt b (P p / 7) with hb' | hb'
  · exact .inr (.inl ⟨hm, hb'⟩)
  rcases le_or_gt (1 - 2 * p.q) (aMinus p * p.q) with hq | hq
  · exact .inr (.inr (.inl ⟨hm, hb', hq⟩))
  obtain ⟨hb1, hb2⟩ := hb hu
  exact .inr (.inr (.inr ⟨hm, (reflected_test p ha.2.1 hu).mp hq,
    max_lt hb' ((b₀_gt p ha.2.1 hu hm).trans hb1), hb2⟩))


end
end FourCycles.Oblique
