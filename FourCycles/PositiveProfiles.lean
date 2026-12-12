module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Positive definite profiles (§§8.1 and 11.6)

The larger saddle and one-direction charts both give U>0.
The force comparisons are made in the scaled abscissa z. The second
comparison uses a quotient that increases on the left as long as the
larger of the two arguments lies below its level one.
-/

noncomputable section

open Set

namespace FourCycles.Positive

def γ (q : ℝ) : ℝ := q * (1 + q) / (1 + 2 * q) ^ 2

def U (q L : ℝ) : ℝ := 1 - γ q * L ^ 2 / (1 - q)

theorem gamma_bounds {q : ℝ} (hq : 0 < q) : 0 < γ q ∧ γ q < 1 / 4 := by
  unfold γ
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith

theorem one_direction_U {q L : ℝ} (hq : 0 < q) (hl : L ^ 2 < 4 * (1 - q)) :
    q < 1 ∧ 0 < U q L := by
  have hk : 0 < 1 - q := by nlinarith
  refine ⟨sub_pos.mp hk, ?_⟩
  rw [U, sub_pos, div_lt_one hk]
  nlinarith only [hl, mul_le_mul_of_nonneg_right (gamma_bounds hq).2.le (sq_nonneg L)]

/-- The sign of U reverses when the two saddles exchange roles. -/
theorem saddle_U {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    U (1 / (1 + m)) ((2 * (m / (1 + m)) + n) / Real.sqrt (m / (1 + m) + n)) =
      (1 + m) ^ 2 * (m - n) * (m * n + m + 2 * n) /
        (m * (m + 3) ^ 2 * (m * n + m + n)) := by
  have he : 1 - 1 / (1 + m) = m / (1 + m) := by field_simp; ring
  unfold U
  rw [he, div_pow, Real.sq_sqrt (by positivity)]
  unfold γ
  field_simp
  ring

theorem larger_saddle_U {m n : ℝ} (hn : 0 < n) (hh : n < m) :
    0 < U (1 / (1 + m)) ((2 * (m / (1 + m)) + n) / Real.sqrt (m / (1 + m) + n)) := by
  have hm := hn.trans hh
  rw [saddle_U hm hn]
  positivity

/-- Common parameters of two occupied sides. The corrected roots of the
scaled field are ρ and −S. The opposite damping roots are A and −1. -/
structure Profile where
  q : ℝ
  L : ℝ
  A : ℝ
  ρ : ℝ
  S : ℝ
  q_pos : 0 < q
  q_lt : q < 1
  L_pos : 0 < L
  U_pos : 0 < U q L
  A_pos : 0 < A
  ρ_pos : 0 < ρ
  S_pos : 0 < S

namespace Profile

variable (p : Profile)

def k : ℝ := 1 - p.q
def u : ℝ := U p.q p.L / p.L ^ 2
def d : ℝ := p.ρ - p.A
def s : ℝ := p.S - 1

theorem k_pos : 0 < p.k := sub_pos.mpr p.q_lt
theorem u_pos : 0 < p.u := div_pos p.U_pos (sq_pos_of_pos p.L_pos)

def flip : Profile := { p with
  A := 1 / p.A
  ρ := p.S / p.A
  S := p.ρ / p.A
  A_pos := one_div_pos.mpr p.A_pos
  ρ_pos := div_pos p.S_pos p.A_pos
  S_pos := div_pos p.ρ_pos p.A_pos }

theorem flip_d : p.flip.d = p.s / p.A := by unfold flip d s; dsimp; ring
theorem flip_s : p.flip.s = p.d / p.A := by
  have hp := p.A_pos
  unfold flip s d
  dsimp
  field_simp

def r (x : ℝ) : ℝ := p.k * (p.A - 1) / (p.q * x) + p.k * p.A / ((1 + p.q) * x ^ 2)
def F (x : ℝ) : ℝ := -(x ^ p.k) * (1 + p.r x) / p.k
def height (x : ℝ) : ℝ := p.F p.A - p.F x
def R (x : ℝ) : ℝ := (x + p.S) / (1 + x)
def Q (x : ℝ) : ℝ := (x - p.ρ) / (x - p.A)
def Ψ (x : ℝ) : ℝ := p.R x * p.Q x
def H (x : ℝ) : ℝ := x ^ p.k * p.Ψ x
def B (x : ℝ) : ℝ := p.Ψ x / (1 + p.r x)
def W (x : ℝ) : ℝ := -γ p.q * p.F x + p.u * p.H x

theorem F_eq {x : ℝ} (hx : 0 < x) :
    p.F x = -x ^ p.k / p.k + (1 - p.A) * x ^ (-p.q) / p.q -
      p.A * x ^ (-1 - p.q) / (1 + p.q) := by
  have hk := p.k_pos
  have hq := p.q_pos
  rw [show -p.q = p.k - 1 by unfold k; ring,
    show -1 - p.q = p.k - 2 by unfold k; ring,
    Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_one, Real.rpow_two]
  unfold F r
  field_simp
  ring

theorem H_eq (x : ℝ) :
    p.H x = x ^ p.k * ((x - p.ρ) * (x + p.S)) / ((x - p.A) * (1 + x)) := by
  simp only [H, Ψ, R, Q, div_eq_mul_inv, mul_inv_rev]
  ring

theorem R_pos {x : ℝ} (hx : 0 < x) : 0 < p.R x := by
  unfold R
  exact div_pos (add_pos hx p.S_pos) (by linarith)

theorem R_nondec {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hs : p.s ≤ 0) :
    p.R x ≤ p.R y := by
  have hy := hx.trans hxy
  unfold R
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  unfold s at hs
  nlinarith

/-- If both root shifts are nonpositive the forces cannot agree. -/
theorem H_separated {x y : ℝ} (hx : 0 < x) (hl : x < p.A) (hr : p.A < y)
    (hd : p.d ≤ 0) (hs : p.s ≤ 0) : p.H x < p.H y := by
  have hy := p.A_pos.trans hr
  have ql : p.Q x ≤ 1 := by
    apply (div_le_iff_of_neg (sub_neg.mpr hl)).mpr
    unfold d at hd
    linarith
  have qr : 1 ≤ p.Q y := by
    apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
    unfold d at hd
    linarith
  have hxy := hl.trans hr
  have hpx := Real.rpow_pos_of_pos hx p.k
  have hpy := Real.rpow_pos_of_pos hy p.k
  have hrx := p.R_pos hx
  have hry := p.R_pos hy
  unfold H Ψ
  calc
    _ ≤ x ^ p.k * p.R x := by gcongr; exact mul_le_of_le_one_right hrx.le ql
    _ < y ^ p.k * p.R x :=
      mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hx.le hxy p.k_pos) hrx
    _ ≤ y ^ p.k * p.R y := mul_le_mul_of_nonneg_left (p.R_nondec hx hxy hs) hpy.le
    _ ≤ _ := by gcongr; exact le_mul_of_one_le_right hry.le qr

lemma Q_left {x : ℝ} (hx : x < p.A) : p.Q x = 1 + p.d / (p.A - x) := by
  have h := sub_pos.mpr hx
  have h' := (sub_neg.mpr hx).ne
  unfold Q d
  field_simp
  ring

lemma Q_right {x : ℝ} (hx : p.A < x) : p.Q x = 1 - p.d / (x - p.A) := by
  have h := sub_pos.mpr hx
  unfold Q d
  field_simp
  ring

lemma Q_left_gt {x : ℝ} (hx : x < p.A) (hd : 0 < p.d) : 1 < p.Q x := by
  rw [p.Q_left hx]
  linarith only [div_pos hd (sub_pos.mpr hx)]

lemma Q_left_inc {x y : ℝ} (hxy : x < y) (hy : y < p.A) (hd : 0 < p.d) :
    p.Q x < p.Q y := by
  rw [p.Q_left (hxy.trans hy), p.Q_left hy]
  gcongr

theorem H_left_pos {x : ℝ} (hx : 0 < x) (hx' : x < p.A) (hd : 0 < p.d) :
    0 < p.H x :=
  mul_pos (Real.rpow_pos_of_pos hx _) (mul_pos (p.R_pos hx) (zero_lt_one.trans (p.Q_left_gt hx' hd)))

theorem H_right_nonpos {x : ℝ} (hx : p.A < x) (hx' : x ≤ p.ρ) : p.H x ≤ 0 := by
  have hp := p.A_pos.trans hx
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hp _).le
    (mul_nonpos_of_nonneg_of_nonpos (p.R_pos hp).le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') (sub_pos.mpr hx).le))

lemma Ψ_right_pos {x : ℝ} (hx : p.ρ < x) (hd : 0 < p.d) : 0 < p.Ψ x :=
  mul_pos (p.R_pos (p.ρ_pos.trans hx))
    (div_pos (sub_pos.mpr hx) (sub_pos.mpr ((sub_pos.mp hd).trans hx)))

lemma Ψ_left {x : ℝ} (hx : 0 < x) (hl : x < p.A) :
    p.Ψ x = 1 + (p.d - p.s) / (p.A - x) +
      p.s * (1 + p.ρ) / ((1 + x) * (p.A - x)) := by
  have hp := sub_pos.mpr hl
  rw [Ψ, p.Q_left hl]
  unfold R d s
  field_simp
  ring

lemma Ψ_right {x : ℝ} (hl : p.A < x) :
    p.Ψ x = 1 - (p.d - p.s) / (x - p.A) -
      p.s * (1 + p.ρ) / ((1 + x) * (x - p.A)) := by
  have hp := sub_pos.mpr hl
  have hx := p.A_pos.trans hl
  rw [Ψ, p.Q_right hl]
  unfold R d s
  field_simp
  ring

theorem Ψ_right_inc {x y : ℝ} (hx : p.ρ < x) (hxy : x < y)
    (hd : 0 < p.d) (hs : p.s ≤ p.d) : p.Ψ x ≤ p.Ψ y := by
  have hx' := (sub_pos.mp hd).trans hx
  have hy' := hx'.trans hxy
  have hpx := p.A_pos.trans hx'
  have hpy := p.A_pos.trans hy'
  have hr := p.ρ_pos
  rcases le_total p.s 0 with hn | hn
  · have hq : 0 ≤ p.Q x := (div_pos (sub_pos.mpr hx) (sub_pos.mpr hx')).le
    refine mul_le_mul (p.R_nondec hpx hxy hn) ?_ hq (p.R_pos hpy).le
    rw [p.Q_right hx', p.Q_right hy']
    gcongr
  · rw [p.Ψ_right hx', p.Ψ_right hy']
    gcongr

theorem H_right_inc {x y : ℝ} (hx : p.ρ < x) (hxy : x < y)
    (hd : 0 < p.d) (hs : p.s ≤ p.d) : p.H x < p.H y := by
  have hp := p.ρ_pos.trans hx
  exact (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hp.le hxy p.k_pos)
    (p.Ψ_right_pos hx hd)).trans_le
    (mul_le_mul_of_nonneg_left (p.Ψ_right_inc hx hxy hd hs)
      (Real.rpow_pos_of_pos (hp.trans hxy) _).le)

theorem H_left_inc {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < p.A)
    (hd : 0 < p.d) (hs : p.s ≤ p.d) (hcase : p.s ≤ 0 ∨ p.A ≤ 1) :
    p.H x < p.H y := by
  have hx' := hxy.trans hy
  have hp := hx.trans hxy
  have hq := zero_lt_one.trans (p.Q_left_gt hx' hd)
  have hm : p.Ψ x ≤ p.Ψ y := by
    rcases le_or_gt p.s 0 with hn | hn
    · exact mul_le_mul (p.R_nondec hx hxy hn) (p.Q_left_inc hxy hy hd).le hq.le (p.R_pos hp).le
    have hA := hcase.resolve_left hn.not_ge
    have hden : (1 + y) * (p.A - y) ≤ (1 + x) * (p.A - x) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy.le) (by linarith : 0 ≤ 1 + x + y - p.A)]
    have hr := p.ρ_pos
    rw [p.Ψ_left hx hx', p.Ψ_left hp hy]
    gcongr
  exact (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hx.le hxy p.k_pos)
    (mul_pos (p.R_pos hx) hq)).trans_le
    (mul_le_mul_of_nonneg_left hm (Real.rpow_pos_of_pos hp _).le)

lemma r_pos {x : ℝ} (hA : 1 < p.A) (hx : 0 < x) : 0 < p.r x := by
  have hk := p.k_pos
  have hq := p.q_pos
  unfold r
  positivity

lemma r_dec {x y : ℝ} (hA : 1 < p.A) (hx : 0 < x) (hxy : x < y) :
    p.r y < p.r x := by
  have hk := p.k_pos
  have hq := p.q_pos
  have hy := hx.trans hxy
  unfold r
  gcongr

lemma scaled_r_dec {x y : ℝ} (hA : 1 < p.A) (hx : 0 < x) (hxy : x < y) :
    (1 + y) * p.r y ≤ (1 + x) * p.r x := by
  have hk := p.k_pos
  have hq := p.q_pos
  have hy := hx.trans hxy
  have he (z : ℝ) (hz : 0 < z) :
      (1 + z) * p.r z = p.k * (p.A - 1) / p.q * (1 + 1 / z) +
        p.k * p.A / (1 + p.q) * (1 / z + 1 / z ^ 2) := by
    unfold r
    field_simp
    ring
  rw [he x hx, he y hy]
  gcongr

lemma F_neg {x : ℝ} (hA : 1 < p.A) (hx : 0 < x) : p.F x < 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hx _))
      (add_pos zero_lt_one (p.r_pos hA hx))) p.k_pos

lemma H_B {x : ℝ} (hA : 1 < p.A) (hx : 0 < x) : p.H x = -p.k * p.F x * p.B x := by
  have hk := p.k_pos
  have hr := p.r_pos hA hx
  unfold H F B
  field_simp

lemma B_left_pos {x : ℝ} (hA : 1 < p.A) (hx : 0 < x) (hx' : x < p.A) (hd : 0 < p.d) :
    0 < p.B x :=
  div_pos (mul_pos (p.R_pos hx) (zero_lt_one.trans (p.Q_left_gt hx' hd)))
    (add_pos zero_lt_one (p.r_pos hA hx))

theorem B_right_lt_one {x : ℝ} (hA : 1 < p.A) (hx : p.A < x)
    (hs : 0 < p.s) (hsd : p.s ≤ p.d) : p.B x < 1 := by
  have hr := p.r_pos hA (p.A_pos.trans hx)
  have hp := p.ρ_pos
  have h₁ : 0 ≤ (p.d - p.s) / (x - p.A) := by positivity
  have h₂ : 0 < p.s * (1 + p.ρ) / ((1 + x) * (x - p.A)) := by
    have h := p.A_pos.trans hx
    positivity
  unfold B
  rw [div_lt_one (by positivity), p.Ψ_right hx]
  linarith

theorem B_right_inc {x y : ℝ} (hA : 1 < p.A) (hx : p.ρ < x) (hxy : x < y)
    (hd : 0 < p.d) (hs : p.s ≤ p.d) : p.B x < p.B y := by
  have hp := p.ρ_pos.trans hx
  have hr := p.r_pos hA (hp.trans hxy)
  have hψ := p.Ψ_right_pos hx hd
  exact (div_lt_div_of_pos_left hψ (by positivity) (add_lt_add_right (p.r_dec hA hp hxy) 1)).trans_le
    (div_le_div_of_nonneg_right (p.Ψ_right_inc hx hxy hd hs) (by positivity))

/-- Second assertion of Lemma 8.2, allowing the larger displacement
to be at the *negative* corrected root. -/
def criterion : Prop := p.s ≤ max p.d (p.k * (p.A - 1) / p.q)

theorem criterion_of_le (hs : p.s ≤ p.d) : p.criterion := hs.trans (le_max_left _ _)

lemma criterion_direct (hd : 0 < p.d) (hc : p.s ≤ 0 ∨ p.A ≤ 1) (hs : p.criterion) :
    p.s ≤ p.d := by
  rcases le_max_iff.mp hs with h | h
  · exact h
  rcases hc with h' | h'
  · exact h'.trans hd.le
  have hneg := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos p.k_pos.le (sub_nonpos.mpr h')) p.q_pos.le
  exact h.trans (hneg.trans hd.le)

lemma B_factor (z : ℝ) : p.B z = (p.R z / (1 + p.r z)) * p.Q z := by unfold B Ψ; ring

lemma R_quotient_inc {x y : ℝ} (hA : 1 < p.A) (hx : 0 < x) (hxy : x < y)
    (h₁ : p.R y ≤ 1 + p.r y) :
    p.R x / (1 + p.r x) ≤ p.R y / (1 + p.r y) := by
  have hy₀ := hx.trans hxy
  have hrx := p.r_pos hA hx
  have hry := p.r_pos hA hy₀
  have hS := p.S_pos
  have h₂ : p.S ≤ 1 + (1 + y) * p.r y := by
    unfold R at h₁
    rw [div_le_iff₀ (by positivity)] at h₁
    linarith
  unfold R
  rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [
    mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hxy.le),
    mul_le_mul_of_nonneg_left (p.scaled_r_dec hA hx hxy) (by positivity : 0 ≤ y + p.S)]

lemma R_quotient_le {x : ℝ} (hA : 1 < p.A) (hx : 0 < x)
    (hs : p.s ≤ p.k * (p.A - 1) / p.q) : p.R x ≤ 1 + p.r x := by
  have hr := p.r_pos hA hx
  have hk := p.k_pos
  have hq := p.q_pos
  have he : p.k * (p.A - 1) / p.q ≤ x * p.r x := by
    have hid : x * p.r x = p.k * (p.A - 1) / p.q + p.k * p.A / ((1 + p.q) * x) := by
      unfold r
      field_simp
    rw [hid]
    exact le_add_of_nonneg_right (by positivity)
  unfold R
  rw [div_le_iff₀ (by positivity)]
  unfold s at hs
  nlinarith only [he, hs, hr]

theorem B_right_lt_one_of_criterion {x : ℝ} (hA : 1 < p.A) (hx : p.A < x)
    (hd : 0 < p.d) (hs : 0 < p.s) (hc : p.criterion) : p.B x < 1 := by
  rcases le_max_iff.mp hc with h | h
  · exact p.B_right_lt_one hA hx hs h
  have hx' := p.A_pos.trans hx
  have hr := p.r_pos hA hx'
  have hq : p.Q x < 1 := by
    rw [p.Q_right hx]
    exact sub_lt_self _ (div_pos hd (sub_pos.mpr hx))
  rw [B, div_lt_one (by positivity)]
  exact (mul_lt_of_lt_one_right (p.R_pos hx') hq).trans_le (p.R_quotient_le hA hx' h)

theorem B_right_inc_of_criterion {x y : ℝ} (hA : 1 < p.A) (hx : p.ρ < x) (hxy : x < y)
    (hd : 0 < p.d) (hc : p.criterion) : p.B x < p.B y := by
  rcases le_max_iff.mp hc with h | h
  · exact p.B_right_inc hA hx hxy hd h
  have hx' := (sub_pos.mp hd).trans hx
  have hx₀ := p.ρ_pos.trans hx
  have hr := p.r_pos hA hx₀
  have hq : p.Q x < p.Q y := by
    rw [p.Q_right hx', p.Q_right (hx'.trans hxy)]
    gcongr
  have hpos : 0 < p.Q y := div_pos (sub_pos.mpr (hx.trans hxy)) (sub_pos.mpr (hx'.trans hxy))
  have h₁ := p.R_quotient_inc hA hx₀ hxy (p.R_quotient_le hA (hx₀.trans hxy) h)
  rw [p.B_factor x, p.B_factor y]
  exact (mul_lt_mul_of_pos_left hq (div_pos (p.R_pos hx₀) (by positivity))).trans_le
    (mul_le_mul_of_nonneg_right h₁ hpos.le)

/-- Compare the left quotient directly at two abscissas. The quantity
(1+x)r(x) decreases, and B(y)≤1 gives s≤(1+y)r(y). -/
theorem B_left_inc {x y : ℝ} (hA : 1 < p.A) (hx : 0 < x) (hxy : x < y)
    (hy : y < p.A) (hd : 0 < p.d) (hb : p.B y ≤ 1) : p.B x < p.B y := by
  have hy₀ := hx.trans hxy
  have hrx := p.r_pos hA hx
  have hry := p.r_pos hA hy₀
  have hq := p.Q_left_gt hy hd
  have hr := p.R_pos hy₀
  have h₁ : p.R y ≤ 1 + p.r y := by
    unfold B Ψ at hb
    rw [div_le_one (by positivity)] at hb
    exact (le_mul_of_one_le_right hr.le hq.le).trans hb
  have h₃ := p.R_quotient_inc hA hx hxy h₁
  rw [p.B_factor x, p.B_factor y]
  exact (mul_lt_mul_of_pos_left (p.Q_left_inc hxy hy hd)
    (div_pos (p.R_pos hx) (by positivity))).trans_le
    (mul_le_mul_of_nonneg_right h₃ (zero_lt_one.trans hq).le)

/-- The height derivative in Lemma 8.1, with z^(−2−q)
expressed as z^k/z³. -/
theorem height_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt p.height ((x - p.A) * (1 + x) * x ^ p.k / x ^ 3) x := by
  have hq := p.q_pos
  have hk := p.k_pos
  have h := hasDerivAt_id' x
  have h₁ := (hasDerivAt_const x (p.k * (p.A - 1))).div (h.const_mul p.q) (by positivity)
  have h₂ := (hasDerivAt_const x (p.k * p.A)).div ((h.pow 2).const_mul (1 + p.q))
    (by dsimp; positivity)
  have hp := Real.hasDerivAt_rpow_const (p := p.k) (Or.inl hx.ne')
  convert! (((hp.neg.mul ((h₁.add h₂).const_add 1)).div_const p.k).const_sub (p.F p.A)) using 1
  dsimp
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp
  unfold k
  ring

theorem height_left : StrictAntiOn p.height (Ioo 0 p.A) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun x hx => (p.height_deriv hx.1).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro x hx
  rw [(p.height_deriv hx.1).deriv]
  have hp := hx.1
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (by positivity))
      (Real.rpow_pos_of_pos hp _)) (by positivity)

theorem height_right : StrictMonoOn p.height (Ioi p.A) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun x hx => (p.height_deriv (p.A_pos.trans hx)).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  have hp := p.A_pos.trans hx
  have hr := sub_pos.mpr (show p.A < x from hx)
  rw [(p.height_deriv hp).deriv]
  positivity

end Profile

end FourCycles.Positive
