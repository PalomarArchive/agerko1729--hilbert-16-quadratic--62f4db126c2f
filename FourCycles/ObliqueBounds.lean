module

public import FourCycles.ObliqueCharts

@[expose] public section

/-!
# Section 12.3. Coefficients in the negative-exponent charts

The two chart labels on the divergence line are specified by the
factorization in `used_roots`. This file derives identities and strict
bounds in the proof of Lemma 12.4. The estimates coming from the
differentiated force gap are given explicitly where needed.
-/

namespace FourCycles.Oblique
noncomputable section

/-- Coefficient hypotheses with the angular index bounded by `cut`.
At the standard cut this unfolds to `Params.admissible`. -/
def chartRange (p : Params) (cut : ℝ) : Prop :=
  0 < p.A ∧ (0 < p.q ∧ p.q < cut ∧ p.C ≠ 0 ∧ 0 < p.θ) ∧ p.strict

theorem chartRange.wide {p : Params} {cut : ℝ}
    (ha : chartRange p cut) (hc : cut ≤ 1/2) : chartRange p (1/2) :=
  ⟨ha.1,⟨ha.2.1.1,ha.2.1.2.1.trans_le hc,ha.2.1.2.2⟩,ha.2.2⟩

theorem chartRange.p_gt {p : Params} (ha : chartRange p (1/2)) : 3/5 < p.p := by
  have h := ha.2.2.2.2.1
  unfold Params.pStar Params.k at h
  linarith [ha.2.1.2.1]

theorem chartRange.A_gt {p : Params} (ha : chartRange p (1/2)) : 1 < p.A := by
  have h := (lt_div_iff₀ (show 0 < 1+p.A by linarith [ha.1])).mp ha.p_gt
  linarith

structure Upper (cut : ℝ := 1/3) where
  p : Params
  r : ℝ
  v : ℝ
  l : ℝ
  ha : chartRange p cut
  cutoff : cut ≤ 1/2
  hr : p.k * r ^ 2 - r = p.C
  hc : c p r ≠ 0
  hQ : Q p r < -1
  hv : -1 < v
  hvA : v < p.A
  hl : p.A < l
  fac : ∀ z : Plane, dampingNumerator p r z = mixed p r *
    ((chart p r z).2 - ordinate p r v) * ((chart p r z).2 - ordinate p r l)

theorem upper_exists (p : Params) (ha : p.admissible) (hu : crit p < p.C)
    {r : ℝ} (h : used p r) : ∃ u : Upper, u.p = p ∧ u.r = r := by
  have hn : p.nonexceptional := hu.ne'
  obtain ⟨hr, hc, hB⟩ := used_data p r ha.2.1 hn h
  obtain ⟨v, l, hv, hvA, hl, hf⟩ := damping_roots p r ha hr hc hB
  have hQ : Q p r < -1 := by
    rcases h with rfl | ⟨rfl, _, hm⟩
    · have ht := (upper_exponents p ha.2.1 hu).2.2.2
      unfold a at ht
      linarith
    · have ht := (reflected_range p ha.2.1 hu hm).2.1
      unfold aMinus at ht
      linarith
  exact ⟨⟨p, r, v, l, ha, by norm_num, hr, hc, hQ, hv, hvA, hl, hf⟩, rfl, rfl⟩

namespace Upper

variable {cut : ℝ} (u : Upper cut)

theorem wide : chartRange u.p (1/2) := u.ha.wide u.cutoff

def a : ℝ := -Q u.p u.r
def P : ℝ := 2 * u.a - 1
def B : ℝ := Oblique.B u.p u.a
def w : ℝ := Oblique.w u.p u.a
def span : ℝ := u.l - u.v
def x : ℝ := (1 + u.v) / u.span
def y : ℝ := (u.p.A - u.v) / u.span
def b : ℝ := ordinate u.p u.r u.l / (ordinate u.p u.r u.v - ordinate u.p u.r u.l)
def b₀ : ℝ := u.p.t * u.p.q * u.P
def H : ℝ := u.p.t * (u.a + u.p.q)
def S : ℝ := u.P * u.p.t / (1 + u.p.A)
def N : ℝ := u.p.t ^ 2 * u.P * u.B * c u.p u.r ^ 2

theorem a_gt : 1 < u.a := by unfold a; linarith [u.hQ]
theorem P_pos : 0 < u.P := by unfold P; linarith [u.a_gt]
theorem q_pos : 0 < u.p.q := u.ha.2.1.1
theorem q_den : 0 < 1 + 2 * u.p.q := by linarith [u.q_pos]
theorem t_pos : 0 < u.p.t := inv_pos.mpr u.q_den
theorem B_pos : 0 < u.B := by
  have := u.a_gt
  have := u.q_pos
  unfold B Oblique.B
  positivity
theorem N_pos : 0 < u.N := by
  have := u.t_pos
  have := u.B_pos
  have := u.P_pos
  have := u.hc
  unfold N
  positivity
theorem span_pos : 0 < u.span := sub_pos.mpr (u.hvA.trans u.hl)
theorem x_pos : 0 < u.x := div_pos (by linarith [u.hv]) u.span_pos
theorem y_pos : 0 < u.y := div_pos (sub_pos.mpr u.hvA) u.span_pos
theorem y_lt_one : u.y < 1 := (div_lt_one u.span_pos).mpr (by unfold span; linarith [u.hl])
theorem H_pos : 0 < u.H := mul_pos u.t_pos (by linarith [u.a_gt, u.q_pos])
theorem w_c : u.w * c u.p u.r = -1 := by
  rw [w, a, w_eq u.p u.hc, div_mul_cancel₀ _ u.hc]

theorem mixed_eq : mixed u.p u.r = -σ u.p u.r * u.B := by
  unfold mixed B Oblique.B a
  ring

theorem diff (z y : ℝ) :
    ordinate u.p u.r z - ordinate u.p u.r y = u.p.t * |c u.p u.r| * u.P * (y - z) := by
  rw [ordinate_sub u.p u.r u.q_den.ne' u.hc]
  unfold P a
  ring

theorem diff_pos : 0 < ordinate u.p u.r u.v - ordinate u.p u.r u.l := by
  rw [u.diff]
  exact mul_pos (mul_pos (mul_pos u.t_pos (abs_pos.mpr u.hc)) u.P_pos) u.span_pos

theorem x_add_y : (u.x + u.y) * u.span = 1 + u.p.A := by
  have := u.span_pos
  unfold x y
  field_simp
  ring

theorem identities : u.H + u.b₀ = u.a ∧ u.a + u.p.t * u.w = u.P * u.p.t ∧
    1 + 2 * u.b₀ = u.a - u.p.t * u.w ∧ u.p.t * u.B = 1 + u.b₀ := by
  have ht := u.p.t_mul u.q_den.ne'
  unfold H b₀ B Oblique.B w Oblique.w P
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination u.a * ht
  · linear_combination -u.a * ht
  · linear_combination (u.a - 1) * ht
  · linear_combination ht

theorem S_lt : u.S < u.P / 5 := by
  have hq := u.q_den
  have hA : 0 < 1 + u.p.A := by linarith [u.ha.1]
  have hp := u.ha.2.2.2.2.1
  unfold Params.pStar Params.k Params.p at hp
  rw [lt_div_iff₀ hA] at hp
  have he : 5 < (1 + u.p.A) * (1 + 2 * u.p.q) := by linarith only [hp]
  unfold S Params.t
  rw [← div_eq_mul_inv, div_div, mul_comm (1 + 2 * u.p.q)]
  exact div_lt_div_of_pos_left u.P_pos (by norm_num) he

/-- Both coefficient evaluations in (12.11) have a common positive factor. -/
theorem eval_old {z : ℝ} (hz : z = -1 ∨ z = u.p.A) :
    u.p.R z = u.N * (u.v - z) * (u.l - z) := by
  have h := u.fac (zeroTraceLine u.p z)
  rw [old_zeros u.p u.r u.ha.1 u.q_den.ne' hz, u.mixed_eq] at h
  change _ = -σ u.p u.r * u.B * (ordinate u.p u.r z - ordinate u.p u.r u.v) *
    (ordinate u.p u.r z - ordinate u.p u.r u.l) at h
  rw [u.diff z u.v, u.diff z u.l] at h
  have he : 1 + 2 * Q u.p u.r = -u.P := by unfold P a; ring
  rw [he] at h
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr u.P_pos.ne') (σ_ne u.p u.r))
  unfold N
  rw [← sq_abs (c u.p u.r)]
  linear_combination h

theorem alpha_beta :
    (1 + u.p.A) * u.p.α = u.N * u.span ^ 2 * u.y * (1 - u.y) ∧
    (1 + u.p.A) * u.p.β = u.N * u.span ^ 2 * u.x * (1 + u.x) := by
  have := u.span_pos
  have := u.ha.1
  rw [Params.α, Params.β, u.eval_old (.inl rfl), u.eval_old (.inr rfl)]
  unfold x y
  constructor <;> field_simp <;> unfold span <;> ring

theorem theta : u.p.k * u.p.θ = (u.a + u.p.q) * u.p.t ^ 2 * u.B * c u.p u.r ^ 2 := by
  have hk : 0 < u.p.k := by unfold Params.k; linarith [u.wide.2.1.2.1]
  have hq := u.q_den
  have hc := u.hc
  unfold Params.θ Params.t B Oblique.B a Q
  rw [← u.hr]
  field_simp [hq.ne', mul_comm u.p.q 2]
  unfold c Params.k
  ring

private theorem root_sum :
    mixed u.p u.r * (ordinate u.p u.r u.l + ordinate u.p u.r u.v) + offset u.p u.r = 0 := by
  have he (y : ℝ) := u.fac (unchart u.p u.r (0, y))
  simp only [damping_eq u.p u.r u.hr u.hc, chart_unchart u.p u.r u.hc] at he
  linear_combination he 1 - he 0

private theorem ordinate_eq (z : ℝ) :
    ordinate u.p u.r z = σ u.p u.r *
      (-u.P * u.p.t * c u.p u.r * z + u.p.t * (1 - u.p.A) + f u.p u.r) := by
  have he := u.diff z 0
  rw [← σ_c] at he
  unfold ordinate chart zeroTraceLine at he ⊢
  linear_combination he

private theorem shift :
    u.p.t * (1 - u.p.A) + f u.p u.r =
      u.P * u.p.t ^ 2 * (1 - u.p.A) + u.p.t * u.B * u.P * u.p.t * c u.p u.r * (u.l + u.v) := by
  have ht := u.p.t_mul u.q_den.ne'
  have he := u.root_sum
  rw [u.ordinate_eq, u.ordinate_eq, offset, u.mixed_eq] at he
  have hQ : 1 + 2 * Q u.p u.r = -u.P := by unfold P a; ring
  rw [hQ] at he
  have he' : (u.B - u.P * u.p.q) * (u.p.t * (1 - u.p.A) + f u.p u.r) =
      (1 + u.P - u.p.t * (u.B + u.P * u.p.q)) * (1 - u.p.A) +
      u.B * u.P * u.p.t * c u.p u.r * (u.l + u.v) := by
    unfold σ at he
    split at he <;> linear_combination -he
  have he₁ : u.B - u.P * u.p.q = 1 + 2 * u.p.q := by unfold B P Oblique.B; ring
  have he₂ : 1 + u.P - u.p.t * (u.B + u.P * u.p.q) = u.P * u.p.t := by
    unfold B P Oblique.B
    linear_combination -2 * u.a * ht
  rw [he₁, he₂] at he'
  linear_combination u.p.t * he' - (u.p.t * (1 - u.p.A) + f u.p u.r) * ht

/-- Identity for the ratio of the smaller damping zero to their separation. -/
theorem b_eq : u.b = u.b₀ + (u.a - u.S) * u.x + (u.p.t * u.w - u.S) * u.y := by
  have he : u.b * u.span =
      u.b₀ * u.l + (1 + u.b₀) * u.v - u.p.t * u.w * (1 - u.p.A) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero u.t_pos.ne' (abs_ne_zero.mpr u.hc)) u.P_pos.ne')
    have hf : u.b * (ordinate u.p u.r u.v - ordinate u.p u.r u.l) = ordinate u.p u.r u.l :=
      div_mul_cancel₀ _ u.diff_pos.ne'
    rw [u.diff, u.ordinate_eq, ← σ_c] at hf
    rw [← σ_c]
    unfold span
    linear_combination hf + σ u.p u.r * u.shift +
      σ u.p u.r * u.p.t * u.P * c u.p u.r * (u.l + u.v) * u.identities.2.2.2 +
      σ u.p u.r * u.P * u.p.t ^ 2 * (1 - u.p.A) * u.w_c
  have hA : 0 < 1 + u.p.A := by linarith [u.ha.1]
  have hS : u.S * (1 + u.p.A) = u.P * u.p.t := div_mul_cancel₀ _ hA.ne'
  have hx : u.x * u.span = 1 + u.v := div_mul_cancel₀ _ u.span_pos.ne'
  have hy : u.y * u.span = u.p.A - u.v := div_mul_cancel₀ _ u.span_pos.ne'
  apply mul_right_cancel₀ u.span_pos.ne'
  unfold span at he hx hy ⊢
  linear_combination he + hS - (u.a - u.S) * hx - (u.p.t * u.w - u.S) * hy -
    u.identities.2.1 + u.v * u.identities.2.2.1

/-- Uniform estimate used in both upper charts. -/
theorem b_lower (hy : u.y < u.p.A * u.x) : u.b₀ + u.p.t * u.w * (u.y - u.x) < u.b := by
  have hA : 0 < 1 + u.p.A := by linarith [u.ha.1]
  have hS : 0 < u.S := div_pos (mul_pos u.P_pos u.t_pos) hA
  have he : u.S * (1 + u.p.A) = u.a + u.p.t * u.w := by
    rw [u.identities.2.1]
    exact div_mul_cancel₀ _ hA.ne'
  have hf : u.b - (u.b₀ + u.p.t * u.w * (u.y - u.x)) = u.S * (u.p.A * u.x - u.y) := by
    rw [u.b_eq]
    linear_combination -u.x * he
  rw [← sub_pos, hf]
  exact mul_pos hS (sub_pos.mpr hy)

theorem b_gt (hw : 0 < u.w) (hy : u.y < u.p.A * u.x) : u.b₀ < u.b := by
  by_cases h : u.x ≤ u.y
  · have := mul_nonneg (mul_pos u.t_pos hw).le (sub_nonneg.mpr h)
    linarith only [this, u.b_lower hy]
  have hS : u.S < u.a := by
    have := u.S_lt
    unfold P at this
    linarith [u.a_gt]
  have hS' : 2 * u.S < u.a + u.p.t * u.w := by
    rw [u.identities.2.1, S, ← mul_div_assoc, div_lt_iff₀ (by linarith [u.ha.1])]
    have hh := mul_lt_mul_of_pos_left (show 2 < 1 + u.p.A by linarith [u.wide.A_gt])
      (mul_pos u.P_pos u.t_pos)
    linarith only [hh]
  rw [u.b_eq]
  linarith only [mul_pos (sub_pos.mpr hS) (sub_pos.mpr (lt_of_not_ge h)),
    mul_pos (sub_pos.mpr hS') u.y_pos]

end Upper

/-! ## The paired means in Lemmas 5.3 and 12.4 -/

namespace Paired

variable (p : Params)

def d : ℝ := 1 + p.k - p.p
def D : ℝ := 4 * d p ^ 3 / 27
def H (z : ℝ) : ℝ := z ^ 2 * (d p - z)
def gm (z : ℝ) : ℝ :=
  p.p * (1 - z) * (p.k * p.p - (p.k + p.p - 1) * z) / (p.k * (z - p.p) ^ 2)
def L (z : ℝ) : ℝ := z ^ 2 / (p.p - z)
def R (z : ℝ) : ℝ := z ^ 2 / (z - p.p)
def mean (f : ℝ → ℝ) (l r : ℝ) : ℝ :=
  (L p l * f l + R p r * f r) / (L p l + R p r)

/-- Differentiated saddle force gap at two positions of equal height.
The dynamical step producing these positions is separate. -/
def gap : Prop :=
  ∃ l r : ℝ, 0 < l ∧ l < p.p ∧ p.p < r ∧ r < 1 ∧
    p.θ + p.α / p.A * mean p (gm p) l r ≤ p.β * mean p p.f l r

theorem ranges_wide (hp : chartRange p (1/2)) :
    0 < p.k ∧ p.k < 1 ∧ 0 < p.p ∧ p.p < 1 ∧ 0 < d p ∧ 2 * d p < 3 * p.p := by
  have hk : 1/2 < p.k := by unfold Params.k; linarith [hp.2.1.2.1]
  have hk' : p.k < 1 := by unfold Params.k; linarith [hp.2.1.1]
  have h := hp.p_gt
  have h' : p.p < 1 := (div_lt_one (by linarith [hp.1])).mpr (by linarith)
  have hh := hp.2.2.2.2.1
  unfold Params.pStar at hh
  unfold d
  exact ⟨by linarith, hk', by linarith, h', by linarith, by linarith⟩

theorem D_bounds_wide (hp : chartRange p (1/2)) : 0 < D p ∧ D p < 1 / 2 := by
  obtain ⟨_, hk, _, _, hd, _⟩ := ranges_wide p hp
  have hh : d p < 4 / 3 := by
    have hh := hp.2.2.2.2.1
    unfold Params.pStar at hh
    unfold d; linarith
  unfold D
  refine ⟨by positivity, ?_⟩
  linarith [pow_lt_pow_left₀ hh hd.le (show 3 ≠ 0 by norm_num)]

theorem H_le_wide (hp : chartRange p (1/2)) {z : ℝ} (hz : 0 ≤ z) : H p z ≤ D p := by
  have hd := (ranges_wide p hp).2.2.2.2.1
  have he : D p - H p z = (3 * z - 2 * d p) ^ 2 * (3 * z + d p) / 27 := by
    unfold D H
    ring
  rw [← sub_nonneg, he]
  positivity

theorem H_gt_wide (hp : chartRange p (1/2)) {z : ℝ} (hz : p.p < z) (hz' : z < 1) :
    p.k - p.p < H p z := by
  obtain ⟨_, _, hm, _, _, hd⟩ := ranges_wide p hp
  have h0 := hm.trans hz
  have hi : 0 < 1 + z + z ^ 2 - d p * (1 + z) := by
    linarith only [mul_pos (show 0 < 3 * z - 2 * d p by linarith)
      (show 0 < 1 + z by linarith), mul_pos (sub_pos.mpr hz') (show 0 < 2 + z by linarith)]
  have ht := mul_pos (sub_pos.mpr hz') hi
  unfold H d at *
  linarith only [ht]

theorem gm_bounds_wide (hp : chartRange p (1/2)) {z : ℝ} (hz : 0 < z) (hz' : z < 1) (hne : z ≠ p.p) :
    0 < gm p z ∧ p.f z < gm p z := by
  obtain ⟨hk, hk', hm, hm', _, _⟩ := ranges_wide p hp
  have hden := mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hc : 0 < p.k * p.p - (p.k + p.p - 1) * z := by
    linarith only [mul_pos (mul_pos hk hm) (sub_pos.mpr hz'),
      mul_pos (mul_pos (sub_pos.mpr hk') (sub_pos.mpr hm')) hz]
  have hpos : 0 < gm p z := div_pos (mul_pos (mul_pos hm (sub_pos.mpr hz')) hc) hden
  refine ⟨hpos, ?_⟩
  by_cases hzk : p.k ≤ z
  · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz'.le) (sub_nonpos.mpr hzk)) hk.le) hpos
  have hh : 0 < z ^ 2 - (p.k + 2 * p.p) * z + p.p * (1 + p.k) := by
    linarith only [mul_pos (show 0 < p.k - z by linarith)
      (show 0 < 2 * p.p - z by linarith [hp.p_gt]), mul_pos hm (sub_pos.mpr hk')]
  have he : gm p z - p.f z =
      z * (1 - z) * (z ^ 2 - (p.k + 2 * p.p) * z + p.p * (1 + p.k)) /
        (p.k * (z - p.p) ^ 2) := by
    unfold gm Params.f
    field_simp
    ring
  rw [← sub_pos, he]
  exact div_pos (mul_pos (mul_pos hz (sub_pos.mpr hz')) hh) hden

theorem mean_bounds_wide (hp : chartRange p (1/2)) {l r : ℝ}
    (hl : 0 < l) (hlp : l < p.p) (hpr : p.p < r) (hr : r < 1) :
    0 < mean p (gm p) l r ∧ mean p p.f l r < mean p (gm p) l r ∧
      p.k * mean p p.f l r < (1 - p.p) * D p := by
  have hr' := hl.trans (hlp.trans hpr)
  obtain ⟨hk, _, hm, hm', _, _⟩ := ranges_wide p hp
  have hL : 0 < L p l := div_pos (sq_pos_of_pos hl) (sub_pos.mpr hlp)
  have hR : 0 < R p r := div_pos (sq_pos_of_pos hr') (sub_pos.mpr hpr)
  have hs := add_pos hL hR
  obtain ⟨hl1, hl2⟩ := gm_bounds_wide p hp hl (hlp.trans hm') hlp.ne
  obtain ⟨hr1, hr2⟩ := gm_bounds_wide p hp hr' hr hpr.ne'
  refine ⟨div_pos (add_pos (mul_pos hL hl1) (mul_pos hR hr1)) hs,
    div_lt_div_of_pos_right (add_lt_add (mul_lt_mul_of_pos_left hl2 hL)
      (mul_lt_mul_of_pos_left hr2 hR)) hs, ?_⟩
  have hsum : 1 < (1 - p.p) * (L p l + R p r) := by
    have h : 1 < (1 - p.p) * R p r := by
      rw [R, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hpr)]
      have he : 0 < p.p - r * (1 - p.p) := by
        linarith only [hp.p_gt, mul_lt_mul_of_pos_right hr (sub_pos.mpr hm')]
      linarith only [mul_pos (sub_pos.mpr hr) he]
    linarith only [h, mul_pos (sub_pos.mpr hm') hL]
  have he : p.k * mean p p.f l r * (L p l + R p r) =
      (1 - p.p) * (p.k - p.p) * (L p l + R p r) + H p l - H p r := by
    unfold mean
    rw [mul_assoc, div_mul_cancel₀ _ hs.ne']
    have h1 : L p l * (p.p - l) = l ^ 2 := div_mul_cancel₀ _ (sub_pos.mpr hlp).ne'
    have h2 : R p r * (r - p.p) = r ^ 2 := div_mul_cancel₀ _ (sub_pos.mpr hpr).ne'
    unfold Params.f H d
    field_simp
    linear_combination (1 + p.k - p.p - l) * h1 - (1 + p.k - p.p - r) * h2
  have hD := (H_gt_wide p hp hpr hr).trans_le (H_le_wide p hp hr'.le)
  apply lt_of_mul_lt_mul_right _ hs.le
  rw [he]
  linarith only [H_le_wide p hp hl.le, H_gt_wide p hp hpr hr,
    mul_lt_mul_of_pos_right hsum (sub_pos.mpr hD)]

theorem ranges (hp : p.admissible) :
    0 < p.k ∧ p.k < 1 ∧ 0 < p.p ∧ p.p < 1 ∧ 0 < d p ∧ 2 * d p < 3 * p.p :=
  ranges_wide p (chartRange.wide (cut := 1/3) hp (by norm_num))

theorem D_bounds (hp : p.admissible) : 0 < D p ∧ D p < 1 / 2 :=
  D_bounds_wide p (chartRange.wide (cut := 1/3) hp (by norm_num))

theorem H_le (hp : p.admissible) {z : ℝ} (hz : 0 ≤ z) : H p z ≤ D p :=
  H_le_wide p (chartRange.wide (cut := 1/3) hp (by norm_num)) hz

theorem H_gt (hp : p.admissible) {z : ℝ} (hz : p.p < z) (hz' : z < 1) :
    p.k - p.p < H p z :=
  H_gt_wide p (chartRange.wide (cut := 1/3) hp (by norm_num)) hz hz'

theorem gm_bounds (hp : p.admissible) {z : ℝ} (hz : 0 < z) (hz' : z < 1) (hne : z ≠ p.p) :
    0 < gm p z ∧ p.f z < gm p z :=
  gm_bounds_wide p (chartRange.wide (cut := 1/3) hp (by norm_num)) hz hz' hne

theorem mean_bounds (hp : p.admissible) {l r : ℝ}
    (hl : 0 < l) (hlp : l < p.p) (hpr : p.p < r) (hr : r < 1) :
    0 < mean p (gm p) l r ∧ mean p p.f l r < mean p (gm p) l r ∧
      p.k * mean p p.f l r < (1 - p.p) * D p :=
  mean_bounds_wide p (chartRange.wide (cut := 1/3) hp (by norm_num)) hl hlp hpr hr

end Paired

namespace Upper

variable {cut : ℝ} (u : Upper cut)

/-- A stronger form of the distance estimate used in §12.3. -/
theorem gap_bound (hg : Paired.gap u.p) :
    (u.a + u.p.q) * (u.x + u.y) ^ 2 * u.p.A <
      u.P * Paired.D u.p * (u.p.A * u.x * (1 + u.x) - u.y * (1 - u.y)) := by
  obtain ⟨l, r, hl, hlp, hpr, hr, h⟩ := hg
  let f := Paired.mean u.p u.p.f l r
  let g := Paired.mean u.p (Paired.gm u.p) l r
  obtain ⟨hg₀, hfg, hf⟩ := Paired.mean_bounds_wide u.p u.wide hl hlp hpr hr
  have hk := (Paired.ranges_wide u.p u.wide).1
  have hA := u.ha.1
  have hA' : 0 < 1 + u.p.A := by linarith
  have ht := u.ha.2.1.2.2.2
  have hα := u.ha.2.2.1
  have hβ := ht.trans u.ha.2.2.2.1
  have h0 : 0 < f := by
    apply pos_of_mul_pos_right _ hβ.le
    exact (add_pos ht (mul_pos (div_pos hα hA) hg₀)).trans_le h
  have h1 : u.p.A * u.p.θ < (u.p.A * u.p.β - u.p.α) * f := by
    change u.p.θ + u.p.α / u.p.A * g ≤ u.p.β * f at h
    field_simp at h
    change f < g at hfg
    linarith only [h, mul_lt_mul_of_pos_left hfg hα]
  have h2 := pos_of_mul_pos_left ((mul_pos hA ht).trans h1) h0.le
  have h3 : (1 + u.p.A) * u.p.k * f < Paired.D u.p := by
    change u.p.k * f < (1 - u.p.p) * Paired.D u.p at hf
    unfold Params.p at hf
    field_simp at hf
    linarith only [hf]
  have h4 : u.p.k * u.p.θ * (1 + u.p.A) * u.p.A <
      (u.p.A * u.p.β - u.p.α) * Paired.D u.p := by
    linarith only [mul_lt_mul_of_pos_left h1 (mul_pos hA' hk), mul_lt_mul_of_pos_left h3 h2]
  have he : u.P * (u.p.k * u.p.θ) = (u.a + u.p.q) * u.N := by
    rw [u.theta]
    unfold N
    ring
  obtain ⟨heα, heβ⟩ := u.alpha_beta
  have h5 : (u.P * (u.p.k * u.p.θ)) * (1 + u.p.A) ^ 2 * u.p.A <
      u.P * Paired.D u.p * (u.p.A * ((1 + u.p.A) * u.p.β) - (1 + u.p.A) * u.p.α) := by
    linarith only [mul_lt_mul_of_pos_left h4 (mul_pos u.P_pos hA')]
  rw [he, heα, heβ, ← u.x_add_y] at h5
  apply lt_of_mul_lt_mul_left _ (mul_pos u.N_pos (sq_pos_of_pos u.span_pos)).le
  linarith only [h5]

theorem y_lt (hg : Paired.gap u.p) : u.y < u.p.A * u.x := by
  have ha := u.a_gt
  have hq := u.q_pos
  have hA := u.ha.1
  have hxy := add_pos u.x_pos u.y_pos
  have hd := Paired.D_bounds_wide u.p u.wide
  have hP := u.P_pos
  have hc : u.P * Paired.D u.p < u.a + u.p.q := by
    have h := mul_lt_mul_of_pos_left hd.2 hP
    unfold P at h ⊢
    linarith only [h, hq]
  have he : (u.x + u.y) ^ 2 * u.p.A < u.p.A * u.x * (1 + u.x) - u.y * (1 - u.y) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hP hd.1).le
    linarith only [mul_lt_mul_of_pos_right hc (mul_pos (sq_pos_of_pos hxy) hA), u.gap_bound hg]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr u.y_lt_one).le
  linarith only [he, mul_pos (mul_pos hA u.y_pos) hxy]

/-- Strict lower bound on b for the larger oblique direction. -/
theorem b₀_lt_b (u : Upper) (hr : u.r = plus u.p) (hC : crit u.p < u.p.C) (hg : Paired.gap u.p) :
    Oblique.b₀ u.p < u.b := by
  have hw : 0 < u.w := by
    have hc := (cPlus_sign u.p u.ha.2.1).2.1.mpr hC
    rw [← hr] at hc
    rw [w, a, w_eq u.p hc.ne]
    exact div_pos_of_neg_of_neg (by norm_num) hc
  have h := u.b_gt hw (u.y_lt hg)
  simpa only [b₀, P, a, hr, Oblique.b₀, Oblique.P, Oblique.a] using h

end Upper

end
end FourCycles.Oblique
