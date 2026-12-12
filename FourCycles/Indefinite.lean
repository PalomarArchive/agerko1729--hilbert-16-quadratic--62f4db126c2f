module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import FourCycles.Normal
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Sections 10 and 11.6. The saddle chart for indefinite determinant

The chart with opposite damping zeros is already represented by `Params`.
Here the exponent ranges over 0 < q < 1. The bound q < 1/3 and the strict
conditions used in the extremum are unnecessary.
-/

namespace FourCycles
noncomputable section
namespace Params

variable (p : Params)

/-- Indefinite saddle chart in Proposition 11.14. -/
def indefinite : Prop := 0 < p.A ∧ 0 < p.C ∧ 0 < p.q ∧ p.q < 1

/-- Indefinite chart with only one real angular direction (§11.6). -/
def oneDirection : Prop :=
  0 < p.A ∧ (p.q < 0 ∨ 1 < p.q) ∧ p.q ≠ -(1 / 2) ∧ 1 + 4 * p.k * p.C < 0

/-- Chart in the other half-plane, with reversed and scaled time. -/
def flipped : Params := ⟨p.q, p.C, 1 / p.A, -p.e / p.A, p.j / p.A ^ 2⟩

def flipPoint (z : Plane) : Plane := (-z.1 / p.A, -z.2 / p.A)

theorem flipped_indefinite (h : p.indefinite) : p.flipped.indefinite :=
  ⟨one_div_pos.mpr h.1, h.2⟩

theorem flipped_flipped (hA : p.A ≠ 0) : p.flipped.flipped = p := by
  cases p
  simp only [flipped, mk.injEq, true_and]
  dsimp only at hA
  constructor
  · field_simp
  constructor <;> field_simp

theorem flipped_field (hA : p.A ≠ 0) (z : Plane) :
    p.flipped.field.eval (p.flipPoint z) =
      ((p.field.eval z).1 / p.A ^ 2, (p.field.eval z).2 / p.A ^ 2) := by
  rw [field_eval, field_eval]
  simp only [flipPoint, flipped]
  apply Prod.ext <;> dsimp only <;> field_simp
  ring

theorem flipped_R (hA : p.A ≠ 0) (y : ℝ) :
    p.flipped.R y = p.R (-p.A * y) / p.A ^ 2 := by
  simp only [R, xNull_eq, flipped, t, div_eq_mul_inv, mul_inv_rev, inv_neg]
  field_simp
  ring

theorem flipped_residues (hA : 0 < p.A) :
    p.flipped.α = -p.β / p.A ∧ p.flipped.β = -p.α / p.A := by
  have he : -p.A * p.flipped.A = -1 := by simp [flipped, hA.ne']
  unfold α β
  rw [p.flipped_R hA.ne', p.flipped_R hA.ne', he, neg_mul_neg, mul_one]
  simp only [flipped]
  constructor <;> field_simp <;> ring

end Params
namespace Saddle
variable (p : Params)

theorem k_pos (hp : p.indefinite) : 0 < p.k := sub_pos.mpr hp.2.2.2
theorem t_pos (hp : p.indefinite) : 0 < p.t := inv_pos.mpr (by linarith [hp.2.2.1])
theorem gamma_pos (hp : p.indefinite) : 0 < p.γ := by
  have := hp.2.2.1
  have := t_pos p hp
  unfold Params.γ
  positivity

theorem theta_eq : p.θ = p.C + p.γ / p.k := by
  simp only [Params.θ, Params.γ, Params.t, inv_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem theta_pos (hp : p.indefinite) : 0 < p.θ := by
  rw [theta_eq]
  exact add_pos hp.2.1 (div_pos (gamma_pos p hp) (k_pos p hp))

def S (y : ℝ) := y ^ p.k
def J (y : ℝ) := S p y / (1 + y)
def pole (y : ℝ) := S p y / (y - p.A)
def K (y : ℝ) := -1 / p.k + (1 - p.A) / (p.q * y) - p.A / ((1 + p.q) * y ^ 2)
def F (y : ℝ) := S p y * K p y
/-- The logarithmic term restores the primitive at q = -1. -/
def height (y : ℝ) := F p p.A - F p y + if p.q = -1 then p.A * (Real.log p.A - Real.log y) else 0

theorem height_eq (hq : p.q ≠ -1) : height p = fun y => F p p.A - F p y := by
  funext y
  simp only [height, ite_eq_right hq, add_zero]

def W (y : ℝ) := -S p y * p.R y / ((y - p.A) * (1 + y))
def D (l n : ℝ) := (J p n - J p l) / (S p n - S p l)
def T (l n : ℝ) := (pole p n - pole p l) / (S p n - S p l)

theorem S_pos {y : ℝ} (hy : 0 < y) : 0 < S p y := Real.rpow_pos_of_pos hy _
theorem S_mono (hp : p.indefinite) {x y : ℝ} (hx : 0 < x) (h : x < y) : S p x < S p y :=
  Real.rpow_lt_rpow hx.le h (k_pos p hp)

/-- The partial fractions of Lemmas 5.4 and 10.2. -/
theorem force_regular (hA : 0 < p.A) (hk : p.k ≠ 0) (hq : p.q ≠ 0) (hq' : 1 + p.q ≠ 0)
    (hd : 1 + 2 * p.q ≠ 0) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    W p y = -p.γ * F p y - p.θ * S p y + p.β * J p y + p.α * pole p y := by
  unfold W F J pole K
  rw [p.R_expand hy.ne', p.interpolate_j hA hd, p.interpolate_e hA hd, theta_eq]
  unfold Params.γ Params.t
  field_simp [hd, mul_comm p.q 2]
  unfold Params.k
  ring

theorem force (hp : p.indefinite) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    W p y = -p.γ * F p y - p.θ * S p y + p.β * J p y + p.α * pole p y :=
  force_regular p hp.1 (k_pos p hp).ne' hp.2.2.1.ne' (by linarith [hp.2.2.1])
    (by linarith [hp.2.2.1]) hy hne

/-- Divided differences at equal positive heights. -/
theorem gap (hp : p.indefinite) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (he : height p l = height p n) :
    W p n - W p l = (S p n - S p l) * (-p.θ + p.β * D p l n + p.α * T p l n) := by
  have hF : F p l = F p n := by
    rw [height_eq p (by linarith [hp.2.2.1])] at he
    linarith only [he]
  have hS := S_mono p hp hl (hlA.trans hAn)
  rw [force p hp (hp.1.trans hAn) hAn.ne', force p hp hl hlA.ne, hF]
  unfold D T
  have := sub_pos.mpr hS
  field_simp
  ring

theorem paired_bounds (hp : p.indefinite) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) :
    D p l n < 1 / (1 + n) ∧ 1 / (1 + n) < 1 / (n - p.A) ∧ 1 / (n - p.A) < T p l n := by
  have hn := hp.1.trans hAn
  have hs := sub_pos.mpr (S_mono p hp hl (hlA.trans hAn))
  have hsl := S_pos p hl
  refine ⟨?_, one_div_lt_one_div_of_lt (sub_pos.mpr hAn) (by linarith [hp.1]), ?_⟩
  · rw [D, div_lt_iff₀ hs]
    have h₁ := div_lt_div_of_pos_left hsl (show 0 < 1 + l by linarith)
      (show 1 + l < 1 + n by linarith)
    unfold J
    simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁]
  · rw [T, lt_div_iff₀ hs]
    have h₁ := div_pos hsl (sub_pos.mpr hAn)
    have h₂ := div_neg_of_pos_of_neg hsl (sub_neg.mpr hlA)
    unfold pole
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

def Sd (y : ℝ) := p.k * S p y / y
def Jd (y : ℝ) := S p y * (p.k - p.q * y) / (y * (1 + y) ^ 2)
def poleD (y : ℝ) := -S p y * (p.k * p.A + p.q * y) / (y * (y - p.A) ^ 2)
def heightD (y : ℝ) := (y - p.A) * (1 + y) * S p y / y ^ 3

theorem S_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt (S p) (Sd p y) y := by
  convert! (hasDerivAt_id y).rpow_const (p := p.k) (.inl hy.ne') using 1
  simp only [id_eq, Sd, S, Real.rpow_sub hy, Real.rpow_one]
  ring

theorem J_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt (J p) (Jd p y) y := by
  convert! (S_deriv p hy).div ((hasDerivAt_id y).const_add 1) (show 1 + y ≠ 0 by positivity) using 1
  simp only [id_eq, Sd, Jd, Params.k]
  field_simp
  ring

theorem pole_deriv {y : ℝ} (hy : 0 < y) (hA : y ≠ p.A) :
    HasDerivAt (pole p) (poleD p y) y := by
  convert! (S_deriv p hy).div ((hasDerivAt_id y).sub_const p.A) (sub_ne_zero.mpr hA) using 1
  simp only [id_eq, Sd, poleD, Params.k]
  field_simp
  ring

theorem F_deriv_regular (hk : p.k ≠ 0) (hq : p.q ≠ 0) (hq' : 1 + p.q ≠ 0) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (F p) (-heightD p y) y := by
  have h₁ := (hasDerivAt_const y (1 - p.A)).div ((hasDerivAt_id y).const_mul p.q)
    (mul_ne_zero hq hy.ne')
  have h₂ := (hasDerivAt_const y p.A).div (((hasDerivAt_id y).pow 2).const_mul (1 + p.q))
    (show (1 + p.q) * y ^ 2 ≠ 0 by positivity)
  convert! (S_deriv p hy).mul ((h₁.const_add (-1 / p.k)).sub h₂) using 1
  simp only [id_eq, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Sd, heightD]
  field_simp
  unfold Params.k
  ring

theorem F_deriv (hp : p.indefinite) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (F p) (-heightD p y) y :=
  F_deriv_regular p (k_pos p hp).ne' hp.2.2.1.ne' (by linarith [hp.2.2.1]) hy

theorem height_deriv (hp : p.indefinite) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (height p) (heightD p y) y := by
  rw [height_eq p (by linarith [hp.2.2.1])]
  simpa only [neg_neg] using (F_deriv p hp hy).const_sub (F p p.A)

/-- Compensating by a multiple of the height primitive proves the weighted
mean estimate of Lemma 10.8 without changing densities under the integral. -/
def compensated (y : ℝ) :=
  J p y + p.q / (p.k * (1 + p.A)) * S p y + p.q * p.A ^ 2 / (1 + p.A) ^ 3 * F p y

theorem compensated_pos (hp : p.indefinite) {y : ℝ} (hy : 0 < y) :
    0 < deriv (compensated p) y := by
  have hd := ((J_deriv p hy).add ((S_deriv p hy).const_mul (p.q / (p.k * (1 + p.A))))).add
    ((F_deriv p hp hy).const_mul (p.q * p.A ^ 2 / (1 + p.A) ^ 3))
  have hder := hd.deriv
  change deriv (compensated p) y = _ at hder
  have hA := hp.1
  have hq := hp.2.2.1
  have hk := k_pos p hp
  have hs := S_pos p hy
  have he : deriv (compensated p) y =
      S p y / y * (1 / (1 + y) ^ 2 + p.q * (y - p.A) ^ 2 *
        (y * (1 + p.A) + p.A * (1 + y)) / ((1 + p.A) ^ 3 * y ^ 2 * (1 + y))) := by
    rw [hder]
    unfold Jd Sd heightD
    field_simp
    unfold Params.k
    ring
  rw [he]
  positivity

theorem D_lower (hp : p.indefinite) {l n : ℝ} (hl : 0 < l) (hln : l < n)
    (he : height p l = height p n) : -p.q / (p.k * (1 + p.A)) < D p l n := by
  have hd : StrictMonoOn (compensated p) (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · intro x hx
      exact (differentiableAt_of_deriv_ne_zero (compensated_pos p hp hx).ne').continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun x hx => compensated_pos p hp hx
  have hF : F p l = F p n := by
    rw [height_eq p (by linarith [hp.2.2.1])] at he
    linarith only [he]
  have h := hd hl (hl.trans hln) hln
  unfold compensated at h
  rw [hF] at h
  rw [D, lt_div_iff₀ (sub_pos.mpr (S_mono p hp hl hln)), neg_div]
  linarith only [h]

theorem K_bound (hp : p.indefinite) {y : ℝ} (hy : p.A < y) :
    -K p y < 1 / p.k + (1 + p.A) / (p.q * (1 + y)) := by
  have hq := hp.2.2.1
  have hy' := hp.1.trans hy
  have he : 1 / p.k + (1 + p.A) / (p.q * (1 + y)) + K p y =
      (y * (1 + y) + (y - p.A) * ((1 + p.q) * y + p.q * (1 + y))) /
        (p.q * y ^ 2 * (1 + p.q) * (1 + y)) := by
    have := k_pos p hp
    unfold K
    field_simp
    ring
  have he' := sub_pos.mpr hy
  have hb : 0 < 1 / p.k + (1 + p.A) / (p.q * (1 + y)) + K p y := by
    rw [he]
    positivity
  linarith only [hb]

/-- Exterior positivity bounds the negative residue at a source. -/
theorem residue_bound (hp : p.indefinite) (ha : p.α ≤ 0)
    {y : ℝ} (hy : p.A < y) (hw : 0 < W p y) :
    -p.β < p.θ * (p.k * (1 + p.A)) / p.q := by
  have hy' := hp.1.trans hy
  have hq := hp.2.2.1
  have hk := k_pos p hp
  have hA := hp.1
  have hγ := gamma_pos p hp
  have hθ : p.γ / p.k < p.θ := by rw [theta_eq]; linarith only [hp.2.1]
  have hd : 0 < 1 + y := by linarith
  have hpole : 0 < pole p y := div_pos (S_pos p hy') (sub_pos.mpr hy)
  rw [force p hp hy' hy.ne', F, J] at hw
  have hw' : 0 < -p.γ * K p y - p.θ + p.β / (1 + y) := by
    apply pos_of_mul_pos_right _ (S_pos p hy').le
    simp only [div_eq_mul_inv] at hw ⊢
    linarith only [hw, mul_nonpos_of_nonpos_of_nonneg ha hpole.le]
  have hf := mul_lt_mul_of_pos_left (K_bound p hp hy) hγ
  have hγ' := (div_lt_iff₀ hk).mp hθ
  have he := mul_lt_mul_of_pos_right hγ'
    (show 0 < (1 + p.A) / (p.q * (1 + y)) by positivity)
  apply lt_of_mul_lt_mul_right _ (inv_pos.mpr hd).le
  simp only [div_eq_mul_inv, mul_inv_rev] at hθ hf hw' he ⊢
  linarith only [hθ, hf, hw', he]

/-- The equal-force and restoring requirements obtained from a regular
match by Lemmas 3.1 and 10.2. -/
def matched : Prop :=
  (∃ l n, 0 < l ∧ l < p.A ∧ p.A < n ∧ height p l = height p n ∧ W p l = W p n) ∧
    ∃ y, p.A < y ∧ 0 < W p y

/-- Source exclusion in Lemma 10.8 together with the residue-sum
inequality in Proposition 11.14. -/
theorem source_test (hp : p.indefinite) (ha : p.α ≤ 0) (hm : matched p) :
    p.θ < p.β ∧ 0 < p.α + p.β := by
  obtain ⟨⟨l, n, hl, hlA, hAn, he, hw⟩, ⟨y, hy, hwy⟩⟩ := hm
  have hln := hlA.trans hAn
  have hn := hp.1.trans hAn
  have ht := theta_pos p hp
  have hs := sub_pos.mpr (S_mono p hp hl hln)
  have hg := gap p hp hl hlA hAn he
  rw [hw, sub_self] at hg
  have hz := (mul_eq_zero.mp hg.symm).resolve_left hs.ne'
  obtain ⟨hb₁, hb₂, hb₃⟩ := paired_bounds p hp hl hlA hAn
  have hT := (one_div_pos.mpr (sub_pos.mpr hAn)).trans hb₃
  have hβD : p.θ ≤ p.β * D p l n := by
    linarith only [hz, mul_nonpos_of_nonpos_of_nonneg ha hT.le]
  have hβ : 0 < p.β := by
    by_contra! h
    have hk := k_pos p hp
    have hq := hp.2.2.1
    have hA := hp.1
    have hbound := residue_bound p hp ha hy hwy
    have hlow := D_lower p hp hl hln he
    have hupper := mul_le_mul_of_nonpos_left hlow.le h
    have hlt : p.β * (-p.q / (p.k * (1 + p.A))) < p.θ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith only [(lt_div_iff₀ hq).mp hbound]
    exact (hβD.trans hupper).not_gt hlt
  constructor
  · have hD : D p l n < 1 := hb₁.trans ((div_lt_one (by linarith)).mpr (by linarith))
    linarith only [hβD, mul_lt_mul_of_pos_left hD hβ]
  · apply pos_of_mul_pos_left _ hT.le
    linarith only [hz, ht, mul_lt_mul_of_pos_left (hb₁.trans (hb₂.trans hb₃)) hβ]

/-- Two occupied sides must both have positive α in their respective
time orientation. No return count is used in this conclusion. -/
theorem two_sinks (hp : p.indefinite) (hl : matched p) (hr : matched p.flipped) :
    (0 < p.α ∧ p.β < 0) ∧ (0 < p.flipped.α ∧ p.flipped.β < 0) := by
  have hflip := p.flipped_indefinite hp
  obtain ⟨hα, hβ⟩ := p.flipped_residues hp.1
  have ha : 0 < p.α := by
    by_contra! ha
    obtain ⟨hb, hs⟩ := source_test p hp ha hl
    have hf : p.flipped.α < 0 := by
      rw [hα]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos ((theta_pos p hp).trans hb)) hp.1
    have hs' := (source_test p.flipped hflip hf.le hr).2
    rw [hα, hβ, ← add_div, div_pos_iff_of_pos_right hp.1] at hs'
    linarith only [hs, hs']
  have hb' : p.flipped.β < 0 := by
    rw [hβ]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos ha) hp.1
  have ha' : 0 < p.flipped.α := by
    by_contra! ha'
    exact hb'.not_ge ((theta_pos p.flipped hflip).trans (source_test p.flipped hflip ha' hr).1).le
  refine ⟨⟨ha, ?_⟩, ha', hb'⟩
  rw [hα, div_pos_iff_of_pos_right hp.1, neg_pos] at ha'
  exact ha'

/-! ## Strict slope order of positive-force positions (§10.5) -/

def regularD (y : ℝ) := -p.θ * Sd p y + p.β * Jd p y + p.α * poleD p y
def slope (y : ℝ) := p.γ + regularD p y / heightD p y
def z (y : ℝ) := y / (1 + y)
def baseline (y : ℝ) := let m := max (z y - p.k) 0; -m - m ^ 2

theorem heightD_ne {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) : heightD p y ≠ 0 := by
  have := sub_ne_zero.mpr hne
  have := S_pos p hy
  unfold heightD
  positivity

theorem W_deriv (hp : p.indefinite) {y : ℝ} (hy : 0 < y) (hA : y ≠ p.A) :
    HasDerivAt (W p) (slope p y * heightD p y) y := by
  have hd := ((((F_deriv p hp hy).const_mul (-p.γ)).sub
    ((S_deriv p hy).const_mul p.θ)).add ((J_deriv p hy).const_mul p.β)).add
    ((pole_deriv p hy hA).const_mul p.α)
  have he : W p =ᶠ[nhds y]
      (fun x => -p.γ * F p x - p.θ * S p x + p.β * J p x + p.α * pole p x) := by
    filter_upwards [eventually_gt_nhds hy, eventually_ne_nhds hA] with x hx hx'
    exact force p hp hx hx'
  convert! hd.congr_of_eventuallyEq he using 1
  rw [slope, add_mul, div_mul_cancel₀ _ (heightD_ne p hy hA)]
  unfold regularD
  ring

theorem baseline_anti {l n : ℝ} (hl : 0 < l) (hln : l < n) : baseline p n ≤ baseline p l := by
  have hz : z l < z n := (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  have h := max_le_max_right 0 (sub_le_sub_right hz.le p.k)
  unfold baseline
  linarith only [h, pow_le_pow_left₀ (le_max_right _ _) h 2]

private theorem poleD_neg (hp : p.indefinite) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    poleD p y < 0 := by
  have := hp.1
  have := hp.2.2.1
  have := k_pos p hp
  have := sub_ne_zero.mpr hne
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (S_pos p hy))
    (by positivity)) (by positivity)

private theorem high_identity (hp : p.indefinite) {y : ℝ} (hy : 0 < y) :
    p.γ * (F p y * (Jd p y / J p y) - J p y / p.k) =
      p.t ^ 2 * heightD p y * (p.k - z y - (p.k - z y) ^ 2) +
        p.t ^ 2 * S p y / y ^ 2 * (p.k - (3 - p.k) * z y) := by
  have := S_pos p hy
  have := k_pos p hp
  have := hp.2.2.1
  unfold Params.γ F K Jd J heightD z
  field_simp
  unfold Params.k
  ring

/-- A single nonincreasing baseline separates the two slopes. Multiplying
by the signed height derivative avoids a spurious pole at the section. -/
theorem regular_bound (hp : p.indefinite) (hα : 0 < p.α) (hβ : p.β ≤ p.θ)
    {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) (hw : 0 < W p y) :
    regularD p y < p.t ^ 2 * heightD p y * baseline p y := by
  have hs := S_pos p hy
  have hk := k_pos p hp
  have hθ := theta_pos p hp
  have ht := t_pos p hp
  have hJ : 0 < J p y := div_pos hs (by positivity)
  have hden : 0 < y * (1 + y) ^ 2 := by positivity
  have hsJ : Sd p y = (1 + y) * Jd p y + J p y := by
    unfold Sd Jd J
    field_simp
    unfold Params.k
    ring
  have hzk : z y ≤ p.k ↔ 0 ≤ p.k - p.q * y := by
    rw [z, div_le_iff₀ (by linarith), Params.k]
    constructor <;> intro he <;> linarith only [he]
  by_cases h : z y ≤ p.k
  · have hd : 0 ≤ Jd p y := div_nonneg (mul_nonneg hs.le (hzk.mp h)) hden.le
    have he : 0 ≤ p.θ * (1 + y) - p.β := by linarith only [hβ, mul_pos hθ hy]
    rw [regularD, hsJ, baseline, max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_nonneg he hd, mul_pos hθ hJ, mul_neg_of_pos_of_neg hα (poleD_neg p hp hy hne)]
  · have h' := lt_of_not_ge h
    have hj : Jd p y / J p y < 0 :=
      div_neg_of_neg_of_pos (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hs (lt_of_not_ge (mt hzk.mpr h))) hden) hJ
    have hc : 0 < (1 + p.A) * J p y / (y - p.A) ^ 2 :=
      div_pos (mul_pos (by linarith [hp.1]) hJ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hid : regularD p y =
        Jd p y / J p y * (W p y + p.γ * F p y) - p.θ * J p y -
          p.α * ((1 + p.A) * J p y / (y - p.A) ^ 2) := by
      rw [force p hp hy hne]
      unfold regularD Jd J pole poleD Sd
      field_simp
      unfold Params.k
      ring
    have hk' : p.k < 1 := by unfold Params.k; linarith [hp.2.2.1]
    have hz : p.k - (3 - p.k) * z y < 0 := by
      linarith only [h', mul_pos (show 0 < 2 - p.k by linarith) (hk.trans h')]
    have hres := mul_neg_of_pos_of_neg (show 0 < p.t ^ 2 * S p y / y ^ 2 by positivity) hz
    have hγ : p.γ / p.k < p.θ := by rw [theta_eq]; linarith only [hp.2.1]
    have hh : regularD p y < p.γ * (F p y * (Jd p y / J p y) - J p y / p.k) := by
      rw [hid]
      have ht' := mul_lt_mul_of_pos_right hγ hJ
      simp only [div_eq_mul_inv] at ht' hj hc ⊢
      linarith only [mul_neg_of_neg_of_pos hj hw, mul_pos hα hc, ht']
    rw [high_identity p hp hy] at hh
    unfold baseline
    rw [max_eq_left (sub_nonneg.mpr h'.le)]
    linarith only [hh, hres]

theorem slope_order (hp : p.indefinite) (hα : 0 < p.α) (hβ : p.β ≤ p.θ) {l n : ℝ}
    (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (hwl : 0 < W p l) (hwn : 0 < W p n) : slope p n < slope p l := by
  have hn := hp.1.trans hAn
  have hl' : heightD p l < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hlA) (by positivity)) (S_pos p hl)) (by positivity)
  have hn' : 0 < heightD p n := by
    have := S_pos p hn
    have := sub_pos.mpr hAn
    unfold heightD
    positivity
  have h₁ : p.t ^ 2 * baseline p l < regularD p l / heightD p l := by
    rw [lt_div_iff_of_neg hl']
    linarith only [regular_bound p hp hα hβ hl hlA.ne hwl]
  have h₂ : regularD p n / heightD p n < p.t ^ 2 * baseline p n := by
    rw [div_lt_iff₀ hn']
    linarith only [regular_bound p hp hα hβ hn hAn.ne' hwn]
  unfold slope
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left (baseline_anti p hl (hlA.trans hAn)) (sq_nonneg p.t)]

end Saddle
end
end FourCycles
