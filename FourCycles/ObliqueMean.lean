module

public import FourCycles.ObliqueBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Lemmas 10.3 and 12.5. Means at upper equal-height positions

The variable `x` measures the exterior deviation of `z = 1/(y-1)`
from `b`. Its paired interior deviation is `Y x`. We assume the branch
through zero and its equal-height differential equation. Cauchy's mean
value theorem takes the place of averaging over successive intervals.
-/

namespace FourCycles.Oblique
noncomputable section
open Set

namespace UpperMean

def S (a z : ℝ) : ℝ := (1 + 1 / z) ^ (a + 1)
def W (a z : ℝ) : ℝ := S a z / (z * (1 + z) ^ 3)

theorem S_pos (a : ℝ) {z : ℝ} (hz : 0 < z) : 0 < S a z := by unfold S; positivity
theorem W_pos (a : ℝ) {z : ℝ} (hz : 0 < z) : 0 < W a z :=
  div_pos (S_pos a hz) (by positivity)

theorem S_anti {a : ℝ} (ha : 0 < a) : StrictAntiOn (S a) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  exact Real.rpow_lt_rpow (by positivity)
    (add_lt_add_right (one_div_lt_one_div_of_lt hx hxy) 1) (by linarith)

theorem W_anti {a : ℝ} (ha : 0 < a) : StrictAntiOn (W a) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have he : x * (1 + x) ^ 3 ≤ y * (1 + y) ^ 3 :=
    mul_le_mul hxy.le (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity) hy.le
  exact (div_le_div_of_nonneg_left (S_pos a hy).le (by positivity) he).trans_lt
    (div_lt_div_of_pos_right (S_anti ha hx hy hxy) (by positivity))

theorem S_deriv (a : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (S a) (-(a + 1) * (1 + z) ^ 2 * W a z) z := by
  have he : 0 < 1 + 1 / z := by positivity
  have hd := (((hasDerivAt_const z 1).div (hasDerivAt_id z) hz.ne').const_add 1).rpow_const
    (p := a + 1) (.inl he.ne')
  have h₁ : (1 + 1 / z) ^ (a + 1 - 1) = (1 + 1 / z) ^ (a + 1) / (1 + 1 / z) := by
    rw [Real.rpow_sub he, Real.rpow_one]
  convert! hd using 1
  simp only [Pi.div_apply, id_eq, h₁, W, S]
  field_simp
  ring

/-- A branch of paired positions, up to the contact under consideration.
Its differential equation is obtained by equating the two heights. -/
structure Pair (a b : ℝ) where
  x : ℝ
  Y : ℝ → ℝ
  hx : 0 < x
  hxb : x < b
  Y₀ : Y 0 = 0
  cont : ContinuousOn Y (Icc 0 x)
  pos : ∀ t ∈ Ioc 0 x, 0 < Y t
  ode : ∀ t ∈ Ioc 0 x, HasDerivAt Y (t * W a (b - t) / (Y t * W a (b + Y t))) t

namespace Pair

variable {a b : ℝ} (h : Pair a b)

def i (t : ℝ) := b + h.Y t
def yp (t : ℝ) := t * W a (b - t) / (h.Y t * W a (h.i t))

include h in
theorem b_pos : 0 < b := h.hx.trans h.hxb

theorem positions {t : ℝ} (ht : t ∈ Icc 0 h.x) : 0 < b - t ∧ 0 < h.i t := by
  refine ⟨sub_pos.mpr (ht.2.trans_lt h.hxb), ?_⟩
  unfold i
  rcases ht.1.eq_or_lt with rfl | ht'
  · rw [h.Y₀, add_zero]; exact h.b_pos
  · exact add_pos h.b_pos (h.pos t ⟨ht', ht.2⟩)

theorem yp_pos {t : ℝ} (ht : t ∈ Ioc 0 h.x) : 0 < h.yp t := by
  obtain ⟨he, hi⟩ := h.positions ⟨ht.1.le, ht.2⟩
  exact div_pos (mul_pos ht.1 (W_pos a he)) (mul_pos (h.pos t ht) (W_pos a hi))

theorem speed {t : ℝ} (ht : t ∈ Ioc 0 h.x) :
    h.yp t * (h.Y t * W a (h.i t)) = t * W a (b - t) :=
  div_mul_cancel₀ _ (mul_pos (h.pos t ht) (W_pos a (h.positions ⟨ht.1.le, ht.2⟩).2)).ne'

theorem Y_mono : StrictMonoOn h.Y (Icc 0 h.x) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont
  rw [interior_Icc]
  intro t ht
  rw [(h.ode t ⟨ht.1, ht.2.le⟩).deriv]
  exact h.yp_pos ⟨ht.1, ht.2.le⟩

/-- Cauchy's theorem on the two squared deviations gives both strict orders_pos. -/
theorem orders_pos (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x) :
    t < h.Y t ∧ h.Y t < t * h.yp t := by
  have hcont := h.cont.mono (Icc_subset_Icc_right ht.2)
  have hY (u : ℝ) (hu : u ∈ Ioo 0 t) :
      HasDerivAt (fun s => h.Y s ^ 2) (2 * h.Y u * h.yp u) u := by
    simpa [yp, i] using! (h.ode u ⟨hu.1, hu.2.le.trans ht.2⟩).pow 2
  have hX (u : ℝ) (_ : u ∈ Ioo 0 t) :
      HasDerivAt (fun s => s ^ 2) (2 * u) u := by simpa using! (hasDerivAt_id u).pow 2
  obtain ⟨s, hs, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ ht.1 (hcont.pow 2) hY
    _ _ (continuousOn_id.pow 2) hX
  simp only [Pi.pow_apply, h.Y₀, zero_pow (by decide : 2 ≠ 0), sub_zero, id_eq] at he
  have hs' : s ∈ Ioc 0 h.x := ⟨hs.1, hs.2.le.trans ht.2⟩
  obtain ⟨es, is⟩ := h.positions ⟨hs.1.le, hs'.2⟩
  obtain ⟨et, it⟩ := h.positions ⟨ht.1.le, ht.2⟩
  have hw : t ^ 2 * W a (b - s) = h.Y t ^ 2 * W a (h.i s) := by
    apply mul_left_cancel₀ hs.1.ne'
    linear_combination W a (h.i s) / 2 * he - t ^ 2 * h.speed hs'
  have hy := h.Y_mono ⟨hs.1.le, hs'.2⟩ ⟨ht.1.le, ht.2⟩ hs.2
  have hw₁ := W_anti ha es is (show b - s < h.i s by unfold i; linarith [hs.1, h.pos s hs'])
  have hw₂ := W_anti ha et es (show b - t < b - s by linarith [hs.2])
  have hw₃ := W_anti ha is it (show h.i s < h.i t by unfold i; linarith)
  constructor
  · have hsq : t ^ 2 < h.Y t ^ 2 := by
      apply lt_of_mul_lt_mul_right _ (W_pos a is).le
      rw [← hw]
      exact mul_lt_mul_of_pos_left hw₁ (sq_pos_of_pos ht.1)
    nlinarith only [hsq, h.pos t ht]
  · apply lt_of_mul_lt_mul_right _ (mul_pos (h.pos t ht) (W_pos a it)).le
    linarith only [hw, mul_lt_mul_of_pos_left hw₂ (sq_pos_of_pos ht.1),
      mul_lt_mul_of_pos_left hw₃ (sq_pos_of_pos (h.pos t ht)),
      congrArg (fun x => t * x) (h.speed ht)]

theorem difference_mono (ha : 0 < a) : StrictMonoOn (fun t => h.Y t - t) (Icc 0 h.x) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.cont.sub continuousOn_id)
  rw [interior_Icc]
  intro t ht
  have he := h.orders_pos ha ⟨ht.1, ht.2.le⟩
  change 0 < deriv (h.Y - id) t
  rw [((h.ode t ⟨ht.1, ht.2.le⟩).sub (hasDerivAt_id t)).deriv]
  change 0 < h.yp t - 1
  nlinarith only [ht.1, he.1, he.2]

def D (t : ℝ) := S a (b - t) - S a (h.i t)
def N (t : ℝ) := (b - t) * S a (b - t) - h.i t * S a (h.i t)
def T₁ (t : ℝ) := h.N t / h.D t

def TK (t : ℝ) :=
  let F := S a (h.i t) / S a (b - t)
  (b * (b - t) / t + F * (b * h.i t / h.Y t)) / (1 - F)

def factor (t : ℝ) := (t * h.Y t) / ((a + 1) * ((1 + b) ^ 2 + t * h.Y t))
def bracket (t : ℝ) :=
  (1 + b) * (2 * a - 1 - 5 * b) + (a - 2 - 4 * b) * (h.Y t - t) -
    (h.Y t - t) ^ 2 - t * h.Y t

/-- Endpoint mean in the proof of Lemma 10.3. -/
def shell (t : ℝ) := b * (a - b) / (a + 1) + h.factor t * h.bracket t

def Dp (t : ℝ) :=
  (a + 1) * (1 + (b - t)) ^ 2 * W a (b - t) +
    (a + 1) * (1 + h.i t) ^ 2 * W a (h.i t) * h.yp t

def Np (t : ℝ) :=
  (b - t) * (a - (b - t)) * (1 + (b - t)) ^ 2 * W a (b - t) +
    h.i t * (a - h.i t) * (1 + h.i t) ^ 2 * W a (h.i t) * h.yp t

theorem D_pos (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x) : 0 < h.D t := by
  obtain ⟨he, hi⟩ := h.positions ⟨ht.1.le, ht.2⟩
  exact sub_pos.mpr (S_anti ha he hi (by unfold i; linarith [ht.1, h.pos t ht]))

theorem Dp_pos (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x) : 0 < h.Dp t := by
  obtain ⟨he, hi⟩ := h.positions ⟨ht.1.le, ht.2⟩
  have := W_pos a he
  have := W_pos a hi
  have := h.yp_pos ht
  unfold Dp
  positivity

theorem D_deriv {t : ℝ} (ht : t ∈ Ioc 0 h.x) : HasDerivAt h.D (h.Dp t) t := by
  obtain ⟨he, hi⟩ := h.positions ⟨ht.1.le, ht.2⟩
  have hl := (S_deriv a he).comp t ((hasDerivAt_id t).const_sub b)
  have hr := (S_deriv a hi).comp t ((h.ode t ht).const_add b)
  convert! hl.sub hr using 1
  unfold Dp yp i
  ring

private theorem zS_deriv (a : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => x * S a x) (-z * (a - z) * (1 + z) ^ 2 * W a z) z := by
  convert! (hasDerivAt_id z).mul (S_deriv a hz) using 1
  simp only [id_eq, W]
  field_simp
  ring

theorem N_deriv {t : ℝ} (ht : t ∈ Ioc 0 h.x) : HasDerivAt h.N (h.Np t) t := by
  obtain ⟨he, hi⟩ := h.positions ⟨ht.1.le, ht.2⟩
  have hl := (zS_deriv a he).comp t ((hasDerivAt_id t).const_sub b)
  have hr := (zS_deriv a hi).comp t ((h.ode t ht).const_add b)
  convert! hl.sub hr using 1
  unfold Np yp i
  ring

theorem shell_mul (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x) : h.shell t * h.Dp t = h.Np t := by
  have ht' := ht.1
  have hy := h.pos t ht
  have hw := W_pos a (h.positions ⟨ht.1.le, ht.2⟩).2
  have hi : 0 < (1 + b) ^ 2 + t * h.Y t := by positivity
  unfold shell factor bracket Dp Np yp
  field_simp
  unfold i
  ring

theorem ND_cont : ContinuousOn h.N (Icc 0 h.x) ∧ ContinuousOn h.D (Icc 0 h.x) := by
  have hS : ContinuousOn (S a) (Ioi 0) :=
    fun z hz => (S_deriv a hz).continuousAt.continuousWithinAt
  have he : ContinuousOn (fun t => b - t) (Icc 0 h.x) := continuousOn_const.sub continuousOn_id
  have hi : ContinuousOn h.i (Icc 0 h.x) := continuousOn_const.add h.cont
  have hSe := hS.comp he (fun t ht => (h.positions ht).1)
  have hSi := hS.comp hi (fun t ht => (h.positions ht).2)
  exact ⟨(he.mul hSe).sub (hi.mul hSi), hSe.sub hSi⟩

/-- The interval mean T₁ equals the endpoint mean at a strictly earlier
height, by Cauchy's mean value theorem. -/
theorem earlier (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x) :
    ∃ s ∈ Ioo 0 t, h.T₁ t = h.shell s := by
  obtain ⟨hn, hd⟩ := h.ND_cont
  have hsub : Icc 0 t ⊆ Icc 0 h.x := Icc_subset_Icc_right ht.2
  obtain ⟨s, hs, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ ht.1 (hn.mono hsub)
    (fun u hu => h.N_deriv ⟨hu.1, hu.2.le.trans ht.2⟩) _ _ (hd.mono hsub)
    (fun u hu => h.D_deriv ⟨hu.1, hu.2.le.trans ht.2⟩)
  have hs' : s ∈ Ioc 0 h.x := ⟨hs.1, hs.2.le.trans ht.2⟩
  have hN : h.N 0 = 0 := by simp [N, i, h.Y₀]
  have hD : h.D 0 = 0 := by simp [D, i, h.Y₀]
  rw [hN, hD, sub_zero, sub_zero, ← h.shell_mul ha hs'] at he
  refine ⟨s, hs, ?_⟩
  apply (div_eq_iff (h.D_pos ha ht).ne').mpr
  apply mul_right_cancel₀ (h.Dp_pos ha hs').ne'
  linarith only [he]

theorem factor_pos (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x) : 0 < h.factor t := by
  have ht' := ht.1
  have hy := h.pos t ht
  unfold factor
  positivity

private theorem bracket_early (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x)
    (hd : h.Y t - t ≤ a - 2 - 4 * b) : 0 < h.bracket t := by
  have hb := h.b_pos
  have hδ := sub_pos.mpr (h.orders_pos ha ht).1
  have htb := ht.2.trans_lt h.hxb
  have h₁ : t * h.Y t < b * (a - 2 - 3 * b) :=
    (mul_lt_mul_of_pos_right htb (h.pos t ht)).trans
      (mul_lt_mul_of_pos_left (by linarith) hb)
  have h₂ := mul_nonneg hδ.le (sub_nonneg.mpr hd)
  have h₃ := mul_pos (show 0 < a - 2 - 4 * b by linarith) (show 0 < 2 + b by positivity)
  unfold bracket
  linarith only [h₁, h₂, h₃, hb, sq_nonneg b]

/-- Once the correction to the section value is nonpositive, it falls
strictly at all later positive heights. -/
theorem shell_falls (ha : 0 < a) {s t : ℝ} (hs : s ∈ Ioc 0 h.x) (ht : t ∈ Ioc 0 h.x)
    (hst : s < t) (hs' : h.bracket s ≤ 0) : h.shell t < h.shell s := by
  have hdd := h.difference_mono ha ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ hst
  have hyt := (h.orders_pos ha ht).1
  have hy := h.Y_mono ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ hst
  have hprod : s * h.Y s < t * h.Y t :=
    (mul_lt_mul_of_pos_right hst (h.pos s hs)).trans (mul_lt_mul_of_pos_left hy ht.1)
  have hs₀ : a - 2 - 4 * b < h.Y s - s := by
    by_contra! he
    exact hs'.not_gt (h.bracket_early ha hs he)
  have hbr : h.bracket t < h.bracket s := by
    have he := mul_pos (sub_pos.mpr hdd) (show 0 < (h.Y s - s) + (h.Y t - t) -
      (a - 2 - 4 * b) by linarith)
    unfold bracket
    linarith only [hprod, he]
  have hfactor : h.factor s < h.factor t := by
    have hb := h.b_pos
    have hs₁ := mul_pos hs.1 (h.pos s hs)
    have ht₁ := mul_pos ht.1 (h.pos t ht)
    unfold factor
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_right hprod (show 0 < (a + 1) * (1 + b) ^ 2 by positivity)]
  have hcomp := (mul_lt_mul_of_pos_left hbr (h.factor_pos ha ht)).trans_le
    (mul_le_mul_of_nonpos_right hfactor.le hs')
  unfold shell
  linarith only [hcomp]

/-- Positive derivative of the interval mean forces the strict angle and
residue bounds in Lemma 10.3, also used for the reflected upper chart. -/
theorem T₁_test (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x) (hd : 0 < deriv h.T₁ t) :
    b < (2 * a - 1) / 5 ∧ b * (a - b) / (a + 1) < h.T₁ t := by
  have hD := h.D_pos ha ht
  have hDp := h.Dp_pos ha ht
  have hd' := ((h.N_deriv ht).div (h.D_deriv ht) hD.ne').deriv
  change deriv h.T₁ t = _ at hd'
  rw [hd', ← h.shell_mul ha ht] at hd
  have hh := (div_pos_iff_of_pos_right (sq_pos_of_pos hD)).mp hd
  have he : h.T₁ t < h.shell t := by
    apply (div_lt_iff₀ hD).mpr
    apply lt_of_mul_lt_mul_right _ hDp.le
    linarith only [hh]
  obtain ⟨s, hs, hval⟩ := h.earlier ha ht
  have hs' : s ∈ Ioc 0 h.x := ⟨hs.1, hs.2.le.trans ht.2⟩
  have hbr : 0 < h.bracket s := by
    by_contra! hx
    rw [hval] at he
    exact he.not_ge (h.shell_falls ha hs' ht hs.2 hx).le
  constructor
  · by_contra! hx
    have hb := h.b_pos
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + b by linarith)
      (show 2 * a - 1 - 5 * b ≤ 0 by linarith)
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (show a - 2 - 4 * b ≤ 0 by linarith)
      (sub_nonneg.mpr (h.orders_pos ha hs').1.le)
    unfold bracket at hbr
    linarith only [hbr, h₁, h₂, sq_nonneg (h.Y s - s), mul_pos hs.1 (h.pos s hs')]
  · rw [hval, shell]
    exact lt_add_of_pos_right _ (mul_pos (h.factor_pos ha hs') hbr)

private theorem quotient_falls {f g : ℝ → ℝ} {x : ℝ} {F G : ℝ}
    (hf : HasDerivAt f F x) (hg : HasDerivAt g G x)
    (hf' : F < 0) (hg' : 0 < G) (hf₀ : 0 < f x) (hg₀ : 0 < g x) :
    ∃ d < 0, HasDerivAt (fun t => f t / g t) d x :=
  ⟨_, div_neg_of_neg_of_pos
    (sub_neg.mpr ((mul_neg_of_neg_of_pos hf' hg₀).trans (mul_pos hf₀ hg'))) (sq_pos_of_pos hg₀),
    hf.div hg hg₀.ne'⟩

/-- The pole divided difference is strictly decreasing and exceeds 1/(n-K). -/
theorem TK_bounds (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x) :
    b * (b - t) / t < h.TK t ∧ ∃ d < 0, HasDerivAt h.TK d t := by
  let F := fun x => S a (h.i x) / S a (b - x)
  let E := fun x => b * (b - x) / x
  let I := fun x => b * h.i x / h.Y x
  have ht' := ht.1
  have hy := h.pos t ht
  have hyp := h.yp_pos ht
  have hb := h.b_pos
  obtain ⟨he, hi⟩ := h.positions ⟨ht.1.le, ht.2⟩
  have hE : 0 < E t := div_pos (mul_pos hb he) ht'
  have hI : 0 < I t := div_pos (mul_pos hb hi) hy
  have hF : 0 < F t := div_pos (S_pos a hi) (S_pos a he)
  have hF' : 0 < 1 - F t :=
    sub_pos.mpr ((div_lt_one (S_pos a he)).mpr (sub_pos.mp (h.D_pos ha ht)))
  have hdY : HasDerivAt h.Y (h.yp t) t := h.ode t ht
  have hdF : ∃ d < 0, HasDerivAt F d t := by
    have h₁ := (S_deriv a hi).comp t (hdY.const_add b)
    have h₂ := (S_deriv a he).comp t ((hasDerivAt_id t).const_sub b)
    have hneg (z : ℝ) (hz : 0 < z) : -(a + 1) * (1 + z) ^ 2 * W a z < 0 := by
      have := W_pos a hz
      rw [neg_mul, neg_mul, neg_lt_zero]
      positivity
    exact quotient_falls h₁ h₂ (mul_neg_of_neg_of_pos (hneg _ hi) hyp)
      (mul_pos_of_neg_of_neg (hneg _ he) (by norm_num)) (S_pos a hi) (S_pos a he)
  have hdE : HasDerivAt E (-b ^ 2 / t ^ 2) t := by
    convert! ((((hasDerivAt_id t).const_sub b).const_mul b).div (hasDerivAt_id t) ht'.ne') using 1
    simp only [id_eq]
    ring
  have hdI : HasDerivAt I (-(b ^ 2 * h.yp t) / (h.Y t) ^ 2) t := by
    convert! (((hdY.const_add b).const_mul b).div hdY hy.ne') using 1
    ring
  constructor
  · change E t < (E t + F t * I t) / (1 - F t)
    rw [lt_div_iff₀ hF']
    linarith only [mul_pos hF (add_pos hE hI)]
  · obtain ⟨d, hd, hf⟩ := hdF
    have he' : -b ^ 2 / t ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith [sq_pos_of_pos hb])
      (sq_pos_of_pos ht')
    have hi' : -(b ^ 2 * h.yp t) / h.Y t ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (sq_pos_of_pos hy)
    exact quotient_falls (hdE.add (hf.mul hdI)) (hf.const_sub 1)
      (add_neg he' (add_neg (mul_neg_of_neg_of_pos hd hI) (mul_neg_of_pos_of_neg hF hi')))
      (neg_pos.mpr hd) (add_pos hE (mul_pos hF hI)) hF'

/-- The divided difference of the upper forces in either direction. -/
def gap (ℓ U V t : ℝ) := ℓ - U * h.T₁ t - V * h.TK t

theorem at_gap_pos (ha : 0 < a) {ℓ U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (he : h.gap ℓ U V h.x = 0) (hd : deriv (h.gap ℓ U V) h.x ≤ 0) :
    b < (2 * a - 1) / 5 ∧ b * (a - b) / (a + 1) < h.T₁ h.x ∧
      V * (b * (b - h.x) / h.x) < ℓ - U * (b * (a - b) / (a + 1)) := by
  have ht : h.x ∈ Ioc 0 h.x := ⟨h.hx, le_rfl⟩
  obtain ⟨hTK, d, hd', hk⟩ := h.TK_bounds ha ht
  have h₁ : DifferentiableAt ℝ h.T₁ h.x :=
    ((h.N_deriv ht).div (h.D_deriv ht) (h.D_pos ha ht).ne').differentiableAt
  have h₂ := (((h₁.hasDerivAt.const_mul U).const_sub ℓ).sub (hk.const_mul V)).deriv
  change deriv (h.gap ℓ U V) h.x = _ at h₂
  have h₃ : 0 < deriv h.T₁ h.x := by
    apply pos_of_mul_pos_right _ hU.le
    linarith only [hd, h₂, mul_neg_of_pos_of_neg hV hd']
  obtain ⟨hb, hv⟩ := h.T₁_test ha ht h₃
  refine ⟨hb, hv, ?_⟩
  unfold gap at he
  linarith only [mul_lt_mul_of_pos_left hTK hV, mul_lt_mul_of_pos_left hv hU, he]

theorem orders (ha : 1 < a) {t : ℝ} (ht : t ∈ Ioc 0 h.x) :
    t < h.Y t ∧ h.Y t < t * h.yp t :=
  h.orders_pos (zero_lt_one.trans ha) ht

theorem at_gap (ha : 1 < a) {ℓ U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (he : h.gap ℓ U V h.x = 0) (hd : deriv (h.gap ℓ U V) h.x ≤ 0) :
    b < (2 * a - 1) / 5 ∧ b * (a - b) / (a + 1) < h.T₁ h.x ∧
      V * (b * (b - h.x) / h.x) < ℓ - U * (b * (a - b) / (a + 1)) :=
  h.at_gap_pos (zero_lt_one.trans ha) hU hV he hd

end Pair
end UpperMean

/-- Dynamical input from Lemma 12.5. -/
def upperGap (a b : ℝ) : Prop :=
  ∃ (h : UpperMean.Pair a b) (ℓ U V : ℝ), 0 < U ∧ 0 < V ∧
    h.gap ℓ U V h.x = 0 ∧ deriv (h.gap ℓ U V) h.x ≤ 0

/-- Combined coefficient bounds for the upper rows of the five-case test.
The two gap hypotheses concern distinct projections of the same orbit. -/
theorem Upper.b_bounds (u : Upper) (hr : u.r = plus u.p) (hC : crit u.p < u.p.C)
    (hg : Paired.gap u.p) (hu : upperGap u.a u.b) :
    Oblique.b₀ u.p < u.b ∧ u.b < Oblique.P u.p / 5 := by
  refine ⟨u.b₀_lt_b hr hC hg, ?_⟩
  obtain ⟨h, ℓ, U, V, hU, hV, he, hd⟩ := hu
  have h' := (h.at_gap u.a_gt hU hV he hd).1
  simpa only [Oblique.P, Oblique.a, Upper.a, hr] using h'

end
end FourCycles.Oblique
