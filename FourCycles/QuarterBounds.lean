module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import FourCycles.Response
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Algebraic estimates in §13

Here r=p/n and f=exp(t/2)/r. After rational substitution, Lemma 13.5
uses positivity of polynomials in r−1 and f−1. We verify the signs
by ring normalization and inequalities over the reals.
-/

noncomputable section

namespace FourCycles.Quarter

def z (r : ℝ) : ℝ := (r - 1) / (r + 1)

def A (r f : ℝ) : ℝ :=
  (r - 1) ^ 2 * (f ^ 2 * (2 - r) + r * (2 * r - 1)) / (2 * f * r ^ 2)

def F (r f : ℝ) : ℝ :=
  3 * (r - 1) ^ 3 * (f ^ 4 * (4 + r - r ^ 2) + r * (4 * r ^ 2 + r - 1)) /
    (2 * f ^ 2 * r ^ 3)

def N (r f : ℝ) : ℝ :=
  (r ^ 2 - 1) * ((f * r)⁻¹ + f * r / r ^ 2)

def J (r f : ℝ) : ℝ :=
  (r + 1) * (f ^ 2 * (2 * r - 1) + r - 2) / (f * r)

def lowerT (r f : ℝ) : ℝ := 2 * (f * r - 1) * (1 - 1 / r ^ 2)

theorem z_pos {r : ℝ} (hr : 1 < r) : 0 < z r := by
  unfold z
  positivity

theorem N_pos {r f : ℝ} (hr : 1 < r) (hf : 1 < f) : 0 < N r f := by
  have h : 0 < r ^ 2 - 1 := by nlinarith
  unfold N
  positivity

theorem lowerT_pos {r f : ℝ} (hr : 1 < r) (hf : 1 < f) : 0 < lowerT r f := by
  have h : 1 < r ^ 2 := by nlinarith
  have h₁ : 1 / r ^ 2 < 1 := (div_lt_one (by positivity)).mpr h
  have h₂ : 1 < f * r := one_lt_mul_of_lt_of_le hf hr.le
  unfold lowerT
  positivity

theorem A_div_z {r f : ℝ} (hr : 1 < r) (hf : 1 < f) :
    A r f / z r + N r f / 2 = (f ^ 2 + r ^ 2) * (r ^ 2 - 1) / (f * r ^ 2) := by
  have h : 0 < r - 1 := sub_pos.mpr hr
  unfold A z N
  field_simp
  ring

set_option maxHeartbeats 1500000 in
/-- The coefficient estimate and the two polynomial inequalities used at
a zero of Γ_z, evaluated at the lower bound on the first variation. -/
theorem bounds_at_lowerT {r f : ℝ} (hr : 1 < r) (hf : 1 < f) :
    0 < lowerT r f / 2 + A r f ∧
    0 < F r f + lowerT r f * N r f ∧
    0 < F r f + lowerT r f * (A r f / z r + N r f) + 2 * A r f * (N r f - J r f) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 < x ∧ r = 1 + x := ⟨r - 1, sub_pos.mpr hr, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 < y ∧ f = 1 + y := ⟨f - 1, sub_pos.mpr hf, by ring⟩
  unfold F lowerT A z N J
  simp only [add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> positivity

/-- Lemma 13.5, first assertion, assuming the comparison lower bound. -/
theorem algebraic_bounds {r f T : ℝ} (hr : 1 < r) (hf : 1 < f)
    (ht : lowerT r f ≤ T) :
    0 < T / 2 + A r f ∧
    0 < F r f + T * N r f ∧
    0 < F r f + T * (A r f / z r + N r f) + 2 * A r f * (N r f - J r f) := by
  obtain ⟨h₁, h₂, h₃⟩ := bounds_at_lowerT hr hf
  have hn := N_pos hr hf
  have ha : 0 < A r f / z r + N r f := by
    have hr' : 0 < r ^ 2 - 1 := by nlinarith
    have hp : 0 < A r f / z r + N r f / 2 := by
      rw [A_div_z hr hf]
      positivity
    linarith
  exact ⟨by linarith, by linarith only [h₂, mul_le_mul_of_nonneg_right ht hn.le],
    by linarith only [h₃, mul_le_mul_of_nonneg_right ht ha.le]⟩

lemma B_deriv (t : ℝ) {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    HasDerivAt (Response.B t)
      (2 * (Real.exp (t / 2) * (1 - 3 * w) / (1 + w) ^ 3 +
        Real.exp (-t / 2) * (1 + 3 * w) / (1 - w) ^ 3)) w := by
  have hm : 0 < 1 - w := sub_pos.mpr hw'
  have h := hasDerivAt_id' w
  have h₁ := (h.const_sub 1).const_mul (Real.exp (t / 2))
  have h₂ := (h.const_add 1).const_mul (Real.exp (-t / 2))
  have h₃ := h₁.div ((h.const_add 1).pow 2) (by dsimp; positivity)
  have h₄ := h₂.div ((h.const_sub 1).pow 2) (by dsimp; positivity)
  convert! (h.const_mul 2).mul (h₃.add h₄) using 1
  dsimp
  field_simp
  ring

lemma C_deriv (t : ℝ) {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    HasDerivAt (Response.C t)
      (24 * w * (Real.exp t * (w ^ 2 - 5 * w + 2) / (1 + w) ^ 5 +
        Real.exp (-t) * (w ^ 2 + 5 * w + 2) / (1 - w) ^ 5)) w := by
  have hm : 0 < 1 - w := sub_pos.mpr hw'
  have h := hasDerivAt_id' w
  have h₁ := (h.const_sub 1).const_mul (Real.exp t)
  have h₂ := (h.const_add 1).const_mul (Real.exp (-t))
  have h₃ := h₁.div ((h.const_add 1).pow 4) (by dsimp; positivity)
  have h₄ := h₂.div ((h.const_sub 1).pow 4) (by dsimp; positivity)
  convert! ((h.pow 2).const_mul 24).mul (h₃.add h₄) using 1
  dsimp
  field_simp
  ring

/-- The rational expressions are the differentiated transport coefficients
and the auxiliary term J of §13.2. -/
theorem transport_coefficients {t r f : ℝ} (hr : 1 < r) (hf : 1 < f)
    (hE : Real.exp (t / 2) = f * r) :
    (z r) ^ 2 * deriv (Response.B t) (z r) = A r f ∧
    (z r) ^ 2 * deriv (Response.C t) (z r) = F r f ∧
    Response.B t (z r) + 2 * (Real.exp (t / 2) - (Real.exp (t / 2))⁻¹) = J r f := by
  have hw : z r < 1 := (div_lt_one (by positivity : 0 < r + 1)).mpr (by linarith)
  have he : Real.exp t = (f * r) ^ 2 := by
    rw [show t = t / 2 + t / 2 by ring, Real.exp_add, hE, pow_two]
  have hp : 1 + z r = 2 * r / (r + 1) := by unfold z; field_simp; ring
  have hm : 1 - z r = 2 / (r + 1) := by unfold z; field_simp; ring
  rw [(B_deriv t (z_pos hr) hw).deriv, (C_deriv t (z_pos hr) hw).deriv]
  unfold Response.B
  rw [neg_div, Real.exp_neg, Real.exp_neg, hE, he, hp, hm]
  unfold z A F J
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

def rStar (t : ℝ) : ℝ :=
  Real.exp (t / 2) * (Real.exp (t / 2) - 1 - t / 2) /
    (1 + (t / 2 - 1) * Real.exp (t / 2))

def TStar (t : ℝ) : ℝ := t * (rStar t - 1 / rStar t)

private lemma den_pos {x : ℝ} (hx : 0 < x) : 0 < 1 + (x - 1) * Real.exp x := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hx))
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos x)] at h
  linarith

private lemma exp_pade {x : ℝ} (hx : 0 < x) : 0 < 2 + x + (x - 2) * Real.exp x := by
  have hd (u : ℝ) :
      HasDerivAt (fun y : ℝ => 2 + y + (y - 2) * Real.exp y)
        (1 + (u - 1) * Real.exp u) u := by
    convert! ((hasDerivAt_id' u).const_add 2).add
      (((hasDerivAt_id' u).sub_const 2).mul (Real.hasDerivAt_exp u)) using 1
    ring
  have hm := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (by
      intro u hu
      rw [interior_Ici] at hu
      rw [(hd u).deriv]
      exact den_pos hu)
  simpa using hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx.le) hx

theorem rStar_lt {t : ℝ} (ht : 0 < t) : rStar t < Real.exp (t / 2) := by
  have h : 0 < t / 2 := by positivity
  unfold rStar
  apply (div_lt_iff₀ (den_pos h)).mpr
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  linarith only [exp_pade h]

private lemma exp_sq {x : ℝ} (hx : 0 < x) :
    Real.exp x * x ^ 2 < (Real.exp x - 1) ^ 2 := by
  have he : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hs := Real.self_lt_sinh_iff.mpr (by positivity : 0 < x / 2)
  rw [Real.sinh_eq, Real.exp_neg] at hs
  have hh : x * Real.exp (x / 2) < Real.exp x - 1 := by
    rw [he]
    field_simp at hs
    linarith only [hs]
  calc
    Real.exp x * x ^ 2 = (x * Real.exp (x / 2)) ^ 2 := by rw [he]; ring
    _ < _ := pow_lt_pow_left₀ hh (by positivity) (by norm_num)

theorem TStar_lower {t r f : ℝ} (ht : 0 < t) (hr : 1 < r)
    (hr' : r ≤ rStar t) (he : Real.exp (t / 2) = f * r) :
    lowerT r f < TStar t := by
  have hx : 0 < t / 2 := by positivity
  have h₀ : 2 * (Real.exp (t / 2) - 1) < t * rStar t := by
    rw [rStar, ← mul_div_assoc, lt_div_iff₀ (den_pos hx)]
    nlinarith only [exp_sq hx]
  have hr'' : 1 < rStar t := lt_of_lt_of_le hr hr'
  have h₁ : 0 < 1 - 1 / r ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have h₂ : 1 - 1 / r ^ 2 ≤ 1 - 1 / (rStar t) ^ 2 := by
    gcongr
  calc
    lowerT r f = 2 * (Real.exp (t / 2) - 1) * (1 - 1 / r ^ 2) := by rw [lowerT, he]
    _ < t * rStar t * (1 - 1 / r ^ 2) := mul_lt_mul_of_pos_right h₀ h₁
    _ ≤ t * rStar t * (1 - 1 / (rStar t) ^ 2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = TStar t := by unfold TStar; field_simp

/-- The threshold test in Lemma 13.5. -/
private def threshold (r f : ℝ) : ℝ :=
  f ^ 2 * (5 * r ^ 2 - 7 * r + 6) - 2 * f * (r + 1) - 6 * r ^ 3 + 9 * r ^ 2 - 3 * r

private theorem threshold_pos {r f : ℝ} (hr : 1 < r)
    (hf : 9 * Real.sqrt r / 8 ≤ f) : 0 < threshold r f := by
  have hs : 1 < Real.sqrt r := by
    nlinarith [Real.sq_sqrt (show 0 ≤ r by linarith), Real.sqrt_nonneg r]
  let s := Real.sqrt r - 1
  let q := f - 9 * Real.sqrt r / 8
  have h₁ : 0 < s := sub_pos.mpr hs
  have h₂ : 0 ≤ q := sub_nonneg.mpr hf
  have h₃ : r = (1 + s) ^ 2 := by
    dsimp only [s]
    nlinarith only [Real.sq_sqrt (show 0 ≤ r by linarith)]
  have h₄ : f = 9 * (1 + s) / 8 + q := by dsimp [s, q]; ring
  rw [h₃, h₄]
  unfold threshold
  ring_nf
  positivity

theorem ratio_threshold {r f T : ℝ} (hr : 1 < r) (hf : 1 < f)
    (hl : lowerT r f ≤ T) (hu : T < 6 * A r f) :
    f < 9 * Real.sqrt r / 8 ∧ 64 * (f * r) ^ 2 < 81 * r ^ 3 := by
  have hh : lowerT r f - 6 * A r f = (r - 1) / (f * r ^ 2) * threshold r f := by
    unfold lowerT A threshold
    field_simp
    ring
  have h : f < 9 * Real.sqrt r / 8 := by
    by_contra! hn
    have hp := threshold_pos hr hn
    have hs : 0 < (r - 1) / (f * r ^ 2) * threshold r f := by positivity
    linarith
  refine ⟨h, ?_⟩
  have hq : 64 * f ^ 2 < 81 * r := by
    nlinarith [Real.sq_sqrt (show 0 ≤ r by linarith), Real.sqrt_nonneg r]
  nlinarith only [mul_lt_mul_of_pos_right hq (by positivity : 0 < r ^ 2)]

theorem ratio_lower {t r f T : ℝ} (hr : 1 < r) (hf : 1 < f)
    (he : Real.exp (t / 2) = f * r) (hl : lowerT r f ≤ T) (hu : T < 6 * A r f) :
    23 / 25 * Real.exp (t / 3) < r := by
  have hh := (ratio_threshold hr hf hl hu).2
  have heq : (f * r) ^ 2 = (Real.exp (t / 3)) ^ 3 := by
    rw [← he, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq] at hh
  by_contra! hn
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ r) hn 3
  nlinarith only [ht, hh, pow_pos (Real.exp_pos (t / 3)) 3]

/-- Normalized coefficient as a function of r with E held fixed. -/
def Y (E r : ℝ) : ℝ :=
  3 * (r - 1) * (E ^ 2 * (2 - r) + r ^ 3 * (2 * r - 1)) /
    (E * r ^ 2 * (r + 1))

theorem Y_eq {r f : ℝ} (hr : 1 < r) (hf : 0 < f) :
    6 * A r f = Y (f * r) r * (r - 1 / r) := by
  unfold A Y
  field_simp
  ring

private def Ynumer (r q : ℝ) : ℝ :=
  q * (r ^ 3 - 6 * r ^ 2 + 3 * r + 4) + 4 * r ^ 4 + 3 * r ^ 3 - 6 * r ^ 2 + r

private theorem Ynumer_pos {r q : ℝ} (hr : 1 < r) (hq : 0 ≤ q) (hq' : q ≤ 81 * r / 64) :
    0 < Ynumer r q := by
  have hp : 0 < Ynumer r 0 ∧ 0 < Ynumer r (81 * r / 64) := by
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 < x ∧ r = 1 + x :=
      ⟨r - 1, sub_pos.mpr hr, by ring⟩
    unfold Ynumer
    constructor <;> ring_nf <;> positivity
  unfold Ynumer at *
  rcases le_or_gt 0 (r ^ 3 - 6 * r ^ 2 + 3 * r + 4) with h | h
  · linarith only [hp.1, mul_nonneg hq h]
  · linarith only [hp.2, mul_le_mul_of_nonpos_right hq' h.le]

private theorem Y_deriv {E r : ℝ} (hr : 1 < r) (he : 0 < E) :
    HasDerivAt (Y E) (3 * Ynumer r ((E / r) ^ 2) / (E * r * (r + 1) ^ 2)) r := by
  have h := hasDerivAt_id' r
  have ha := ((h.sub_const 1).const_mul 3).mul
    (((h.const_sub 2).const_mul (E ^ 2)).add ((h.pow 3).mul ((h.const_mul 2).sub_const 1)))
  have hb := ((h.pow 2).const_mul E).mul (h.add_const 1)
  convert! ha.div hb (by dsimp; positivity) using 1
  dsimp [Ynumer]
  field_simp
  ring

/-- Increase on the domain of the speed-ratio test, including a closed
lower endpoint satisfying equality. -/
theorem Y_increases {E x y : ℝ} (hE : 0 < E) (hx : 1 < x) (hxy : x < y)
    (h : 64 * E ^ 2 ≤ 81 * x ^ 3) : Y E x < Y E y := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc x y)
    (fun r hr => (Y_deriv (hx.trans_le hr.1) hE).continuousAt.continuousWithinAt) (by
      intro r hr
      rw [interior_Icc] at hr
      have h₀ := hx.trans hr.1
      have hp : (E / r) ^ 2 ≤ 81 * r / 64 := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        nlinarith only [h, pow_le_pow_left₀ (by positivity : 0 ≤ x) hr.1.le 3]
      have hh := Ynumer_pos h₀ (sq_nonneg _) hp
      rw [(Y_deriv h₀ hE).deriv]
      positivity)
  exact hm ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy

/-- The exclusion of the range Λ≤2/9, given the comparison with the
affine flight of slope 2/9. Write a=exp(t/6). -/
theorem affine_threshold {r f T a : ℝ} (hr : 1 < r) (hf : 1 < f)
    (ha : 1 < a) (hE : f * r = a ^ 3) (hl : lowerT r f ≤ T)
    (hcomp : r ≤ a ^ 2)
    (hT : 3 * (a - 1 / a) * (a ^ 2 - 1 / a ^ 2) ≤ T) :
    6 * A r f ≤ T := by
  by_contra! hg
  have hp : 0 < r - 1 / r := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  have hbase := (ratio_threshold hr hf hl hg).2
  have h₁ : Y (f * r) r ≤ Y (f * r) (a ^ 2) := by
    rcases hcomp.eq_or_lt with h | h
    · rw [h]
    · exact (Y_increases (by positivity) hr h hbase.le).le
  have h₂ : Y (f * r) (a ^ 2) = 3 * (a - 1 / a) := by
    rw [hE]
    unfold Y
    field_simp
    ring
  rw [h₂] at h₁
  have h₃ : 0 ≤ 3 * (a - 1 / a) := by
    have : 1 / a < a := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    positivity
  have h₄ : r - 1 / r ≤ a ^ 2 - 1 / a ^ 2 := by gcongr
  rw [Y_eq hr (by positivity)] at hg
  exact (not_lt_of_ge ((mul_le_mul h₁ h₄ hp.le h₃).trans hT)) hg

/-- Lemma 13.5, threshold for the fitted turn slope. -/
theorem slope_threshold {t r f T Λ : ℝ} (ht : 0 < t) (hr : 1 < r) (hf : 1 < f)
    (he : Real.exp (t / 2) = f * r) (hl : lowerT r f ≤ T) (hu : T < 6 * A r f)
    (hcomp : Λ ≤ 2 / 9 →
      r ≤ Real.exp (t / 3) ∧
      3 * (Real.exp (t / 6) - Real.exp (-t / 6)) *
        (Real.exp (t / 3) - Real.exp (-t / 3)) ≤ T) : 2 / 9 < Λ := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := hcomp h
  have hp : 1 < Real.exp (t / 6) := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    positivity
  have h3 : Real.exp (t / 2) = Real.exp (t / 6) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h2 : Real.exp (t / 3) = Real.exp (t / 6) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [neg_div, Real.exp_neg, ← one_div, h2] at h₂
  rw [h2] at h₁
  exact (not_lt_of_ge (affine_threshold hr hf hp (he.symm.trans h3) hl h₁ h₂)) hu

end FourCycles.Quarter
