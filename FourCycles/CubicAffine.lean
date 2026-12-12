module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import FourCycles.CubicBoundary

@[expose] public section

/-!
# The affine boundary of §4.1

The coordinates are `u = (1 + z) / (1 - z)`, `w = (1 + v) / (1 - v)`
and `f = exp (t/2) / u`. The positivity tests of Lemma 4.1 are rational
identities and inequalities over real numbers. The checks use the shifted
positive coordinates inside Lean.
-/

noncomputable section

namespace FourCycles.Cubic.Affine

open Quarter (z)

def D (u f : ℝ) := (f ^ 2 * u - 1) / (f * (u + 1))

def b₁ (u f : ℝ) := (f + u) / (f * (u + 1))

def T₀ (u f : ℝ) := 2 * (f - 1) * (u - 1) * (f * u + 1) / (f * u)

def T₁ (u f : ℝ) := 2 * (f - 1) * (u - 1) * (f * u ^ 2 + f * u + u ^ 2 + 1) /
  (f * u * (u + 1))

def bNum (u w f : ℝ) := f ^ 2 * (u + w - u * w) + (u + w - 1) * w ^ 2

def cNum (u w f : ℝ) :=
  let x := u * w
  let y := u + w
  let a := u ^ 2 + x + w ^ 2
  let b := y * (u ^ 2 + w ^ 2)
  f ^ 4 * (-x ^ 3 + y * x ^ 2 + a * x - b) + (b - a - y + 1) * w ^ 4

/-- In these coordinates both divided differences have removable singularities. -/
def dB (u w f : ℝ) := (u + 1) * (w + 1) * bNum u w f / (2 * f * u * w ^ 2)

def dC (u w f : ℝ) := 3 * (u + 1) * (w + 1) * cNum u w f /
  (2 * f ^ 2 * u ^ 2 * w ^ 4)

def H (u w f : ℝ) := Quarter.J u f / 2 + z w * dB u w f

def L (u w f : ℝ) :=
  z u * z w * (dC u w f - Quarter.J u f * dB u w f) +
    T₁ u f * H u w f - 3 * (f - 1) * (u - 1) ^ 3 / (f * u)

private def lNum (u w f : ℝ) :=
  let j := f ^ 2 * (2 * u - 1) + u - 2
  (u - 1) * (w - 1) * (3 * cNum u w f - (u + 1) * j * w ^ 2 * bNum u w f) +
    2 * (f - 1) * (u - 1) * (f * u ^ 2 + f * u + u ^ 2 + 1) * w ^ 2 *
      (j * w ^ 2 + (w - 1) * bNum u w f) -
    6 * (f - 1) * (u - 1) ^ 3 * f * u * w ^ 4

private theorem lNum_eq {u w f : ℝ} (hu : 1 < u) (hw : 1 < w) (hf : 1 < f) :
    lNum u w f = 2 * f ^ 2 * u ^ 2 * w ^ 4 * L u w f := by
  unfold L H dB dC Quarter.J z T₁ lNum
  dsimp only
  field_simp
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
/-- The first positive polynomial in Lemma 4.1. -/
theorem L_pos {u w f : ℝ} (hu : 1 < u) (hw : 1 < w) (hf : 1 < f) :
    0 < L u w f := by
  have hs : 0 < 2 * f ^ 2 * u ^ 2 * w ^ 4 := by positivity
  apply (mul_pos_iff_of_pos_left hs).mp
  rw [← lNum_eq hu hw hf]
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 < x ∧ u = 1 + x := ⟨u - 1, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 < y ∧ w = 1 + y := ⟨w - 1, by linarith, by ring⟩
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ f = 1 + a := ⟨f - 1, by linarith, by ring⟩
  unfold lNum cNum bNum
  dsimp only
  ring_nf
  positivity

set_option maxHeartbeats 1200000 in
/-- Positivity of the coefficient of P in (4.4) even at T₀, and of H. -/
theorem auxiliary_pos {u w f : ℝ} (hu : 1 < u) (hw : 1 < w) (hf : 1 < f) :
    0 < dB u w f + T₀ u f / (2 * z u * z w) ∧ 0 < H u w f := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 < x ∧ u = 1 + x := ⟨u - 1, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 < y ∧ w = 1 + y := ⟨w - 1, by linarith, by ring⟩
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ f = 1 + a := ⟨f - 1, by linarith, by ring⟩
  unfold H dB bNum Quarter.J T₀ z
  simp only [add_sub_cancel_left]
  constructor <;> field_simp <;> ring_nf <;> positivity

/-- Normalized first variation and the denominator bound at trigonometric
parameter b. -/
def Ta (u f b : ℝ) := 8 * z u * (D u f - z u * b) / (1 - z u ^ 2)

def W₀ (u f b : ℝ) :=
  z u * b * (1 - z u ^ 2) * ((f * u + (f * u)⁻¹) / 2 + b) -
    (1 + z u ^ 2) * (b * D u f - z u)

def N (u f b : ℝ) :=
  (1 - z u ^ 2) ^ 2 * (dB u u f + Ta u f b / (2 * z u ^ 2)) * (b * D u f - z u) -
    8 * (b - b₁ u f) * W₀ u f b

private def nNum (u f j : ℝ) :=
  let r := u + 1
  let s := u - 1
  let a := r * (1 + j)
  let x := f + u + f * r * j
  let d := f ^ 2 * u - 1
  let y := x * d - s * a * f ^ 2
  let p := s * a * (f ^ 2 * (2 - u) + u * (2 * u - 1)) + 2 * u * (a * d - s * x)
  let w := s * x * (a * (f ^ 2 * u ^ 2 + 1) + 2 * u * x) - (u ^ 2 + 1) * y * a
  8 * (a * p * y - 2 * j * u * (f - 1) * w * s)

theorem z_identity {u : ℝ} (hu : 1 < u) :
    1 - z u ^ 2 = 4 * u / (u + 1) ^ 2 := by
  unfold z
  field_simp
  ring

set_option maxHeartbeats 2500000 in
private theorem nNum_eq {u f j : ℝ} (hu : 1 < u) (hf : 1 < f) (hj : 0 < j) :
    nNum u f j = f ^ 3 * (u - 1) * (u + 1) ^ 6 * (1 + j) ^ 3 *
      N u f ((b₁ u f + j) / (1 + j)) := by
  have hs : 0 < u - 1 := by linarith
  unfold N W₀ Ta
  rw [z_identity hu]
  unfold z dB bNum D b₁ nNum
  dsimp only
  field_simp
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The second positive polynomial in Lemma 4.1. -/
theorem N_pos {u f b : ℝ} (hu : 1 < u) (hf : 1 < f) (hb : b₁ u f < b) (hb' : b < 1) :
    0 < N u f b := by
  obtain ⟨j, hj, he⟩ : ∃ j : ℝ, 0 < j ∧ b = (b₁ u f + j) / (1 + j) := by
    let j := (b - b₁ u f) / (1 - b)
    have hj : 0 < j := div_pos (sub_pos.mpr hb) (sub_pos.mpr hb')
    refine ⟨j, hj, (eq_div_iff (by positivity)).mpr ?_⟩
    have hh : j * (1 - b) = b - b₁ u f := div_mul_cancel₀ _ (sub_pos.mpr hb').ne'
    linarith only [hh]
  have h : 0 < f ^ 3 * (u - 1) * (u + 1) ^ 6 * (1 + j) ^ 3 := by positivity
  apply (mul_pos_iff_of_pos_left h).mp
  rw [he, ← nNum_eq hu hf hj]
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 < x ∧ u = 1 + x := ⟨u - 1, by linarith, by ring⟩
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ f = 1 + a := ⟨f - 1, by linarith, by ring⟩
  unfold nNum
  dsimp only
  ring_nf
  positivity

private theorem coordinate_response {t e x : ℝ} (hx : 1 < x) (heq : Real.exp (t / 2) = e) :
    Response.B t (z x) = (x - 1) * (e / x ^ 2 + x / e) ∧
    Response.C t (z x) = 3 * (x - 1) ^ 2 * (x + 1) * (e ^ 2 / x ^ 4 + x / e ^ 2) := by
  have he : 0 < e := heq ▸ Real.exp_pos _
  have he2 : Real.exp t = e ^ 2 := by
    rw [show t = t / 2 + t / 2 by ring, Real.exp_add, heq, pow_two]
  have hp : 1 + z x = 2 * x / (x + 1) := by unfold z; field_simp; ring
  have hm : 1 - z x = 2 / (x + 1) := by unfold z; field_simp; ring
  unfold Response.B Response.C
  rw [neg_div, Real.exp_neg, Real.exp_neg, heq, he2, hp, hm]
  unfold z
  constructor
  · field_simp
  · field_simp
    ring

set_option maxHeartbeats 900000 in
/-- Divided differences in the rational tests agree with the actual ones,
including the limit on the diagonal. -/
theorem divided_differences {t u w f : ℝ} (hu : 1 < u) (hw : 1 < w) (hf : 1 < f)
    (he : Real.exp (t / 2) = f * u) :
    dd (Response.B t) (z w) (z u) = dB u w f ∧
    dd (Response.C t) (z w) (z u) = dC u w f := by
  by_cases h : z w = z u
  · have hwu : w = u := by
      unfold z at h
      field_simp at h
      linarith only [h]
    subst w
    rw [dd, dd, ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨hB, hC, _⟩ := Quarter.transport_coefficients hu hf he
    have hz : z u ≠ 0 := (Quarter.z_pos hu).ne'
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero 2 hz)
      rw [hB]
      unfold Quarter.A z dB bNum
      field_simp
      ring
    · apply mul_left_cancel₀ (pow_ne_zero 2 hz)
      rw [hC]
      unfold Quarter.F z dC cNum
      dsimp only
      field_simp
      ring
  · obtain ⟨hB, hC⟩ := coordinate_response hu he
    obtain ⟨hB', hC'⟩ := coordinate_response hw he
    constructor
    · apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
      rw [dd_mul, hB, hB']
      unfold z dB bNum
      field_simp
      ring
    · apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
      rw [dd_mul, hC, hC']
      unfold z dC cNum
      dsimp only
      field_simp
      ring

theorem lower_bounds {u f : ℝ} (hu : 1 < u) (hf : 1 < f) :
    T₁ u f - T₀ u f = 2 * (f - 1) * (u - 1) ^ 2 / (f * (u + 1)) ∧
      -(3 * (u ^ 2 - 1) / u) < T₀ u f / z u - Quarter.J u f := by
  have hx : 0 < u - 1 := sub_pos.mpr hu
  constructor
  · unfold T₁ T₀
    field_simp
    ring
  · have he : T₀ u f / z u - Quarter.J u f + 3 * (u ^ 2 - 1) / u =
        (u + 1) * (f - 1) * (f + u) / (f * u) := by
      unfold T₀ z Quarter.J
      field_simp
      ring
    have h : 0 < (u + 1) * (f - 1) * (f + u) / (f * u) := by positivity
    rw [← he] at h
    linarith

private theorem affine_algebra {v z T G P j b c τ : ℝ}
    (hz : 0 < z) (hv : 0 < v) (hg : G = T * (T / (2 * z) - j))
    (hp : τ / z - j < P) (hc : 0 < b + T / (2 * z * v)) :
    z * v * (c - j * b) + τ * (j / 2 + v * b) + (τ - T) * (T / z - j) / 2 <
      z * v * (c - G / (z * v) + P * (b + T / (2 * z * v))) := by
  have hi : 0 < z * v * (P - (τ / z - j)) * (b + T / (2 * z * v)) :=
    mul_pos (mul_pos (mul_pos hz hv) (sub_pos.mpr hp)) hc
  apply sub_pos.mp
  convert! hi using 1
  rw [hg]
  field_simp
  ring

/-- The strict sign of (4.4) follows from the two scalar bounds on T and P.
There is no assumption on the relative order of v and z. -/
theorem bracket_pos_of_bounds {t u w f T G P : ℝ} (hu : 1 < u) (hw : 1 < w) (hf : 1 < f)
    (he : Real.exp (t / 2) = f * u) (hT : T₀ u f ≤ T)
    (hG : G = T * (T / (2 * z u) - J t (z u)))
    (hP : max T (T₁ u f) / z u - J t (z u) < P) :
    0 < bracket t (z w) (z u) T G P := by
  have hz := Quarter.z_pos hu
  have hv := Quarter.z_pos hw
  have hj : J t (z u) = Quarter.J u f := (Quarter.transport_coefficients hu hf he).2.2
  obtain ⟨hb, hc⟩ := divided_differences hu hw hf he
  obtain ⟨hp0, hH⟩ := auxiliary_pos hu hw hf
  have hp : 0 < dB u w f + T / (2 * z u * z w) := by
    exact hp0.trans_le (add_le_add_right (div_le_div_of_nonneg_right hT (by positivity)) _)
  rw [hj] at hP hG
  have h := affine_algebra (c := dC u w f) hz hv hG hP hp
  rw [bracket, hb, hc]
  apply (mul_pos_iff_of_pos_left (mul_pos hz hv)).mp
  apply lt_trans _ h
  let δ := 3 * (f - 1) * (u - 1) ^ 3 / (f * u)
  have hd : 0 < δ := by unfold δ; positivity
  have hL : 0 < z u * z w * (dC u w f - Quarter.J u f * dB u w f) +
      T₁ u f * H u w f - δ := L_pos hu hw hf
  rcases le_total (T₁ u f) T with ht | ht
  · rw [max_eq_left ht, sub_self, zero_mul, zero_div, add_zero]
    change 0 < _ + T * H u w f
    linarith only [hL, mul_le_mul_of_nonneg_right ht hH.le, hd]
  · rw [max_eq_right ht]
    change 0 < _ + T₁ u f * H u w f + (T₁ u f - T) * (T / z u - Quarter.J u f) / 2
    obtain ⟨heq, hq⟩ := lower_bounds hu hf
    have hn : 0 < u ^ 2 - 1 := by nlinarith only [hu]
    let a := 3 * (u ^ 2 - 1) / u
    have ha : 0 < a := by unfold a; positivity
    have hδ : (T₁ u f - T₀ u f) * a = 2 * δ := by
      rw [heq]
      unfold a δ
      field_simp
      ring
    have hx : -a ≤ T / z u - Quarter.J u f := by
      unfold a
      linarith only [hq, div_le_div_of_nonneg_right hT hz.le]
    linarith only [hL, hδ, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_right hT ha.le]

theorem threshold_data {u f : ℝ} (hu : 1 < u) (hf : 1 < f) :
    0 < b₁ u f ∧ b₁ u f < 1 ∧ z u < b₁ u f * D u f ∧
      T₀ u f = Ta u f 1 ∧ T₁ u f = Ta u f (b₁ u f) := by
  have hx := sub_pos.mpr hu
  have hy := sub_pos.mpr hf
  have hs : 0 < z u := Quarter.z_pos hu
  refine ⟨by unfold b₁; positivity, ?_, ?_, ?_, ?_⟩
  · unfold b₁
    apply (div_lt_one (by positivity)).mpr
    nlinarith only [hu, hf]
  · have ha : 1 / f < b₁ u f := by
      unfold b₁
      field_simp
      linarith only [hf]
    have hd : z u * f < D u f := by
      unfold z D
      field_simp
      nlinarith only [hf]
    have hd' : 0 < D u f := lt_trans (by positivity) hd
    calc
      _ < D u f / f := (lt_div_iff₀ (by positivity)).mpr hd
      _ = (1 / f) * D u f := by ring
      _ < _ := mul_lt_mul_of_pos_right ha hd'
  · unfold Ta T₀
    rw [z_identity hu]
    unfold z D
    field_simp
    ring
  · unfold Ta T₁
    rw [z_identity hu]
    unfold z D b₁
    field_simp
    ring

theorem Ta_anti {u f : ℝ} (hu : 1 < u) : StrictAnti (Ta u f) := by
  intro x y hxy
  have hz := Quarter.z_pos hu
  unfold Ta
  rw [z_identity hu]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left hxy hz) _) (by positivity))
    (by positivity)

/-- Upper estimate for the magnitude of the T derivative in the short
trigonometric interval where `T < T₁`. -/
def slopeBound (u f b : ℝ) : ℝ :=
  8 * (D u f - z u * b) * W₀ u f b / ((1 - z u ^ 2) ^ 2 * (b * D u f - z u))

theorem derivative_gain {u f b a : ℝ}
    (hu : 1 < u) (hf : 1 < f) (hb : b₁ u f < b) (hb' : b < 1)
    (ha : 0 < a) (he : a ≤ slopeBound u f b) :
    (T₁ u f - Ta u f b) / z u <
      Ta u f b * (dB u u f + Ta u f b / (2 * z u ^ 2)) / a := by
  obtain ⟨hb0, hb1, hd, ht0, ht1⟩ := threshold_data hu hf
  have hz := Quarter.z_pos hu
  have hd0 : 0 < D u f := by nlinarith only [hz, hb0, hd]
  have h1 : 0 < b * D u f - z u :=
    sub_pos.mpr (hd.trans (mul_lt_mul_of_pos_right hb hd0))
  have h2 : 0 < 1 - z u ^ 2 := by rw [z_identity hu]; positivity
  have h3 : 0 < D u f - z u * b := by
    linarith only [hd, mul_lt_mul_of_pos_right hb1 hd0, mul_lt_mul_of_pos_left hb' hz]
  let A := dB u u f + Ta u f b / (2 * z u ^ 2)
  have hA : 8 * (b - b₁ u f) * W₀ u f b <
      (1 - z u ^ 2) ^ 2 * A * (b * D u f - z u) := sub_pos.mp (N_pos hu hf hb hb')
  have hdif : (T₁ u f - Ta u f b) / z u =
      8 * z u * (b - b₁ u f) / (1 - z u ^ 2) := by
    rw [ht1]
    unfold Ta
    field_simp
    ring
  have hq : (b - b₁ u f) * a < (D u f - z u * b) * A := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hb.le))
    unfold slopeBound
    rw [← mul_div_assoc, div_lt_iff₀ (mul_pos (pow_pos h2 2) h1)]
    linarith only [mul_lt_mul_of_pos_left hA h3]
  rw [hdif, lt_div_iff₀ ha]
  change _ < Ta u f b * A
  unfold Ta
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right h2]
  linarith only [mul_lt_mul_of_pos_left hq hz]

/-- Lemma 4.1 from the affine formulae and the derivative estimate. Here
`a` is minus the first-variation derivative with respect to asymmetry. -/
theorem bracket_pos {t u w f b a G P : ℝ} (hu : 1 < u) (hw : 1 < w) (hf : 1 < f)
    (he : Real.exp (t / 2) = f * u) (hb : b < 1) (ha : 0 < a)
    (hs : b₁ u f < b → a ≤ slopeBound u f b)
    (hG : G = Ta u f b * (Ta u f b / (2 * z u) - J t (z u)))
    (hP : P = Ta u f b / z u - J t (z u) +
      Ta u f b * (dB u u f + Ta u f b / (2 * z u ^ 2)) / a) :
    0 < bracket t (z w) (z u) (Ta u f b) G P := by
  obtain ⟨_, _, _, he0, he1⟩ := threshold_data hu hf
  have hT : T₀ u f < Ta u f b := he0 ▸ (Ta_anti hu hb)
  have ht : 0 < Ta u f b := lt_trans (by unfold T₀; positivity) hT
  have hz := Quarter.z_pos hu
  have hA : 0 < dB u u f + Ta u f b / (2 * z u ^ 2) := by
    rw [pow_two, ← mul_assoc]
    exact (auxiliary_pos hu hu hf).1.trans_le
      (add_le_add_right (div_le_div_of_nonneg_right hT.le (by positivity)) _)
  apply bracket_pos_of_bounds hu hw hf he hT.le hG
  rw [hP]
  rcases le_or_gt b (b₁ u f) with hx | hx
  · have hy : T₁ u f ≤ Ta u f b := by rw [he1]; exact (Ta_anti hu).antitone hx
    rw [max_eq_left hy]
    exact lt_add_of_pos_right _ (div_pos (mul_pos ht hA) ha)
  · have hy : Ta u f b ≤ T₁ u f := by rw [he1]; exact (Ta_anti hu hx).le
    rw [max_eq_right hy]
    have h := derivative_gain hu hf hx hb ha (hs hx)
    rw [sub_div] at h
    linarith only [h]

/-- The trigonometric derivative estimate is algebraic after differentiating
`d = x sin ξ / ξ` and `b = -cos ξ`. -/
private theorem trig_inequality {Z b d B D' q s h : ℝ}
    (hZ : 0 < Z) (hb : 0 < b) (hs : 0 < s) (hh : 0 < h)
    (htri : s ^ 2 + b ^ 2 = 1) (hD : D' = -q * (b + h)) (hneg : D' < 0)
    (hB : B * d = q * s ^ 2) :
    Z * B * d * b ≤ -D' * Z * (1 - b ^ 2) := by
  have hq : 0 < q := by
    by_contra! hn
    rw [hD] at hneg
    exact hneg.not_ge (mul_nonneg (neg_nonneg.mpr hn) (add_pos hb hh).le)
  have he : 1 - b ^ 2 = s ^ 2 := by linarith only [htri]
  rw [he, hD]
  have hpos : 0 < Z * q * s ^ 2 * h := by positivity
  linarith only [hpos, congrArg (fun y : ℝ => Z * b * y) hB]

/-- The estimate used on the part with `b > b₁`. The symbols `s,h,q` mean
`sin ξ`, `sin ξ/ξ`, and `x ξ'/ξ` at fixed elapsed time. -/
theorem slope_le {u f b a d B D' q s h : ℝ} (hu : 1 < u) (hf : 1 < f)
    (hb : b₁ u f < b) (hb' : b < 1) (ha : 0 < a) (hs : 0 < s) (hh : 0 < h)
    (hd : d = D u f - z u * b)
    (htri : s ^ 2 + b ^ 2 = 1) (hD : D' = -q * (b + h)) (hB : B * d = q * s ^ 2)
    (hrel : D' + z u * B = -((f * u + (f * u)⁻¹) / 2 + b))
    (hvar : a * (1 - z u ^ 2) ^ 2 =
      -8 * (d * (1 + z u ^ 2) + z u * (1 - z u ^ 2) * D')) :
    a ≤ slopeBound u f b := by
  obtain ⟨hb0, hb1, hh0, _, _⟩ := threshold_data hu hf
  have hz := Quarter.z_pos hu
  have hd0 : 0 < D u f := by nlinarith only [hz, hb0, hh0]
  have h1 : 0 < b * D u f - z u :=
    sub_pos.mpr (hh0.trans (mul_lt_mul_of_pos_right hb hd0))
  have h2 : 0 < 1 - z u ^ 2 := by rw [z_identity hu]; positivity
  have hd' : 0 < d := by
    linarith only [hd, hh0, mul_lt_mul_of_pos_right hb1 hd0, mul_lt_mul_of_pos_left hb' hz]
  have hneg : D' < 0 := by
    by_contra! hn
    have hv : 0 ≤ z u * (1 - z u ^ 2) * D' := by positivity
    have hp : 0 < d * (1 + z u ^ 2) := by positivity
    linarith only [hv, hp, hvar, mul_pos ha (pow_pos h2 2)]
  have hh1 := trig_inequality hz (hb0.trans hb) hs hh htri hD hneg hB
  have hk : -D' * (b * D u f - z u) ≤ ((f * u + (f * u)⁻¹) / 2 + b) * d * b := by
    linarith only [hh1, congrArg (fun y : ℝ => y * b * D') hd,
      congrArg (fun y : ℝ => y * b * d) hrel]
  unfold slopeBound W₀
  rw [← hd, le_div_iff₀ (mul_pos (pow_pos h2 2) h1)]
  linarith only [mul_le_mul_of_nonneg_left hk (mul_pos hz h2).le,
    congrArg (fun y : ℝ => y * (b * D u f - z u)) hvar]

open Filter
open scoped Topology

/-- At a fixed duration `t` the affine coefficient `b` parametrizes the
affine graph. On the trigonometric branch it is minus the cosine of ξ. -/
def distance (t : ℝ) (b : ℝ → ℝ) (v : ℝ) :=
  Real.sinh (t / 2) - v * (Real.cosh (t / 2) + b v)

def first (t : ℝ) (b : ℝ → ℝ) (v : ℝ) :=
  8 * v * distance t b v / (1 - v ^ 2)

def second (t : ℝ) (b : ℝ → ℝ) (v : ℝ) :=
  first t b v * (first t b v / (2 * v) - J t v)

theorem distance_eq {t u f : ℝ} {b : ℝ → ℝ} (hu : 1 < u) (hf : 1 < f)
    (he : Real.exp (t / 2) = f * u) :
    distance t b (z u) = D u f - z u * b (z u) := by
  unfold distance
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, he]
  generalize b (z u) = a
  unfold D z
  field_simp
  ring

theorem first_eq {t u f : ℝ} {b : ℝ → ℝ} (hu : 1 < u) (hf : 1 < f)
    (he : Real.exp (t / 2) = f * u) :
    first t b (z u) = Ta u f (b (z u)) := by
  rw [first, Ta, distance_eq hu hf he]

theorem distance_deriv {t v : ℝ} {b : ℝ → ℝ} (hb : DifferentiableAt ℝ b v) :
    HasDerivAt (distance t b) (-(Real.cosh (t / 2) + b v) - v * deriv b v) v := by
  apply (((hasDerivAt_id' v).mul (hb.hasDerivAt.const_add (Real.cosh (t / 2)))).const_sub
    (Real.sinh (t / 2))).congr_deriv
  ring

theorem first_deriv {t v : ℝ} {b : ℝ → ℝ} (hv : 0 < v) (hv' : v < 1)
    (hb : DifferentiableAt ℝ b v) :
    HasDerivAt (first t b) (8 * (distance t b v * (1 + v ^ 2) +
      v * (1 - v ^ 2) * deriv (distance t b) v) / (1 - v ^ 2) ^ 2) v := by
  have h := hasDerivAt_id' v
  have hne : 1 - v ^ 2 ≠ 0 := by nlinarith only [hv, hv']
  have hd := (distance_deriv (t := t) hb).differentiableAt.hasDerivAt
  apply (((h.const_mul 8).mul hd).div ((h.pow 2).const_sub 1) hne).congr_deriv
  dsimp
  ring

theorem second_ratio {t v : ℝ} {b : ℝ → ℝ} (hv : 0 < v) (hv' : v < 1)
    (hb : DifferentiableAt ℝ b v) (hneg : deriv (first t b) v < 0) :
    deriv (second t b) v / deriv (first t b) v =
      first t b v / v - J t v + first t b v *
        (deriv (Response.B t) v + first t b v / (2 * v ^ 2)) / (-deriv (first t b) v) := by
  have hT := (first_deriv (t := t) hv hv' hb).differentiableAt.hasDerivAt
  have hB := (Quarter.B_deriv t hv hv').differentiableAt.hasDerivAt
  have hJ : HasDerivAt (J t) (deriv (Response.B t) v) v :=
    hB.add_const (2 * (Real.exp (t / 2) - (Real.exp (t / 2))⁻¹))
  have hq := hT.div ((hasDerivAt_id' v).const_mul 2) (by dsimp; positivity)
  have hg := hT.mul (hq.sub hJ)
  change HasDerivAt (second t b) _ v at hg
  rw [hg.deriv]
  dsimp
  field_simp [hneg.ne]
  ring

/-- Local trig parametrization. The only place it is needed is where the
threshold in Lemma 4.1 is exceeded. -/
def Trig (t : ℝ) (b : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ ξ : ℝ → ℝ, DifferentiableAt ℝ ξ v ∧ 0 < ξ v ∧ ξ v < Real.pi ∧
    (b =ᶠ[𝓝 v] fun y => -Real.cos (ξ y)) ∧
    (distance t b =ᶠ[𝓝 v] fun y => t / 2 * Real.sin (ξ y) / ξ y)

theorem slope_le_of_trig {t u f : ℝ} {b : ℝ → ℝ} (hu : 1 < u) (hf : 1 < f)
    (he : Real.exp (t / 2) = f * u) (hb : b₁ u f < b (z u)) (hb' : b (z u) < 1)
    (ha : deriv (first t b) (z u) < 0) (htrig : Trig t b (z u)) :
    -deriv (first t b) (z u) ≤ slopeBound u f (b (z u)) := by
  obtain ⟨ξ, hξ, hξ0, hξπ, hcos, hsin⟩ := htrig
  have hs := Real.sin_pos_of_pos_of_lt_pi hξ0 hξπ
  have hB := (hξ.hasDerivAt.cos.neg).congr_of_eventuallyEq hcos
  have hD := ((hξ.hasDerivAt.sin.const_mul (t / 2)).div hξ.hasDerivAt hξ0.ne').congr_of_eventuallyEq hsin
  have hv := Quarter.z_pos hu
  have hv' : z u < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  apply slope_le (B := deriv b (z u)) (D' := deriv (distance t b) (z u))
    (q := t / 2 * deriv ξ (z u) / ξ (z u)) hu hf hb hb' (neg_pos.mpr ha)
    hs (div_pos hs hξ0) (distance_eq (b := b) hu hf he)
  · rw [hcos.eq_of_nhds, neg_sq]
    exact Real.sin_sq_add_cos_sq _
  · rw [hD.deriv, hcos.eq_of_nhds]
    field_simp
    ring
  · rw [hB.deriv, hsin.eq_of_nhds]
    ring
  · rw [(distance_deriv hB.differentiableAt).deriv, Real.cosh_eq, Real.exp_neg, he]
    ring
  · have hn : 1 - z u ^ 2 ≠ 0 := by rw [z_identity hu]; positivity
    rw [(first_deriv hv hv' hB.differentiableAt).deriv]
    field_simp

/-- Lemma 4.1 on the affine data graph. Its strict decrease and regularity,
the range of b, and the local trigonometric representation on the indicated
part are the inputs from §3. -/
theorem graph_bracket_pos {t u w f : ℝ} {b : ℝ → ℝ}
    (hu : 1 < u) (hw : 1 < w) (hf : 1 < f) (he : Real.exp (t / 2) = f * u)
    (hd : DifferentiableAt ℝ b (z u)) (hb : b (z u) < 1)
    (ha : deriv (first t b) (z u) < 0) (ht : b₁ u f < b (z u) → Trig t b (z u)) :
    0 < bracket t (z w) (z u) (first t b (z u)) (second t b (z u))
      (deriv (second t b) (z u) / deriv (first t b) (z u)) := by
  have hv := Quarter.z_pos hu
  have hv' : z u < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have heq := first_eq (b := b) hu hf he
  rw [heq]
  apply bracket_pos hu hw hf he hb (neg_pos.mpr ha)
    (fun h => slope_le_of_trig hu hf he h hb ha (ht h))
  · rw [second, heq]
  · have hdd := (divided_differences hu hu hf he).1
    simp only [dd, ↓reduceIte] at hdd
    rw [second_ratio hv hv' hd ha, heq, hdd]

/-- The reciprocal change of coordinates is defined on all positive
asymmetries less than one. -/
def ratio (v : ℝ) := (1 + v) / (1 - v)

theorem ratio_bounds {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    1 < ratio v ∧ z (ratio v) = v := by
  have h : 0 < 1 - v := by linarith
  have hr : 1 < ratio v := (lt_div_iff₀ h).mpr (by linarith)
  refine ⟨hr, ?_⟩
  unfold z
  apply (div_eq_iff (by positivity)).mpr
  unfold ratio
  field_simp
  ring

/-- Theorem 4.8 at the affine edge. -/
theorem affine_boundary {M : ℝ → ℝ} {E : ℝ} {a : Arc M E} {K : ℝ → ℝ → ℝ → ℝ}
    {t u f P d : ℝ} {b : ℝ → ℝ} (ht : t ∈ Set.Ioo 0 (a.τ E))
    (hu : 1 < u) (hf : 1 < f) (he : Real.exp (t / 2) = f * u)
    (hd : DifferentiableAt ℝ b (z u)) (hb : b (z u) < 1)
    (ha : deriv (first t b) (z u) < 0) (htrig : b₁ u f < b (z u) → Trig t b (z u))
    (hv : a.z t ≤ z u)
    (hfit : HasDerivAt (a.fitted K) (d + P * (a.T t / (2 * a.z t) - Response.B t (a.z t))) t)
    (hedge : a.fitted K t / z u + Response.C t (z u) =
      d + P * (a.T t / (2 * z u) - Response.B t (z u)))
    (hT : a.T t = first t b (z u)) (hG : a.fitted K t = second t b (z u))
    (hP : P = deriv (second t b) (z u) / deriv (first t b) (z u)) :
    DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ a.residual K t := by
  have hz1 : z u < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨hw, hew⟩ := ratio_bounds (a.z_pos t ⟨ht.1, ht.2.le⟩) (hv.trans_lt hz1)
  apply Arc.boundary ht hv hfit hedge.le
  rw [hT, hG, hP, ← hew]
  exact (graph_bracket_pos hu hw hf he hd hb ha htrig).le

end FourCycles.Cubic.Affine
