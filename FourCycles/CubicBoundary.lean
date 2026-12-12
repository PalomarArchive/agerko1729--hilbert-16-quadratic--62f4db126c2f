module

public import FourCycles.Cubic
public import FourCycles.Quarter
public import FourCycles.QuarterBounds

@[expose] public section

/-!
# The pole boundary of the ordinary cubic comparison

The divided differences in Lemma 4.2 include their continuous derivative
values on the diagonal. We prove the lemma from bounds on the derivatives
of the response coefficients and apply it to the branch inequality of §4.3.
-/

noncomputable section

open Set

namespace FourCycles.Cubic

/-- Section asymmetry at the distinguished affine slope 2/9. -/
def zStar (t : ℝ) := Real.tanh (t / 6)

/-- Normalized first variation at that slope. -/
def TStar (t : ℝ) := 24 * zStar t ^ 2 * Real.exp (t / 2) / (1 + zStar t) ^ 3

def J (t z : ℝ) := Response.B t z + 2 * (Real.exp (t / 2) - (Real.exp (t / 2))⁻¹)

/-- Divided difference with its diagonal value. -/
def dd (f : ℝ → ℝ) (v z : ℝ) : ℝ :=
  if v = z then deriv f z else (f z - f v) / (z - v)

def bracket (t v z T G P : ℝ) : ℝ :=
  dd (Response.C t) v z - G / (z * v) +
    P * (dd (Response.B t) v z + T / (2 * z * v))

theorem dd_mul (f : ℝ → ℝ) (v z : ℝ) :
    dd f v z * (z - v) = f z - f v := by
  unfold dd
  split_ifs with h
  · subst z; simp
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))

theorem dd_eq_deriv {f : ℝ → ℝ} {v z : ℝ} (hvz : v ≤ z)
    (hf : ∀ u ∈ Icc v z, DifferentiableAt ℝ f u) :
    ∃ u ∈ Icc v z, dd f v z = deriv f u := by
  rcases hvz.eq_or_lt with rfl | hl
  · exact ⟨v, ⟨le_rfl, le_rfl⟩, ite_eq_left rfl⟩
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope f hl
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt)
  exact ⟨u, ⟨hu.1.le, hu.2.le⟩, by rw [dd, ite_eq_right hl.ne, he]⟩

theorem zStar_exp (t : ℝ) :
    zStar t = (Real.exp (t / 3) - 1) / (Real.exp (t / 3) + 1) := by
  rw [zStar, Real.tanh_eq, Real.exp_neg, show t / 3 = t / 6 + t / 6 by ring, Real.exp_add]
  have h := Real.exp_pos (t / 6)
  field_simp

theorem zStar_lt_one (t : ℝ) : zStar t < 1 := by
  rw [zStar_exp]
  exact (div_lt_one (by positivity)).mpr (by linarith)

private theorem exp_half_sq (t : ℝ) : Real.exp (t / 2) ^ 2 = Real.exp t := by
  rw [pow_two, ← Real.exp_add, add_halves]

/-- Two lower bounds on the derivatives, valid up to the diagonal. -/
theorem B_lower (t : ℝ) {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    -Real.exp (t / 2) / 2 < deriv (Response.B t) w ∧
      (w ≤ 1 / 3 → 0 < deriv (Response.B t) w) := by
  rw [(Quarter.B_deriv t hw hw').deriv]
  have he := Real.exp_pos (t / 2)
  have hm : 0 < 1 - w := by linarith
  have hp : 0 < Real.exp (-t / 2) * (1 + 3 * w) / (1 - w) ^ 3 := by positivity
  constructor
  · have hpoly : 0 ≤ 4 * (1 - 3 * w) + (1 + w) ^ 3 := by
      rw [show 4 * (1 - 3 * w) + (1 + w) ^ 3 =
         (w - 1) ^ 2 * (w + 5) by ring]
      positivity
    have h : -Real.exp (t / 2) / 4 ≤ Real.exp (t / 2) * (1 - 3 * w) / (1 + w) ^ 3 := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [mul_nonneg he.le hpoly]
    linarith
  · intro hw''
    have hn : 0 ≤ 1 - 3 * w := by linarith
    positivity

theorem C_lower (t : ℝ) {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    -3 * Real.exp (t / 2) ^ 2 / 2 < deriv (Response.C t) w ∧
      (w ≤ 1 / 3 → 0 < deriv (Response.C t) w) := by
  rw [(Quarter.C_deriv t hw hw').deriv, exp_half_sq]
  have he := Real.exp_pos t
  have hm : 0 < 1 - w := by linarith
  have hp : 0 < Real.exp (-t) * (w ^ 2 + 5 * w + 2) / (1 - w) ^ 5 := by positivity
  constructor
  · have hpoly : 0 ≤ 48 * w * (w ^ 2 - 5 * w + 2) + 3 * (1 + w) ^ 5 := by
      rw [show 48 * w * (w ^ 2 - 5 * w + 2) + 3 * (1 + w) ^ 5 =
         3 * (w - 1) ^ 2 * (w ^ 3 + 7 * w ^ 2 + 39 * w + 1) by ring]
      positivity
    have h : -3 * Real.exp t / 2 ≤
        24 * w * (Real.exp t * (w ^ 2 - 5 * w + 2) / (1 + w) ^ 5) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [mul_nonneg he.le hpoly]
    linarith only [h, mul_pos hw hp]
  · intro hw''
    have hn : 0 ≤ w ^ 2 - 5 * w + 2 := by nlinarith
    positivity

/-- The large-asymmetry part of Lemma 4.2. -/
theorem large_pole_bounds {t z : ℝ} (hz : 1 / 3 < z) (hzs : z < zStar t) :
    3 * z * Real.exp (t / 2) < TStar t ∧
      (3 + z) * Real.exp (t / 2) < 2 * J t z := by
  have hZ := zStar_lt_one t
  have hu : 1 / 3 < zStar t := hz.trans hzs
  have hu0 : 0 < zStar t := by linarith
  have hz0 : 0 < z := by linarith
  have hz1 : 0 < 1 - z := by linarith
  have hE := Real.exp_pos (t / 2)
  constructor
  · have hp : 0 < 8 * zStar t - (1 + zStar t) ^ 3 := by
      rw [show 8 * zStar t - (1 + zStar t) ^ 3 =
         (1 - zStar t) * (zStar t ^ 2 + 4 * zStar t - 1) by ring]
      exact mul_pos (by linarith) (by nlinarith)
    apply lt_trans (show 3 * z * Real.exp (t / 2) < 3 * zStar t * Real.exp (t / 2) by
      linarith only [mul_lt_mul_of_pos_right hzs hE])
    unfold TStar
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [mul_pos (mul_pos hu0 hE) hp]
  · have hX : 2 < Real.exp (t / 3) := by
      rw [zStar_exp, lt_div_iff₀ (by positivity)] at hu
      linarith
    have hEq : Real.exp (t / 2) ^ 2 = Real.exp (t / 3) ^ 3 := by
      rw [exp_half_sq, ← Real.exp_nat_mul]
      congr 1
      ring
    have hp : 4 < (1 - zStar t) * Real.exp (t / 2) ^ 2 := by
      rw [hEq, zStar_exp]
      generalize Real.exp (t / 3) = x at hX ⊢
      have h : 0 < x := by linarith
      have h2 : 4 < x ^ 2 := by nlinarith
      field_simp
      linarith only [mul_lt_mul_of_pos_left h2 h, hX]
    have hq : 4 < (1 - z) * Real.exp (t / 2) ^ 2 :=
      hp.trans (mul_lt_mul_of_pos_right (sub_lt_sub_left hzs 1) (pow_pos hE 2))
    have hB : 0 < Response.B t z := by unfold Response.B; positivity
    unfold J
    have hi : 4 * (Real.exp (t / 2))⁻¹ < (1 - z) * Real.exp (t / 2) := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hE]
      linarith only [hq]
    linarith only [hB, hi]

private theorem pole_algebra {v z T G P e j b c : ℝ}
    (hv : 0 < v) (hvz : v ≤ z) (hz : z < 1) (he : 0 < e) (ht : 0 < T)
    (hg : G ≤ T * (T / (2 * z) - j)) (hp : max 0 (2 * G / T + z * e) ≤ P)
    (hb : -e / 2 < b) (hc : -3 * e ^ 2 / 2 < c)
    (h : (0 < b ∧ 0 < c) ∨ (3 * z * e < T ∧ (3 + z) * e < 2 * j)) :
    0 < c - G / (z * v) + P * (b + T / (2 * z * v)) := by
  have hz0 := hv.trans_le hvz
  let p := max 0 (2 * G / T + z * e)
  have hp0 : 0 ≤ p := le_max_left _ _
  have hpp : p ≤ P := hp
  have hpT : 2 * G + z * e * T ≤ p * T := by
    have hx : 2 * G / T + z * e ≤ p := le_max_right _ _
    have hh := mul_le_mul_of_nonneg_right hx ht.le
    rwa [add_mul, div_mul_cancel₀ _ ht.ne'] at hh
  have goal' : 0 < 2 * z * v * c - 2 * G + P * (2 * z * v * b + T) := by
    have hh : 0 < 2 * z * v * b + T ∧
        0 < 2 * z * v * c - 2 * G + p * (2 * z * v * b + T) := by
      rcases h with ⟨hb0, hc0⟩ | ⟨hT, hj⟩
      · refine ⟨by positivity, ?_⟩
        have h1 : 0 ≤ p * (2 * z * v * b) := by positivity
        have h2 : 0 < 2 * z * v * c := by positivity
        have h3 : 0 < z * e * T := by positivity
        linarith only [hpT, h1, h2, h3]
      · have hb' : -z * v * e < 2 * z * v * b := by
          linarith only [mul_lt_mul_of_pos_left hb (mul_pos hz0 hv)]
        have hc' : -3 * z * v * e ^ 2 < 2 * z * v * c := by
          linarith only [mul_lt_mul_of_pos_left hc (mul_pos hz0 hv)]
        have hve : z * v * e < z * e := by
          linarith only [mul_lt_mul_of_pos_left (hvz.trans_lt hz) (mul_pos hz0 he)]
        refine ⟨by linarith only [hb', hve, hT, mul_pos hz0 he], ?_⟩
        have hgz : 2 * G * z ≤ T * (T - 2 * z * j) := by
          field_simp at hg
          linarith only [hg]
        have hpi : p < T / z - 3 * e := by
          apply max_lt
          · have hh : 3 * e < T / z := (lt_div_iff₀ hz0).mpr (by linarith only [hT])
            linarith
          · field_simp
            linarith only [hgz, mul_lt_mul_of_pos_left hj (mul_pos ht hz0)]
        have hh : z * (3 * e + p) < T := by
          have hh := (lt_div_iff₀ hz0).mp (show 3 * e + p < T / z by linarith)
          linarith only [hh]
        have hvp : v * (3 * e + p) < T :=
          (mul_le_mul_of_nonneg_right hvz (by positivity)).trans_lt hh
        linarith only [hpT, hc', mul_le_mul_of_nonneg_left hb'.le hp0,
          mul_lt_mul_of_pos_left hvp (mul_pos hz0 he)]
    linarith only [hh.2, mul_le_mul_of_nonneg_right hpp hh.1.le]
  field_simp
  linarith only [goal']

/-- Lemma 4.2, including equality of the two speed asymmetries. -/
theorem pole_bracket_pos {t v z T G P : ℝ} (hv : 0 < v) (hvz : v ≤ z)
    (hzs : z < zStar t) (hT : TStar t < T)
    (hG : G ≤ T * (T / (2 * z) - J t z))
    (hP : max 0 (2 * G / T + z * Real.exp (t / 2)) ≤ P) :
    0 < bracket t v z T G P := by
  have hz := hzs.trans (zStar_lt_one t)
  have hZ := (hv.trans_le hvz).trans hzs
  have ht : 0 < T := lt_trans (by unfold TStar; positivity) hT
  obtain ⟨a, ha, heqa⟩ := dd_eq_deriv hvz (fun u hu =>
    (Quarter.B_deriv t (hv.trans_le hu.1) (hu.2.trans_lt hz)).differentiableAt)
  obtain ⟨b, hb, heqb⟩ := dd_eq_deriv hvz (fun u hu =>
    (Quarter.C_deriv t (hv.trans_le hu.1) (hu.2.trans_lt hz)).differentiableAt)
  obtain ⟨hbl, hbp⟩ := B_lower t (hv.trans_le ha.1) (ha.2.trans_lt hz)
  obtain ⟨hcl, hcp⟩ := C_lower t (hv.trans_le hb.1) (hb.2.trans_lt hz)
  rw [bracket, heqa, heqb]
  apply pole_algebra hv hvz hz (Real.exp_pos _) ht hG hP hbl hcl
  rcases le_or_gt z (1 / 3) with hl | hl
  · exact Or.inl ⟨hbp (ha.2.trans hl), hcp (hb.2.trans hl)⟩
  · obtain ⟨h, hj⟩ := large_pole_bounds hl hzs
    exact Or.inr ⟨h.trans hT, hj⟩

/-- Formula (4.4) is the difference of the two boundary residuals,
including when the measured and edge asymmetries coincide. -/
theorem boundary_identity {t v z T G P : ℝ} (hv : v ≠ 0) (hz : z ≠ 0) :
    P * (T / (2 * v) - Response.B t v) - (G / v + Response.C t v) -
      (P * (T / (2 * z) - Response.B t z) - (G / z + Response.C t z)) =
        (z - v) * bracket t v z T G P := by
  unfold bracket
  have hB := dd_mul (Response.B t) v z
  have hC := dd_mul (Response.C t) v z
  field_simp
  linear_combination - 2 * v * z * P * hB - 2 * v * z * hC

variable {MI : ℝ → ℝ} {E : ℝ}

/-- Theorem 4.8 at an affine or pole edge. The inequality at the
boundary, where the fitted asymmetry is `z`, and the sign of (4.4) suffice. -/
theorem Arc.boundary {a : Arc MI E} {K : ℝ → ℝ → ℝ → ℝ} {t z P d : ℝ}
    (ht : t ∈ Ioo 0 (a.τ E)) (hvz : a.z t ≤ z)
    (hfit : HasDerivAt (a.fitted K) (d + P * (a.T t / (2 * a.z t) - Response.B t (a.z t))) t)
    (hedge : a.fitted K t / z + Response.C t z ≤ d + P * (a.T t / (2 * z) - Response.B t z))
    (hB : 0 ≤ bracket t (a.z t) z (a.T t) (a.fitted K t) P) :
    DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ a.residual K t := by
  refine ⟨hfit.differentiableAt, ?_⟩
  rw [Arc.residual, hfit.deriv]
  have hv := a.z_pos t ⟨ht.1, ht.2.le⟩
  have h := mul_nonneg (sub_nonneg.mpr hvz) hB
  rw [← boundary_identity hv.ne' (hv.trans_le hvz).ne'] at h
  linarith only [hedge, h]

/-- At a pole edge the estimates on the fit and its T derivative discharge
the bracket assumption of `Arc.boundary`. -/
theorem Arc.pole_boundary {a : Arc MI E} {K : ℝ → ℝ → ℝ → ℝ} {t z P d : ℝ}
    (ht : t ∈ Ioo 0 (a.τ E)) (hvz : a.z t ≤ z)
    (hfit : HasDerivAt (a.fitted K) (d + P * (a.T t / (2 * a.z t) - Response.B t (a.z t))) t)
    (hedge : a.fitted K t / z + Response.C t z ≤ d + P * (a.T t / (2 * z) - Response.B t z))
    (hzs : z < zStar t) (hT : TStar t < a.T t)
    (hG : a.fitted K t ≤ a.T t * (a.T t / (2 * z) - J t z))
    (hP : max 0 (2 * a.fitted K t / a.T t + z * Real.exp (t / 2)) ≤ P) :
    DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ a.residual K t :=
  Arc.boundary ht hvz hfit hedge
    (pole_bracket_pos (a.z_pos t ⟨ht.1, ht.2.le⟩) hvz hzs hT hG hP).le

/-- Pull back a surface in the three data coordinates. -/
def uncurrySurface (K : ℝ → ℝ → ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun x => K x.1 x.2.1 x.2.2

/-- On an open model branch the fixed and moving profiles agree in their
first variation rate. The residual equals the z derivative of the fit times
the difference of the asymmetry rates. -/
theorem Arc.model_residual {a : Arc MI E} {K : ℝ → ℝ → ℝ → ℝ} {zm Tm : ℝ → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ (uncurrySurface K) (t, a.z t, a.T t))
    (hz : DifferentiableAt ℝ a.z t) (hzm : DifferentiableAt ℝ zm t)
    (hT : HasDerivAt a.T (a.T t / (2 * a.z t) - Response.B t (a.z t)) t)
    (hTm : HasDerivAt Tm (Tm t / (2 * zm t) - Response.B t (zm t)) t)
    (hm : HasDerivAt (fun u => K u (zm u) (Tm u))
      (K t (zm t) (Tm t) / zm t + Response.C t (zm t)) t)
    (heqz : zm t = a.z t) (heqT : Tm t = a.T t) :
    DifferentiableAt ℝ (a.fitted K) t ∧ a.residual K t =
      Quarter.slope (uncurrySurface K) t (a.z t) (a.T t) * (deriv a.z t - deriv zm t) := by
  rw [heqz, heqT, ← hT.deriv] at hTm
  have h := Quarter.moving_derivative hd hz hT.differentiableAt hzm hTm heqz heqT
  change HasDerivAt (a.fitted K)
    (deriv (fun u => K u (zm u) (Tm u)) t + _) t at h
  rw [hm.deriv, heqz, heqT] at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [Arc.residual, h.deriv, Arc.fitted]
  ring

end FourCycles.Cubic
