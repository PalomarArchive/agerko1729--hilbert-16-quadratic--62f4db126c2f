module

public import FourCycles.CubicAffine

@[expose] public section

/-!
# The explicit cubic comparison edges of §§4.2–4.3

The pole edge (ordinary fit) and the zero-force edge (reflected fit)
can be tested directly. The corresponding open-surface matches are
handled by `Arc.model_residual`.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace FourCycles.Cubic

def poleG (t v T : ℝ) := T * (T / (6 * v) -
  2 * (Real.exp (t / 2) / (1 + v) - Real.exp (-t / 2) / (1 - v)))

def zeroT (t v : ℝ) := 12 * v *
  (Real.exp (t / 2) / (1 + v) ^ 2 - Real.exp (-t / 2) / (1 - v) ^ 2)

def zeroG (t v : ℝ) := -24 * v ^ 2 *
  (Real.exp t / (1 + v) ^ 4 - Real.exp (-t) / (1 - v) ^ 4)

def zeroGz (t v : ℝ) :=
  48 * v * ((1 + v) ^ 6 - (1 - v) ^ 6 * Real.exp t ^ 2) /
    (Real.exp t * (1 - v ^ 2) ^ 5)

private theorem exp_third_cube (t : ℝ) : Real.exp (t / 3) ^ 3 = Real.exp t := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem zStar_cube (t : ℝ) :
    (1 + zStar t) ^ 3 = (1 - zStar t) ^ 3 * Real.exp t := by
  rw [← exp_third_cube t, zStar_exp]
  have he := Real.exp_pos (t / 3)
  field_simp
  ring

private theorem star_minus (t : ℝ) (hstar : 0 < zStar t) :
    Real.exp (-t / 2) = Real.exp (t / 2) * (1 - zStar t) ^ 3 / (1 + zStar t) ^ 3 := by
  have hsq : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add, add_halves]
  rw [neg_div, Real.exp_neg]
  field_simp
  rw [hsq, zStar_cube]
  ring

private theorem ratio_order {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) (hw : w < 1) :
    (v / (1 - v)) ^ 2 ≤ (w / (1 - w)) ^ 2 ∧
      (v / (1 + v)) ^ 2 ≤ (w / (1 + w)) ^ 2 := by
  have hv' : 0 < 1 - v := sub_pos.mpr (hvw.trans_lt hw)
  have hw' := sub_pos.mpr hw
  have hw0 := hv.trans_le hvw
  constructor
  · apply pow_le_pow_left₀ (by positivity) _ 2
    apply (div_le_div_iff₀ hv' hw').mpr
    linarith only [hvw]
  · apply pow_le_pow_left₀ (by positivity) _ 2
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hvw]

theorem pole_limit_bound {t v : ℝ} (hv : 0 < v) (hle : v ≤ zStar t) :
    12 * v ^ 2 * (Real.exp (t / 2) / (1 + v) ^ 2 +
      Real.exp (-t / 2) / (1 - v) ^ 2) ≤ TStar t := by
  have hs : 0 < zStar t := hv.trans_le hle
  have hs' := sub_pos.mpr (zStar_lt_one t)
  obtain ⟨hp, hm⟩ := ratio_order hv hle (zStar_lt_one t)
  rw [div_pow, div_pow] at hp hm
  calc
    _ ≤ 12 * zStar t ^ 2 * (Real.exp (t / 2) / (1 + zStar t) ^ 2 +
        Real.exp (-t / 2) / (1 - zStar t) ^ 2) := by
      have h₁ := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-t / 2)).le
      have h₂ := mul_le_mul_of_nonneg_left hm (Real.exp_pos (t / 2)).le
      simp only [div_eq_mul_inv] at h₁ h₂ ⊢
      linarith only [h₁, h₂]
    _ = TStar t := by
      rw [star_minus t hs, TStar]
      field_simp
      ring

/-- The upper bound on G in Lemma 4.2 holds strictly on the pole edge. -/
theorem poleG_lt {t v T : ℝ} (hv : 0 < v) (hle : v ≤ zStar t) (hT : TStar t < T) :
    poleG t v T < T * (T / (2 * v) - J t v) := by
  have hz := hv.trans_le hle
  have hs : 0 < 1 - v := sub_pos.mpr (hle.trans_lt (zStar_lt_one t))
  have ht : 0 < T := lt_trans (by unfold TStar; positivity) hT
  have hlim := (pole_limit_bound hv hle).trans_lt hT
  have hdiff : T * (T / (2 * v) - J t v) - poleG t v T =
      T / (3 * v) * (T - 12 * v ^ 2 * (Real.exp (t / 2) / (1 + v) ^ 2 +
        Real.exp (-t / 2) / (1 - v) ^ 2)) := by
    unfold J poleG Response.B
    rw [neg_div, Real.exp_neg]
    field_simp
    ring
  rw [← sub_pos, hdiff]
  exact mul_pos (by positivity) (sub_pos.mpr hlim)

theorem zeroGz_pos {t v : ℝ} (hv : 0 < v) (hv' : v < 1) (hvs : zStar t < v) :
    0 < zeroGz t v := by
  have h' : 0 < 1 - v := sub_pos.mpr hv'
  have h'' : 0 < 1 - v ^ 2 := by nlinarith
  rw [zStar_exp, div_lt_iff₀ (by positivity)] at hvs
  have hlt : (1 - v) * Real.exp (t / 3) < 1 + v := by linarith only [hvs]
  have hp := pow_lt_pow_left₀ hlt (by positivity) (by decide : (6 : ℕ) ≠ 0)
  have he : Real.exp (t / 3) ^ 6 = Real.exp t ^ 2 := by
    rw [show 6 = 3 * 2 by rfl, pow_mul, exp_third_cube]
  rw [mul_pow, he] at hp
  unfold zeroGz
  positivity

/-- Differentiation along a general data path. The term multiplying
`zeroGz` vanishes on the zero-force trajectory. -/
theorem zeroG_deriv_path {z : ℝ → ℝ} {t q : ℝ} (hz : HasDerivAt z q t)
    (hv : 0 < z t) (hv' : z t < 1) :
    HasDerivAt (fun s => zeroG s (z s))
      (zeroG t (z t) / z t + Response.C t (z t) +
        (q - (1 - z t ^ 2) / 2) * zeroGz t (z t)) t := by
  have hm := sub_pos.mpr hv'
  have h := hasDerivAt_id' t
  have h₁ := h.exp.div ((hz.const_add 1).pow 4) (by dsimp; positivity)
  have h₂ := h.neg.exp.div ((hz.const_sub 1).pow 4) (by dsimp; positivity)
  apply (((hz.pow 2).const_mul (-24)).mul (h₁.sub h₂)).congr_deriv
  unfold zeroG zeroGz Response.C
  dsimp
  rw [Real.exp_neg, show 1 - z t ^ 2 = (1 + z t) * (1 - z t) by ring]
  field_simp
  ring

/-- The reflected boundary derivative in Theorem 4.11. -/
theorem zeroG_deriv_z {t v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    HasDerivAt (zeroG t) (zeroGz t v) v := by
  have hm := sub_pos.mpr hv'
  have h := hasDerivAt_id' v
  have h₁ := (hasDerivAt_const v (Real.exp t)).div ((h.const_add 1).pow 4) (by dsimp; positivity)
  have h₂ := (hasDerivAt_const v (Real.exp (-t))).div ((h.const_sub 1).pow 4) (by dsimp; positivity)
  apply (((h.pow 2).const_mul (-24)).mul (h₁.sub h₂)).congr_deriv
  unfold zeroGz
  dsimp
  rw [Real.exp_neg, show 1 - v ^ 2 = (1 + v) * (1 - v) by ring]
  field_simp
  ring

/-- The measured force determines the residual on either reflected wing.
Here W/V is the measured normalized force. -/
theorem Arc.zero_force_residual {M : ℝ → ℝ} {E : ℝ} {a : Arc M E}
    {K : ℝ → ℝ → ℝ → ℝ} {t W V : ℝ} (ht : t ∈ Ioo 0 (a.τ E)) (hz : a.z t < 1)
    (hK : a.fitted K =ᶠ[𝓝 t] fun y => zeroG y (a.z y))
    (hd : HasDerivAt a.z ((1 - a.z t ^ 2) / 2 - 2 * a.z t * W / V) t) :
    DifferentiableAt ℝ (a.fitted K) t ∧
      a.residual K t = -(2 * a.z t * W / V) * zeroGz t (a.z t) := by
  have h := (zeroG_deriv_path hd (a.z_pos t ⟨ht.1, ht.2.le⟩) hz).congr_of_eventuallyEq hK
  refine ⟨h.differentiableAt, ?_⟩
  rw [Arc.residual, h.deriv, hK.eq_of_nhds]
  ring

theorem Arc.zero_force_branch {M : ℝ → ℝ} {E : ℝ} {a : Arc M E}
    {K : ℝ → ℝ → ℝ → ℝ} {t W V σ : ℝ} (ht : t ∈ Ioo 0 (a.τ E)) (hz : a.z t < 1)
    (hs : zStar t < a.z t) (hV : 0 < V) (hW : σ * W ≤ 0)
    (hK : a.fitted K =ᶠ[𝓝 t] fun y => zeroG y (a.z y))
    (hd : HasDerivAt a.z ((1 - a.z t ^ 2) / 2 - 2 * a.z t * W / V) t) :
    DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ σ * a.residual K t ∧
      (W ≠ 0 → Nonidentity a K) := by
  obtain ⟨h, hr⟩ := Arc.zero_force_residual ht hz hK hd
  have hz0 := a.z_pos t ⟨ht.1, ht.2.le⟩
  have hp := zeroGz_pos hz0 hz hs
  refine ⟨h, ?_, ?_⟩
  · rw [hr, show σ * (-(2 * a.z t * W / V) * zeroGz t (a.z t)) =
      -(σ * W) * (2 * a.z t / V * zeroGz t (a.z t)) by ring]
    exact mul_nonneg (neg_nonneg.mpr hW) (by positivity)
  · intro hn
    apply nonidentity_of_residual a ht
    rw [hr]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by positivity) hn) hV.ne')) hp.ne'

/-- Estimate used to control the affine branch of the reflected comparison.
The two summands in `v J` are bounded by one third and two thirds of `TStar`,
respectively. -/
theorem vJ_lt_star {v t : ℝ} (hv : 0 < v) (hvs : v ≤ zStar t) : v * J t v < TStar t := by
  have hs := hv.trans_le hvs
  have hs' := zStar_lt_one t
  have hv' := hvs.trans_lt hs'
  have hsub := sub_pos.mpr hv'
  have ht : 0 < TStar t := by unfold TStar; positivity
  let e := Real.exp (t / 2)
  let m := Real.exp (-t / 2)
  have hm : (Real.exp (t / 2))⁻¹ = m := by unfold m; rw [neg_div, Real.exp_neg]
  let u := v ^ 2 * e / (1 + v) ^ 2
  let w := v ^ 2 * m / (1 - v) ^ 2
  have hu : 0 < u := by unfold u e; positivity
  have hw : 0 < w := by unfold w m; positivity
  have hlim : 12 * (u + w) ≤ TStar t := by
    convert! pole_limit_bound hv hvs using 1
    unfold u w e m
    ring
  have heq : v * Response.B t v = 2 * ((1 - v) * u + (1 + v) * w) := by
    unfold u w e m Response.B
    ring
  have hB : 3 * (v * Response.B t v) ≤ TStar t := by
    rw [heq]
    linarith only [hlim, mul_pos (show 0 < 1 + v by positivity) hu, mul_pos hsub hw]
  have hstar : 2 * zStar t * (e - m) = TStar t * (3 + zStar t ^ 2) / 6 := by
    unfold e m TStar
    rw [star_minus t hs]
    field_simp
    ring
  have hem : 0 ≤ e - m := by
    have hp : 0 < TStar t * (3 + zStar t ^ 2) / 6 := by positivity
    rw [← hstar] at hp
    exact ((mul_pos_iff_of_pos_left (show 0 < 2 * zStar t by positivity)).mp hp).le
  have hlt : zStar t ^ 2 < 1 := by nlinarith only [hs, hs']
  unfold J
  rw [hm]
  change v * (Response.B t v + 2 * (e - m)) < TStar t
  linarith only [hB, hstar, mul_le_mul_of_nonneg_right hvs hem, mul_lt_mul_of_pos_left hlt ht]

namespace Affine

/-- The affine second variation decreases with asymmetry on the branch
`0 < v ≤ zStar` of Theorem 4.11. -/
theorem second_deriv_neg {u f t : ℝ} {b : ℝ → ℝ} (hu : 1 < u) (hf : 1 < f)
    (he : Real.exp (t / 2) = f * u) (hvs : Quarter.z u ≤ zStar t)
    (hb : b (Quarter.z u) < 1) (hd : DifferentiableAt ℝ b (Quarter.z u))
    (hneg : deriv (first t b) (Quarter.z u) < 0) (hT : TStar t ≤ first t b (Quarter.z u)) :
    deriv (second t b) (Quarter.z u) < 0 := by
  have hv := Quarter.z_pos hu
  have hv' := hvs.trans_lt (zStar_lt_one t)
  have h0 : T₀ u f < first t b (Quarter.z u) := by
    rw [first_eq hu hf he, (threshold_data hu hf).2.2.2.1]
    exact Ta_anti hu hb
  have hp : 0 < first t b (Quarter.z u) := lt_trans (by unfold T₀; positivity) h0
  have hJ : J t (Quarter.z u) < first t b (Quarter.z u) / Quarter.z u :=
    (lt_div_iff₀ hv).mpr (by rw [mul_comm]; exact (vJ_lt_star hv hvs).trans_le hT)
  have hA : 0 < deriv (Response.B t) (Quarter.z u) +
      first t b (Quarter.z u) / (2 * Quarter.z u ^ 2) := by
    have hdd := (divided_differences hu hu hf he).1
    simp only [dd, ↓reduceIte] at hdd
    rw [hdd, pow_two, ← mul_assoc]
    exact (auxiliary_pos hu hu hf).1.trans_le
      (add_le_add_right (div_le_div_of_nonneg_right h0.le (by positivity)) _)
  have hratio : 0 < deriv (second t b) (Quarter.z u) / deriv (first t b) (Quarter.z u) := by
    rw [second_ratio hv hv' hd hneg]
    exact add_pos (sub_pos.mpr hJ) (div_pos (mul_pos hp hA) (neg_pos.mpr hneg))
  rcases div_pos_iff.mp hratio with h | h
  · exact (hneg.not_ge h.2.le).elim
  · exact h.1

end Affine

/-- The fixed affine match in Theorem 4.11 only needs to
agree in z. The fit is independent of the third coordinate here. -/
theorem Arc.reflected_affine {M : ℝ → ℝ} {E : ℝ} {a : Arc M E}
    {K : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {Γ : ℝ → ℝ → ℝ} {zm : ℝ → ℝ}
    (hd : DifferentiableAt ℝ (fun x : ℝ × ℝ => Γ x.1 x.2) (t, a.z t))
    (hK : a.fitted K =ᶠ[𝓝 t] fun y => Γ y (a.z y)) (hz : DifferentiableAt ℝ a.z t)
    (hzm : DifferentiableAt ℝ zm t) (heq : zm t = a.z t)
    (hm : HasDerivAt (fun y => Γ y (zm y))
      (Γ t (zm t) / zm t + Response.C t (zm t)) t)
    (hΓ : deriv (Γ t) (a.z t) < 0) (hstrict : deriv zm t < deriv a.z t) :
    DifferentiableAt ℝ (a.fitted K) t ∧ a.residual K t < 0 := by
  let A := fderiv ℝ (fun x : ℝ × ℝ => Γ x.1 x.2) (t, a.z t)
  have he : HasFDerivAt (fun x : ℝ × ℝ => Γ x.1 x.2) A (t, zm t) :=
    heq.symm ▸ hd.hasFDerivAt
  have hs := hd.hasFDerivAt.comp_hasDerivAt (a.z t)
    ((hasDerivAt_const (a.z t) t).prodMk (hasDerivAt_id' (a.z t)))
  have h0 := he.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hzm.hasDerivAt)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hz.hasDerivAt)
  change HasDerivAt (Γ t) (A (0, 1)) (a.z t) at hs
  change HasDerivAt (fun y => Γ y (zm y)) (A (1, deriv zm t)) t at h0
  change HasDerivAt (fun y => Γ y (a.z y)) (A (1, deriv a.z t)) t at h1
  have hvec : (1, deriv a.z t) = (1, deriv zm t) +
      (deriv a.z t - deriv zm t) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have h := h1.congr_of_eventuallyEq hK
  refine ⟨h.differentiableAt, ?_⟩
  rw [Arc.residual, h.deriv, hK.eq_of_nhds, hvec, map_add, map_smul, smul_eq_mul,
    ← h0.deriv, hm.deriv, ← hs.deriv, heq]
  linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hstrict) hΓ]

/-- Ordinary pole formula (4.14) applied at the fitted asymmetry z. -/
theorem Arc.ordinary_pole {M : ℝ → ℝ} {E : ℝ} {a : Arc M E} {K : ℝ → ℝ → ℝ → ℝ}
    {t z P d : ℝ} (ht : t ∈ Ioo 0 (a.τ E)) (hvz : a.z t ≤ z)
    (hfit : HasDerivAt (a.fitted K) (d + P * (a.T t / (2 * a.z t) - Response.B t (a.z t))) t)
    (hedge : a.fitted K t / z + Response.C t z ≤ d + P * (a.T t / (2 * z) - Response.B t z))
    (hzs : z < zStar t) (hT : TStar t < a.T t) (hG : a.fitted K t = poleG t z (a.T t))
    (hP : max 0 (2 * a.fitted K t / a.T t + z * Real.exp (t / 2)) ≤ P) :
    DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ a.residual K t := by
  apply Arc.pole_boundary ht hvz hfit hedge hzs hT _ hP
  rw [hG]
  exact (poleG_lt ((a.z_pos t ⟨ht.1, ht.2.le⟩).trans_le hvz) hzs.le hT).le

end FourCycles.Cubic
