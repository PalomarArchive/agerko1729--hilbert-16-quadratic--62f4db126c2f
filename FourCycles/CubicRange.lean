module

public import FourCycles.CubicChart

@[expose] public section

/-!
# Parameter order in the normalized cubic family

An integration by parts on the reciprocal interval gives the
strict inequality `b I₁ > N` at closure. Differentiation of the
implicit equation then gives strict increase of b with a on the
ordinary branch and strict decrease on the reflected branch.
-/

noncomputable section

namespace FourCycles.Cubic.Closure

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Weights

variable (w : Weights)

private def Φ (x : ℝ) := x * h x * w.f x / 2
private def gain' (x : ℝ) := x ^ 2 * w.δ x ^ 2 *
  (w.q x + 2 * (w.s x ^ 2 + w.r * w.b ^ 2 * x ^ 2 * w.δ x)) / (2 * (1 + w.r) * w.q x ^ 2)

private theorem correction {x : ℝ} (hq : w.q x ≠ 0) :
    HasDerivAt w.Φ (w.gain' x + (3 * w.r / (2 * (1 + w.r)) - 1) * w.f x +
      w.n x - w.i₁ x) x := by
  have hr := w.r_pos
  have hv := hasDerivAt_id' x
  have hx := hv.pow 2
  have hh := hx.const_sub 1
  have hd := hh.sub (hx.const_mul w.r)
  have hs := hh.add (hx.const_mul w.a)
  have hq' := (hs.pow 2).sub ((hx.const_mul (w.b ^ 2)).mul (hd.pow 2))
  apply (((hv.mul hh).mul ((hd.mul hx).div hq' hq)).div_const 2).congr_deriv
  change _ = _
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
  unfold gain' f n i₁ q u δ s h at *
  field_simp
  ring

private theorem gain'_nonneg {x : ℝ} (hx : x ∈ Ioc 0 1) (hq : 0 < w.q x) :
    0 ≤ w.gain' x ∧ (w.δ x ≠ 0 → 0 < w.gain' x) := by
  have hh : 0 ≤ h x := by unfold h; nlinarith only [hx.1, hx.2]
  have ha := w.a_pos
  have hr := w.r_pos
  have hx' := hx.1
  have h₀ : 0 < w.a ^ 2 - (w.b * w.r) ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ (mul_pos w.b_pos hr).le ha.le).mpr w.bound)
  have h₁ : 0 < w.s x ^ 2 + w.r * w.b ^ 2 * x ^ 2 * w.δ x := by
    have he : w.s x ^ 2 + w.r * w.b ^ 2 * x ^ 2 * w.δ x =
        h x ^ 2 + (2 * w.a + w.r * w.b ^ 2) * h x * x ^ 2 +
          (w.a ^ 2 - (w.b * w.r) ^ 2) * x ^ 4 := by unfold s δ; ring
    rw [he]
    positivity
  unfold gain'
  exact ⟨by positivity, fun h => by positivity⟩

theorem first_gain (ha : w.Admissible) (hc : w.Closed) : w.N < w.b * w.I₁ := by
  have hne (x : ℝ) (hx : x ∈ Icc 0 1) := (ha x hx).ne'
  have hne₂ (x : ℝ) (hx : x ∈ Icc 0 1) := pow_ne_zero 2 (hne x hx)
  have hne₃ (x : ℝ) (hx : x ∈ Icc 0 1) : 2 * (1 + w.r) * w.q x ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (add_pos zero_lt_one w.r_pos).ne') (hne₂ x hx)
  have hh : Continuous h := by unfold h; fun_prop
  have hs : Continuous w.s := by unfold s; fun_prop
  have hd : Continuous w.δ := by unfold δ; fun_prop
  have hq : Continuous w.q := by unfold q; fun_prop
  have hu : Continuous w.u := by unfold u; fun_prop
  have hf : ContinuousOn w.f (Icc 0 1) := by unfold f; fun_prop (disch := assumption)
  have hn : ContinuousOn w.n (Icc 0 1) := by unfold n; fun_prop (disch := assumption)
  have hi : ContinuousOn w.i₁ (Icc 0 1) := by unfold i₁; fun_prop (disch := assumption)
  have hg : ContinuousOn w.gain' (Icc 0 1) := by unfold gain'; fun_prop (disch := assumption)
  have hp : 0 < ∫ x in (0 : ℝ)..1, w.gain' x := by
    apply intervalIntegral.integral_pos zero_lt_one hg
    · intro x hx
      exact (w.gain'_nonneg hx (ha _ (Ioc_subset_Icc_self hx))).1
    · refine ⟨1, by norm_num, (w.gain'_nonneg (by norm_num) (ha _ (by norm_num))).2 ?_⟩
      simp [δ, h, w.r_pos.ne']
  have h₁ := hg.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h₂ := (hf.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul
    (3 * w.r / (2 * (1 + w.r)) - 1)
  have h₃ := hn.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h₄ := hi.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => w.correction (hne x (by rwa [uIcc_of_le zero_le_one] at hx)))
    (((h₁.add h₂).add h₃).sub h₄)
  rw [intervalIntegral.integral_sub ((h₁.add h₂).add h₃) h₄, intervalIntegral.integral_add (h₁.add h₂) h₃,
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul, show (∫ x in (0 : ℝ)..1, w.f x) = 0 from hc] at he
  simp only [Φ, h, zero_mul, one_pow, sub_self, mul_zero, zero_div, add_zero] at he
  unfold N I₁
  exact mul_lt_mul_of_pos_left (by linarith only [he, hp]) w.b_pos

end Weights

namespace Root

/-- In the normalized coordinates the b-derivative is twice I₁. -/
theorem F_deriv_eq {z : ℝ} (c : Coordinates z) (hp : c.Positive) (hc : c.Closed) :
    deriv (F c.w.a (c.b * c.w.r)) c.b = 2 * c.w.I₁ := by
  have h := (coordinates_iff c).mpr ⟨hp, hc⟩
  have he (x : ℝ) : P c.w.a (c.b * c.w.r) c.b x = c.poly x := by
    unfold P k Coordinates.poly Weights.s Weights.δ Weights.h
    ring
  rw [(F_deriv (admissible_near h.admissible)).deriv, Weights.I₁, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  have h₁ := c.poly_pos hp (x := x) ⟨by linarith only [hx.1], hx.2⟩
  have h₂ := c.poly_pos hp (x := -x) ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  dsimp only
  simp only [jb, k, he, Weights.i₁, ← (c.pair x).1, Weights.h]
  field_simp
  linear_combination x ^ 2 * (1 - x ^ 2) * (c.pair x).2.2.1

variable {σ a : ℝ}

theorem branch_domain (hσ : |σ| < 1) (ha : 0 < a) : |σ * a| < a := by
  rw [abs_mul, abs_of_pos ha]
  exact mul_lt_of_lt_one_left ha hσ

/-- Derivative of the root parameter on the ordinary branch. -/
theorem branch_pos (hσ : |σ| < 1) (hs : 0 < σ) (ha : 0 < a) : 0 < deriv (branch σ) a := by
  let b := branch σ
  let m := σ * a
  have hm := branch_domain hσ ha
  have hm' : 0 < m := mul_pos hs ha
  have h : Solves a m (b a) := solves hm
  let c := coordinates hm hm'.ne' (z := 1 / 4) (a₀ := 1) (d := 16 / 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨he, hp, hc⟩ := coordinates_solves hm hm'.ne' (z := 1 / 4) (a₀ := 1) (d := 16 / 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change c.b * c.w.r = m at he
  have hca : c.w.a = a := rfl
  have hcb : c.b = b a := rfl
  have hcb' : c.w.b = b a := abs_of_pos (h.pos hm hm')
  let p := ((a, m), b a)
  let L := fderiv ℝ equation p
  have hF : HasFDerivAt equation L p :=
    ((Banach.smooth (p := p) h.admissible).differentiableAt (by simp)).hasFDerivAt
  have hb : HasDerivAt b (deriv b a) a := ((branch_smooth hσ ha).differentiableAt (by simp)).hasDerivAt
  have hrad : L p = 2 * c.w.N := by
    have hd := ray_F c hp hc
    rw [hca, he, hcb, Coordinates.N, hcb, hcb', div_self (h.pos hm hm').ne', one_mul] at hd
    rw [← ray_self p] at hF
    exact (hF.comp_hasDerivAt 1 (ray_deriv p 1)).unique hd
  have hv : L (0, 1) = 2 * c.w.I₁ := by
    have hd := hF.comp_hasDerivAt (b a) ((hasDerivAt_const (b a) (a, m)).prodMk
      (hasDerivAt_id' (b a)))
    change HasDerivAt (F a m) (L (0, 1)) (b a) at hd
    rw [← hd.deriv]
    have h' := F_deriv_eq c hp hc
    rwa [hca, he, hcb] at h'
  have heq : L ((1, σ), deriv b a) = 0 := by
    have hd := hF.comp_hasDerivAt a
      (((hasDerivAt_id' a).prodMk ((hasDerivAt_id' a).const_mul σ)).prodMk hb)
    have h₀ : (fun t => F t (σ * t) (b t)) =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds ha] with t ht
      exact (solves (branch_domain hσ ht)).zero
    simpa only [mul_one] using hd.unique ((hasDerivAt_const a 0).congr_of_eventuallyEq h₀)
  have hd : p = a • ((1, σ), deriv b a) + (b a - a * deriv b a) • ((0, 1) : Param) := by
    ext <;> simp [p, m, mul_comm]
  rw [hd, map_add, map_smul, map_smul, heq, hv, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hrad
  have hgain := c.w.first_gain (c.admissible hp) ((c.closed_iff hp).mp hc)
  have hN := (c.w.integral_inequalities (c.admissible hp) ((c.closed_iff hp).mp hc)).1
  have hi : 0 < c.w.I₁ := pos_of_mul_pos_right (hN.trans hgain) c.w.b_pos.le
  rw [hcb'] at hgain
  apply pos_of_mul_pos_right _ (mul_pos ha hi).le
  change 0 < a * c.w.I₁ * deriv b a
  linarith only [hrad, hgain]

theorem branch_mono (hσ : |σ| < 1) (hs : 0 < σ) : StrictMonoOn (branch σ) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ hx => (branch_smooth hσ hx).continuousAt.continuousWithinAt)
  exact fun _ hx => branch_pos hσ hs (interior_subset hx)

theorem branch_mirror (hσ : |σ| < 1) (ha : 0 < a) : branch (-σ) a = -branch σ a := by
  unfold branch
  rw [neg_mul]
  exact (solves (by rw [abs_neg]; exact branch_domain hσ ha)).unique (solves (branch_domain hσ ha)).mirror

theorem branch_anti (hσ : |σ| < 1) (hs : σ < 0) : StrictAntiOn (branch σ) (Ioi 0) := by
  intro x hx y hy hxy
  have h := branch_mono (by rwa [abs_neg]) (neg_pos.mpr hs) hx hy hxy
  rwa [branch_mirror hσ hx, branch_mirror hσ hy, neg_lt_neg_iff] at h

end Root
end FourCycles.Cubic.Closure
