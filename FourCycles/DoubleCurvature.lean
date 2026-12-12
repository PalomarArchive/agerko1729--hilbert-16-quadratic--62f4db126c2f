module

public import FourCycles.DoubleSmall

@[expose] public section

/-!
# Curvature of the upper primary pair (§§6.2 and 7.3)

Subtract a constant multiple of F so the second derivative in v
vanishes at the test point. The resulting first derivative has
a strict minimum there. The pole has a favorable derivative on
both sides and restores the required strict slope inequalities.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

theorem Ψ_wronskian (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1)
    (hu : 0 < p.U) (hl : p.L ≤ 0) (s : ℝ) (hs : p.Ψ₁ s p.K < 0)
    {y : ℝ} (hy : 1 < y) (hf : 0 < p.f₂ y) :
    0 < p.ψ₂ y * p.f₁ y - p.Ψ₁ s y * p.f₂ y := by
  let c := p.ψ₂ y / p.f₂ y
  have hc : 0 < c := div_pos (p.ψ₂_test hq hQ hp.1 hu hl hy).1 hf
  let B := fun t => p.Ψ₁ s t - c * p.f₁ t
  let C := fun t => p.ψ₂ t - c * p.f₂ t
  have hB (t : ℝ) (ht : 1 < t) : HasDerivAt B (p.vd t * C t) t := by
    refine ((p.Ψ₁_deriv s ht).sub
      ((p.f₁_deriv (zero_lt_one.trans ht)).const_mul c)).congr_deriv ?_
    unfold C
    ring
  have hC (t : ℝ) (ht : 1 < t) : DifferentiableAt ℝ C t ∧ deriv C t < 0 := by
    obtain ⟨_,h₁,h₂⟩ := p.ψ₂_test hq hQ hp.1 hu hl ht
    obtain ⟨h₃,h₄⟩ := p.f₂_deriv hq hQ hp.1 (zero_lt_one.trans ht)
    have hd : HasDerivAt C (deriv p.ψ₂ t - c * deriv p.f₂ t) t :=
      h₁.hasDerivAt.sub (h₃.hasDerivAt.const_mul c)
    rw [hd.deriv]
    exact ⟨hd.differentiableAt,sub_neg.mpr (h₂.trans (mul_pos hc h₄))⟩
  have hcm : StrictAntiOn C (Ioi 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t ht => (hC t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hC t (interior_subset ht)).2)
  have hc₀ : C y = 0 := by unfold C c; rw [div_mul_cancel₀ _ hf.ne',sub_self]
  have hb₀ : B p.K < 0 := by simpa [B,f₁,A] using hs
  have hm : B y ≤ B p.K := by
    rcases lt_trichotomy y p.K with h | h | h
    · apply le_of_lt
      refine Excursion.rises h (fun t ht => (hB t (hy.trans_le ht.1)).continuousAt.continuousWithinAt) ?_
      intro t ht
      have h' := hy.trans ht.1
      rw [(hB t h').deriv]
      exact mul_pos_of_neg_of_neg (p.vd_neg (zero_lt_one.trans h')) (hc₀ ▸ hcm hy h' ht.1)
    · rw [h]
    · have hd : StrictAntiOn B (Icc p.K y) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun t ht => (hB t (hp.1.trans_le ht.1)).continuousAt.continuousWithinAt)
        rw [interior_Icc]
        intro t ht
        have h' := hp.1.trans ht.1
        rw [(hB t h').deriv]
        exact mul_neg_of_neg_of_pos (p.vd_neg (zero_lt_one.trans h')) (hc₀ ▸ hcm h' hy ht.2)
      exact (hd ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h).le
  have h := sub_neg.mp (hm.trans_lt hb₀)
  unfold c at h
  rw [div_mul_eq_mul_div,lt_div_iff₀ hf] at h
  exact sub_pos.mpr h

def J₁ (y : ℝ) := p.V * y * p.b p.K y - p.s

def Jd (y : ℝ) := -p.V * p.K * ((1+p.q)*y + p.k*p.K) / (y-p.K)^3

theorem J₁_deriv {y : ℝ} (hn : y ≠ p.K) : HasDerivAt p.J₁ (p.Jd y) y := by
  have h := hasDerivAt_id' y
  have ha := ((h.const_mul p.q).add_const (p.k*p.K)).div
    ((h.sub_const p.K).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr hn))
  refine (((h.const_mul p.V).mul ha).sub_const p.s).congr_deriv ?_
  dsimp [Jd,k]
  field_simp
  ring

theorem J₁_neg (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1) (hv : p.V < 0)
    {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) : p.J₁ y < 0 := by
  have h₁ := zero_lt_one.trans hy
  have h₂ := zero_lt_one.trans hp.1
  by_cases h : p.q < 0
  · have h₃ : 0 < 1+p.q := by linarith
    have h₄ := sub_pos.mpr ((mul_neg_of_neg_of_pos h h₂).trans (mul_pos h₃ h₁))
    rw [show p.J₁ y = p.V*p.K*((1+p.q)*y-p.q*p.K)/(y-p.K)^2 by
      unfold J₁ s b k
      rw [ite_eq_left h]
      field_simp
      ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hv h₂) h₄)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  · have h' : 0 < p.q := (le_of_not_gt h).lt_of_ne hp.2.1.symm
    rw [J₁,s,ite_eq_right h,sub_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hv h₁) (p.b_pos h' hQ h₁ h₂ hn)

theorem Jd_f₁ (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1) (hv : p.V < 0)
    {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) : p.Jd y * p.f₁ y < 0 := by
  have h₁ : 0 < 1+p.q := by linarith
  have h₂ := zero_lt_one.trans hp.1
  have h₃ : 0 < p.k := sub_pos.mpr hQ
  have h₄ := sub_ne_zero.mpr hn
  rw [show p.Jd y * p.f₁ y = p.V*(p.K*((1+p.q)*y+p.k*p.K)*(y-1)/(y*(y-p.K)^2)) by
    unfold Jd f₁ A
    field_simp]
  exact mul_neg_of_neg_of_pos hv (by positivity)

theorem slope_shape (hp : p.regular) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) :
    p.slope y = p.γ - p.L + (p.Ψ₁ p.s y + p.J₁ y) / p.f₁ y := by
  rw [p.slope_ψ hp hy hn]
  unfold Ψ₁ J₁ f₁
  have ha : p.A y ≠ 0 := mul_ne_zero (sub_pos.mpr hy).ne' (sub_ne_zero.mpr hn)
  field_simp
  ring

theorem curvature_at (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1)
    (hu : 0 < p.U) (hl : p.L ≤ 0) (hv : p.V < 0) (hs : p.Ψ₁ p.s p.K < 0)
    {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K)
    (ht : p.K < y ∨ p.γ-p.L ≤ p.slope y) : deriv p.slope y < 0 := by
  have hy' := zero_lt_one.trans hy
  have h₁ : p.f₁ y ≠ 0 := div_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (sub_pos.mpr hy).ne' (sub_ne_zero.mpr hn))) hy'.ne'
  have hJ := p.J₁_neg hp hq hQ hv hy hn
  have hW : 0 < p.ψ₂ y * p.f₁ y - (p.Ψ₁ p.s y + p.J₁ y) * p.f₂ y := by
    rcases lt_or_ge 0 (p.f₂ y) with h | h
    · linarith only [p.Ψ_wronskian hp hq hQ hu hl p.s hs hy h,mul_neg_of_neg_of_pos hJ h]
    have h' : y < p.K := lt_of_not_ge fun h' => (p.f₂_pos hp.1 h').not_ge h
    have h₂ : 0 < p.f₁ y := div_pos (neg_pos.mpr (p.A_middle ⟨hy,h'⟩)) hy'
    have ht' := ht.resolve_left h'.not_gt
    rw [p.slope_shape hp hy hn] at ht'
    have hb : 0 ≤ p.Ψ₁ p.s y + p.J₁ y := by
      have h₃ : 0 ≤ (p.Ψ₁ p.s y + p.J₁ y)/p.f₁ y := by linarith
      simpa only [zero_mul] using (le_div_iff₀ h₂).mp h₃
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hb h).trans_lt
      (mul_pos (p.ψ₂_test hq hQ hp.1 hu hl hy).1 h₂))
  have hd := (((p.Ψ₁_deriv p.s hy).add (p.J₁_deriv hn)).div
    (p.f₁_deriv hy') h₁).const_add (p.γ-p.L)
  have he : p.slope =ᶠ[𝓝 y] (fun t => (p.γ-p.L)+(p.Ψ₁ p.s t+p.J₁ t)/p.f₁ t) := by
    filter_upwards [eventually_gt_nhds hy,eventually_ne_nhds hn] with t ht ht'
    exact p.slope_shape hp ht ht'
  rw [(hd.congr_of_eventuallyEq he).deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero h₁)
  simp only [Pi.add_apply]
  linarith only [mul_neg_of_neg_of_pos (p.vd_neg hy') hW,p.Jd_f₁ hp hq hQ hv hy hn]

/-- The actual chart slopes meet the full-domain hypotheses of
the primary amplification criterion. -/
theorem primary_curvature (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1)
    (hu : 0 < p.U) (hl : p.L ≤ 0) (hv : p.V < 0) (hs : p.Ψ₁ p.s p.K < 0) :
    p.primaryCurvature (p.γ-p.L) := by
  constructor
  · intro y hy
    have hy' := hp.1.trans hy
    refine ⟨?_,p.curvature_at hp hq hQ hu hl hv hs hy' hy.ne' (Or.inl hy)⟩
    rw [p.slope_shape hp hy' hy.ne']
    apply lt_add_of_pos_right
    have h : p.Ψ₁ p.s y < 0 := by
      have hd := p.ψ₁_decr hq hQ hp.1 hu hl hp.1 hy' hy
      unfold Ψ₁ at hs ⊢
      linarith only [hs,hd]
    exact div_pos_of_neg_of_neg (add_neg h (p.J₁_neg hp hq hQ hv hy' hy.ne'))
      (div_neg_of_neg_of_pos (neg_neg_of_pos (p.A_high hp.1 hy)) (zero_lt_one.trans hy'))
  · exact fun y hy ht => p.curvature_at hp hq hQ hu hl hv hs hy.1 hy.2.ne (Or.inr ht)

end FourCycles.DoubleParams
