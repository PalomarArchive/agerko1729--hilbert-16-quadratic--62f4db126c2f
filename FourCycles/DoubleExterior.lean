module

public import FourCycles.DoublePsi

@[expose] public section

/-!
# Exterior obstructions at the upper root (§§6.2 and 7.3)

An affine correction in F makes the smooth remainder strictly
ordered across the critical point. Its first derivative in v has
a global minimum at K when the correction is chosen to match
the second derivatives there.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

def Ψ (s y : ℝ) := p.ψ y + s * p.v y
def Ψ₁ (s y : ℝ) := p.ψ₁ y + s

theorem Ψ_deriv (hp : p.regular) (s : ℝ) {y : ℝ} (hy : 1 < y) :
    HasDerivAt (p.Ψ s) (p.vd y * p.Ψ₁ s y) y := by
  refine ((p.ψ_deriv hp hy).add ((p.v_deriv hp.2.1 (zero_lt_one.trans hy)).const_mul s)).congr_deriv ?_
  unfold Ψ₁
  ring

theorem Ψ₁_deriv (s : ℝ) {y : ℝ} (hy : 1 < y) :
    HasDerivAt (p.Ψ₁ s) (p.vd y * p.ψ₂ y) y := (p.ψ₁_deriv hy).add_const s

theorem f₂_pos (hk : 1 < p.K) {y : ℝ} (hy : p.K ≤ y) : 0 < p.f₂ y := by
  refine div_pos ?_ (p.S_pos (zero_lt_one.trans_le (hk.le.trans hy)))
  nlinarith

theorem Ψ_gap (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1)
    (hu : 0 < p.U) (hl : p.L ≤ 0) (s : ℝ) (hs : 0 ≤ p.Ψ₁ s p.K)
    {i e : ℝ} (hi : i ∈ Ioo 1 p.K) (he : p.K < e) (hf : p.F i = p.F e) :
    p.Ψ s e < p.Ψ s i := by
  let c := p.ψ₂ p.K / p.f₂ p.K
  have hc : 0 < c := div_pos (p.ψ₂_test hq hQ hp.1 hu hl hp.1).1 (p.f₂_pos hp.1 le_rfl)
  let A := fun t => p.Ψ s t - c * p.F t
  let B := fun t => p.Ψ₁ s t - c * p.f₁ t
  let C := fun t => p.ψ₂ t - c * p.f₂ t
  have hA (t : ℝ) (ht : 1 < t) : HasDerivAt A (p.vd t * B t) t := by
    refine ((p.Ψ_deriv hp s ht).sub
      ((p.F_deriv_v hp (zero_lt_one.trans ht)).const_mul c)).congr_deriv ?_
    unfold B
    ring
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
  have hc₀ : C p.K = 0 := by
    unfold C c
    rw [div_mul_cancel₀ _ (p.f₂_pos hp.1 le_rfl).ne',sub_self]
  have hb₀ : 0 ≤ B p.K := by simpa [B,f₁,DoubleParams.A] using hs
  have hb₁ : StrictAntiOn B (Icc i p.K) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hB t (hi.1.trans_le ht.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have h := hi.1.trans ht.1
    rw [(hB t h).deriv]
    exact mul_neg_of_neg_of_pos (p.vd_neg (zero_lt_one.trans h)) (hc₀ ▸ hcm h hp.1 ht.2)
  have hb₂ : StrictMonoOn B (Icc p.K e) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hB t (hp.1.trans_le ht.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have h := hp.1.trans ht.1
    rw [(hB t h).deriv]
    exact mul_pos_of_neg_of_neg (p.vd_neg (zero_lt_one.trans h)) (hc₀ ▸ hcm hp.1 h ht.1)
  have hdec {x y : ℝ} (hx : 1 < x) (hxy : x < y)
      (hb : ∀ t ∈ Ioo x y, 0 < B t) : A y < A x := by
    have hh : StrictAntiOn A (Icc x y) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t ht => (hA t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro t ht
      rw [(hA t (hx.trans ht.1)).deriv]
      exact mul_neg_of_neg_of_pos (p.vd_neg (zero_lt_one.trans (hx.trans ht.1))) (hb t ht)
    exact hh ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy
  have h₁ := hdec hi.1 hi.2 (fun t ht =>
    hb₀.trans_lt (hb₁ (Ioo_subset_Icc_self ht) ⟨hi.2.le,le_rfl⟩ ht.2))
  have h₂ := hdec hp.1 he (fun t ht =>
    hb₀.trans_lt (hb₂ ⟨le_rfl,he.le⟩ (Ioo_subset_Icc_self ht) ht.1))
  have h₃ := h₂.trans h₁
  unfold A at h₃
  rw [hf] at h₃
  linarith only [h₃]

/-- The shifted pole is useful at negative indices, where it has
the required derivative sign on the entire exterior. -/
def s : ℝ := if p.q < 0 then p.q * p.V else 0

def J (y : ℝ) := if p.q < 0 then p.K * p.V * p.S y / (y * (y-p.K)) else p.V * p.S y / (y-p.K)

theorem shifted (hp : p.regular) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) :
    -p.D y = (p.γ - p.L) * p.F y + p.Ψ p.s y + p.J y := by
  rw [p.D_ψ hp hy hn]
  unfold Ψ s J v
  by_cases h : p.q < 0
  · simp only [ite_eq_left h]
    field_simp [hp.2.1]
    ring
  · simp only [ite_eq_right h,zero_mul,add_zero]

theorem Graph.exterior_threshold {p : DoubleParams} {m : ℝ} (g : Graph p m)
    (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1)
    (hu : 0 < p.U) (hl : p.L ≤ 0) (hm : p.K < m) : p.Ψ₁ p.s p.K < 0 := by
  obtain ⟨c,h⟩ := g.high_active hp.1 hm
  have hv := g.V_neg hp.1 (h.bot.trans_lt h.start).le hm
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
  have hi' := h.floor.trans_lt hi.1
  have he' := hp.1.trans he.1
  have hk := zero_lt_one.trans hp.1
  have hip := zero_lt_one.trans hi'
  have hep := zero_lt_one.trans he'
  have h₁ : 0 < p.J i := by
    unfold J
    split
    · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hv) (p.S_pos hip))
        (mul_neg_of_pos_of_neg hip (sub_neg.mpr hi.2))
    · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hv (p.S_pos hip)) (sub_neg.mpr hi.2)
  have h₂ : p.J e < 0 := by
    unfold J
    split
    · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hv) (p.S_pos hep))
        (mul_pos hep (sub_pos.mpr he.1))
    · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hv (p.S_pos hep)) (sub_pos.mpr he.1)
  by_contra! hs
  have h₃ := p.Ψ_gap hp hq hQ hu hl p.s hs ⟨hi',hi.2⟩ he.1 hf
  have h₄ := p.shifted hp hi' hi.2.ne
  rw [hf] at h₄
  linarith only [h₁,h₂,h₃,h₄,p.shifted hp he' he.1.ne',hd]

theorem exterior_empty (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1)
    (hu : 0 < p.U) (hl : p.L ≤ 0) (hs : 0 ≤ p.Ψ₁ p.s p.K)
    {a : Plane} (hm : p.K < a.2) : p.field.nest a = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Γ hc
  obtain ⟨g,_⟩ := p.graph_of_nest hp (zero_lt_one.trans (hp.1.trans hm)) hc
  exact (g.exterior_threshold hp hq hQ hu hl hm).not_ge hs

end FourCycles.DoubleParams
