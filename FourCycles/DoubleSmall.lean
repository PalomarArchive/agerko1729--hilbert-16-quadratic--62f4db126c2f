module

public import FourCycles.DoubleNegResidues

@[expose] public section

/-!
# A nonpositive lower residue for a small negative index (§7.3)

Both positions above the lower zero use ζ = y/(y−1). The restoring
sign eliminates U in the slope formula, yielding a strict estimate
by completing a square. For −1/2 < q < 0 its nonsquare part is
ordered without any additional bound on the separation of positions.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

/-- The upper primary exterior is concave and has slope above H.
On the middle, the force is convex whenever its slope reaches H.
Height increases with y outside and decreases with y inside. -/
def primaryCurvature (p : DoubleParams) (H : ℝ) : Prop :=
  (∀ y, p.K < y → H < p.slope y ∧ deriv p.slope y < 0) ∧
  (∀ y ∈ Ioo 1 p.K, H ≤ p.slope y → deriv p.slope y < 0)

/-- The remaining amplification criterion at an upper exterior
mark, with the exact index and gap bounds used for Perko's theorem. -/
def PrimaryBound : Prop :=
  ∀ {p : DoubleParams} {a : Plane}, p.regular → -(1/2) < p.q → p.q < 0 →
    p.L < -1/(4*(1+2*p.q)^2) → p.K < a.2 → 0 < p.U → p.V < 0 →
    ∀ H : ℝ, 0 ≤ H → p.primaryCurvature H → (p.field.nest a).encard ≤ 2

variable (p : DoubleParams)

theorem L_neg (hp : p.regular) (hl : p.L < -1/(4*(1+2*p.q)^2)) : p.L < 0 := by
  have hn := hp.2.2.2.2
  exact hl.trans (div_neg_of_neg_of_pos (by norm_num) (by positivity))

def baseSlope (z : ℝ) := p.γ + (p.k - z)*(1-p.k+z)/(1+2*p.q)^2

theorem base_quarter (hp : p.regular) (z : ℝ) : p.baseSlope z ≤ 1/4 := by
  have h := sq_pos_of_ne_zero hp.2.2.2.2
  unfold baseSlope γ
  rw [← add_div, div_le_iff₀ h]
  nlinarith only [sq_nonneg (p.k-z-1/2)]

theorem base_anti (hp : p.regular) (hq : -(1/2) < p.q) : StrictAntiOn p.baseSlope (Ioi 1) := by
  intro x hx y hy hxy
  have h : 0 < 1 - 2*p.k + x + y := by
    change 1 < x at hx
    change 1 < y at hy
    unfold k
    linarith
  unfold baseSlope
  apply add_lt_add_right
  apply div_lt_div_of_pos_right _ (sq_pos_of_ne_zero hp.2.2.2.2)
  nlinarith only [mul_pos (sub_pos.mpr hxy) h]

theorem above_one {y : ℝ} (hy : 1 < y) : 1 < ZH y :=
  (lt_div_iff₀ (sub_pos.mpr hy)).mpr (by linarith)

/-- At positions with negative D and ζ < k, eliminate the inactive
residue by the bound on the positive restoring force. -/
theorem small_square_bound (hp : p.regular) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hv : p.V ≤ 0) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) (hd : p.D y < 0)
    (hz : ZH y < p.k) :
    y*(y-1)*(3*ZH y-2*p.k)^2/(4*((1+2*p.q)^2*p.k)) < p.A y * (p.slope y - p.baseSlope (ZH y)) := by
  have hy' := zero_lt_one.trans hy
  have hr := sub_pos.mpr hy
  have hK := hp.1
  have hP := hp.2.2.2.2
  have hA : p.A y ≠ 0 := mul_ne_zero hr.ne' (sub_ne_zero.mpr hn)
  have hZ := zero_lt_one.trans (above_one hy)
  have hk := hZ.trans hz
  let c := (1+2*p.q)^2 * p.k
  have hc : 0 < c := by unfold c; positivity
  have hh : p.H y < p.G y / (c*y^2) := by
    apply (mul_lt_mul_iff_right₀ (p.S_pos hy')).mp
    rw [p.H_eq hp hy' hA,p.G_eq hp hy']
    have he : p.S y * (p.G y / (c*y^2)) = p.S y * p.G y / ((1+2*p.q)^2*y^2*p.k) := by
      unfold c
      ring
    rw [he]
    linarith only [hd]
  have hB : p.B y = (p.k-ZH y)*p.H y + ZH y * (p.L/p.k) +
      p.V * (y*(p.K-1)/((y-p.K)^2*(y-1))) := by
    rw [p.B_eq hp hA]
    unfold ZH H
    field_simp
    ring
  have hU := mul_lt_mul_of_pos_left hh (sub_pos.mpr hz)
  have hL := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hl hk) hZ
  have hV : p.V * (y*(p.K-1)/((y-p.K)^2*(y-1))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hv (by positivity)
  let b := (p.k-ZH y)*(p.G y/(c*y^2)) + ZH y * (-1/(4*(1+2*p.q)^2) / p.k)
  have hb : p.B y < b := by unfold b; linarith only [hU,hL,hV,hB]
  have hs : p.A y * (p.slope y - p.baseSlope (ZH y)) =
      y^2 * (b - p.B y) + y*(y-1)*(3*ZH y-2*p.k)^2/(4*c) := by
    unfold slope b c baseSlope ZH G
    generalize hPP : 1 + 2 * p.q = t
    have ht : t ≠ 0 := hPP ▸ hP
    field_simp
    unfold k A
    ring
  rw [hs]
  exact lt_add_of_pos_left _ (mul_pos (sq_pos_of_pos hy') (sub_pos.mpr hb))

theorem small_square (hp : p.regular) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hv : p.V ≤ 0) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) (hd : p.D y < 0)
    (hz : ZH y < p.k) : 0 < p.A y * (p.slope y - p.baseSlope (ZH y)) := by
  have hk := (zero_lt_one.trans (above_one hy)).trans hz
  exact lt_of_le_of_lt (by positivity) (p.small_square_bound hp hl hv hy hn hd hz)

theorem small_B_neg (hp : p.regular) (hl : p.L < 0) (hq : p.q < 0)
    (hu : p.U ≤ 0) (hv : p.V ≤ 0) {y : ℝ} (hy : 1 < y) (hz : p.k ≤ ZH y) : p.B y < 0 := by
  have h₁ : 0 ≤ p.q*y + p.k := by
    have h := (le_div_iff₀ (sub_pos.mpr hy)).mp hz
    unfold k at h ⊢
    nlinarith only [h]
  have h₂ : 0 ≤ p.q*y + p.k*p.K := by
    have hk : 0 < p.k := sub_pos.mpr (hq.trans zero_lt_one)
    linarith only [h₁,mul_lt_mul_of_pos_left hp.1 hk]
  unfold B
  exact add_neg_of_neg_of_nonpos (add_neg_of_neg_of_nonpos hl
    (mul_nonpos_of_nonpos_of_nonneg hu (div_nonneg (by simpa using h₁) (sq_nonneg _))))
    (mul_nonpos_of_nonpos_of_nonneg hv (div_nonneg h₂ (sq_nonneg _)))

def clamped (y : ℝ) := p.baseSlope (min p.k (ZH y))

theorem clamped_mono (hp : p.regular) (hq : -(1/2) < p.q) (hQ : p.q < 0) :
    MonotoneOn p.clamped (Ioi 1) := by
  have hk : 1 < p.k := by unfold k; linarith
  intro x hx y hy hxy
  exact (p.base_anti hp hq).antitoneOn (lt_min hk (above_one hy)) (lt_min hk (above_one hx))
    (min_le_min_left p.k (ZH_decr.antitoneOn hx hy hxy))

theorem clamped_sign (hp : p.regular) (hl : p.L < -1/(4*(1+2*p.q)^2)) (hQ : p.q < 0)
    (hu : p.U ≤ 0) (hv : p.V ≤ 0) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) (hd : p.D y < 0) :
    0 < p.A y * (p.slope y - p.clamped y) := by
  unfold clamped
  rcases le_or_gt p.k (ZH y) with h | h
  · rw [min_eq_left h,baseSlope,sub_self,zero_mul,zero_div,add_zero]
    have ha : p.A y ≠ 0 := mul_ne_zero (sub_pos.mpr hy).ne' (sub_ne_zero.mpr hn)
    rw [show p.A y * (p.slope y - p.γ) = -(y^2 * p.B y) by unfold slope; field_simp; ring]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos (zero_lt_one.trans hy))
      (p.small_B_neg hp (p.L_neg hp hl) hQ hu hv hy h))
  · rw [min_eq_right h.le]
    exact p.small_square hp hl hv hy hn hd h

/-- A mark on or above the upper damping root with nonpositive
residues gives a strictly repelling physical orbit. -/
theorem Graph.small_repels {p : DoubleParams} {m : ℝ} (g : Graph p m) (hp : p.regular)
    (hq : -(1/2)<p.q) (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hm : p.K ≤ m) (hu : p.U ≤ 0) (hv : p.V ≤ 0) : 0 < g.exponent := by
  obtain ⟨h,hr⟩ := g.high_only hp (hp.1.trans_le hm) hu
  have hD (z : ℝ) (hz : z ∈ Ioo g.l p.K) : p.D z < 0 := by
    exact mul_neg_of_pos_of_neg (p.S_pos (g.lp.trans hz.1))
      (div_neg_of_pos_of_neg (g.below _ ⟨hz.1.le,hz.2.trans_le hm⟩)
        (p.A_middle ⟨hr.trans hz.1,hz.2⟩))
  have hs (z : ℝ) (hz : z ∈ Ioo g.l p.K) : p.slope z < p.clamped z := by
    have hh := p.clamped_sign hp hl hQ hu hv (hr.trans hz.1) hz.2.ne (hD z hz)
    exact sub_neg.mp (neg_of_mul_pos_right hh (p.A_middle ⟨hr.trans hz.1,hz.2⟩).le)
  apply sub_pos.mpr
  refine h.repels_of_contacts hp (fun z hz => (hs z hz).trans_le (p.base_quarter hp _)) ?_
  intro z hz u hi _ hd
  have h' := hp.1.trans hi.1
  have hh := p.clamped_sign hp hl hQ hu hv h' hi.1.ne' (hd ▸ hD z hz)
  have he := sub_pos.mp (pos_of_mul_pos_right hh (p.A_high hp.1 hi.1).le)
  exact ((hs z hz).trans_le (p.clamped_mono hp hq hQ (hr.trans hz.1) h' (hz.2.trans hi.1).le)).trans he

theorem small_exterior_unique (hp : p.regular) (hq : -(1/2)<p.q) (hQ : p.q < 0)
    (hl : p.L < -1/(4*(1+2*p.q)^2)) (hu : p.U ≤ 0) (hv : p.V ≤ 0)
    {a : Plane} (hm : p.K ≤ a.2) : (p.field.nest a).Subsingleton := by
  apply p.unique_of_sign hp (zero_lt_one.trans (hp.1.trans_le hm)) 1
  intro g _
  rw [one_mul]
  exact g.small_repels hp hq hQ hl hm hu hv

end FourCycles.DoubleParams
