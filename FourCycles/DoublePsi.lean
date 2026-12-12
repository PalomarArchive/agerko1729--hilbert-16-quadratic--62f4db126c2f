module

public import FourCycles.DoubleSecondary
public import FourCycles.DoubleRestricted

@[expose] public section

/-!
# The high-pair test at negative corrected coefficient (§§6.2 and 7.3)

Derivatives with respect to v = y^(−q) / q are evaluated in the
physical ordinate. Differentiating the endpoint-mean remainder
twice proves the comparisons without a power-series expansion.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

open Excursion

/-- Endpoint mean comparison in a decreasing coordinate. The
second derivative of the observable increases in that coordinate. -/
theorem endpoint_mean {x y : ℝ} (hxy : x < y) {v v' f b c : ℝ → ℝ}
    (hv : ∀ t ∈ Icc x y, HasDerivAt v (v' t) t)
    (hn : ∀ t ∈ Icc x y, v' t < 0)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (v' t * b t) t)
    (hb : ∀ t ∈ Icc x y, HasDerivAt b (v' t * c t) t)
    (hc : ∀ t ∈ Icc x y, DifferentiableAt ℝ c t ∧ deriv c t < 0) :
    2 * (f x - f y) < (b x + b y) * (v x - v y) := by
  let g := fun t => c t * (v x - v t) + (b t - b x)
  let r := fun t => (b x + b t) * (v x - v t) - 2 * (f x - f t)
  have hd (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt g (deriv c t * (v x - v t)) t := by
    refine (((hc t ht).1.hasDerivAt.mul ((hv t ht).const_sub (v x))).add
      ((hb t ht).sub_const (b x))).congr_deriv ?_
    ring
  have hr (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt r (v' t * g t) t := by
    refine ((((hb t ht).const_add (b x)).mul ((hv t ht).const_sub (v x))).sub
      (((hf t ht).const_sub (f x)).const_mul 2)).congr_deriv ?_
    unfold g
    ring
  have hm : StrictAntiOn v (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
    exact fun t ht => (hv t (interior_subset ht)).deriv.symm ▸ hn t (interior_subset ht)
  have hg : StrictAntiOn g (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    rw [(hd t ht').deriv]
    exact mul_neg_of_neg_of_pos (hc t ht').2 (sub_pos.mpr (hm ⟨le_rfl,hxy.le⟩ ht' ht.1))
  have hh : r x < r y := rises hxy (fun t ht => (hr t ht).continuousAt.continuousWithinAt) (by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    rw [(hr t ht').deriv]
    have h := hg ⟨le_rfl,hxy.le⟩ ht' ht.1
    rw [show g x = 0 by simp [g]] at h
    exact mul_pos_of_neg_of_neg (hn t ht') h)
  simpa only [r,sub_self,mul_zero,sub_zero,sub_pos] using hh

variable (p : DoubleParams)

def v (y : ℝ) := p.S y / (p.q * y)
def vd (y : ℝ) := -p.S y / y^2
def f₁ (y : ℝ) := -p.A y / y
def f₂ (y : ℝ) := (y^2 - p.K) / p.S y
def ψ (y : ℝ) := (p.q * p.U + p.L * (1 + p.K)) * p.v y + p.q * p.U * p.v y / (y - 1) -
  p.L * p.K * p.q / (1 + p.q) * (p.v y / y)
def ψ₁ (y : ℝ) := p.q * p.U + p.L * (1 + p.K) +
  p.q * p.U / (y - 1) + p.U * y / (y - 1)^2 - p.L * p.K / y
def ψ₂ (y : ℝ) := (p.U * (1 + 1/(y-1))^2 * (p.q + 1 + 2/(y-1)) - p.L * p.K) / p.S y

theorem v_deriv (hn : p.q ≠ 0) {y : ℝ} (hy : 0 < y) : HasDerivAt p.v (p.vd y) y := by
  refine ((p.S_deriv hy).div ((hasDerivAt_id' y).const_mul p.q)
    (mul_ne_zero hn hy.ne')).congr_deriv ?_
  unfold vd k
  field_simp
  ring

theorem vd_neg {y : ℝ} (hy : 0 < y) : p.vd y < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos (p.S_pos hy)) (sq_pos_of_pos hy)

theorem F_deriv_v (hp : p.regular) {y : ℝ} (hy : 0 < y) :
    HasDerivAt p.F (p.vd y * p.f₁ y) y := by
  refine (p.F_deriv hp hy).congr_deriv ?_
  unfold Fd vd f₁
  field_simp

theorem f₁_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt p.f₁ (p.vd y * p.f₂ y) y := by
  have h := hasDerivAt_id' y
  have hd := ((h.sub_const 1).mul (h.sub_const p.K)).neg.div h hy.ne'
  refine hd.congr_deriv ?_
  dsimp [vd,f₂]
  field_simp [(p.S_pos hy).ne']
  ring

theorem f₂_deriv (hq : -1 < p.q) (hq' : p.q < 1) (hk : 1 < p.K) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ p.f₂ y ∧ 0 < deriv p.f₂ y := by
  have hs := p.S_pos hy
  have hq₁ : 0 < 1+p.q := by linarith
  have hd : HasDerivAt p.f₂ (((1+p.q)*y^2+(1-p.q)*p.K) / (y*p.S y)) y := by
    refine ((((hasDerivAt_id' y).pow 2).sub_const p.K).div
      (p.S_deriv hy) hs.ne').congr_deriv ?_
    dsimp [k]
    field_simp
    ring
  rw [hd.deriv]
  exact ⟨hd.differentiableAt,by positivity⟩

theorem ψ_deriv (hp : p.regular) {y : ℝ} (hy : 1 < y) :
    HasDerivAt p.ψ (p.vd y * p.ψ₁ y) y := by
  have h := hasDerivAt_id' y
  have hq := hp.2.1
  have h' : 1 + p.q ≠ 0 := by intro h; apply hp.2.2.2.1; linarith
  have hv := p.v_deriv hq (zero_lt_one.trans hy)
  have hn := (sub_pos.mpr hy).ne'
  have hd := ((hv.const_mul (p.q * p.U + p.L * (1 + p.K))).add
    ((hv.const_mul (p.q * p.U)).div (h.sub_const 1) hn)).sub
    ((hv.div h (by positivity)).const_mul (p.L*p.K*p.q/(1+p.q)))
  refine hd.congr_deriv ?_
  dsimp [vd,v,ψ₁]
  field_simp
  ring

theorem ψ₁_deriv {y : ℝ} (hy : 1 < y) :
    HasDerivAt p.ψ₁ (p.vd y * p.ψ₂ y) y := by
  have h := hasDerivAt_id' y
  have hn := (sub_pos.mpr hy).ne'
  have h₁ := (hasDerivAt_const y (p.q*p.U)).div (h.sub_const 1) hn
  have h₂ := (h.const_mul p.U).div ((h.sub_const 1).pow 2) (by dsimp; positivity)
  have h₃ := (hasDerivAt_const y (p.L*p.K)).div h (by positivity)
  refine (((h₁.const_add _).add h₂).sub h₃).congr_deriv ?_
  dsimp [vd,ψ₂]
  field_simp [(p.S_pos (zero_lt_one.trans hy)).ne']
  ring

theorem ψ₂_test (hq : -1 < p.q) (hq' : p.q < 1) (hk : 1 < p.K) (hu : 0 < p.U)
    (hl : p.L ≤ 0) {y : ℝ} (hy : 1 < y) :
    0 < p.ψ₂ y ∧ DifferentiableAt ℝ p.ψ₂ y ∧ deriv p.ψ₂ y < 0 := by
  have hy' := zero_lt_one.trans hy
  have hq₁ : 0 < p.q + 1 := by linarith
  have hs := p.S_pos hy'
  have hr := sub_pos.mpr hy
  have hK : 0 ≤ -p.L * p.K := mul_nonneg (neg_nonneg.mpr hl) (zero_lt_one.trans hk).le
  let A := fun y : ℝ => 1 + 1/(y-1)
  let B := fun y : ℝ => p.q + 1 + 2/(y-1)
  let C := fun y : ℝ => p.U * A y ^ 2 * B y - p.L * p.K
  let D := p.S
  have hA : 0 < A y := by unfold A; positivity
  have hB : 0 < B y := by unfold B; positivity
  have hC : 0 < C y := by
    have hh : 0 < p.U * A y ^ 2 * B y := by positivity
    unfold C
    linarith only [hh,hK]
  have hD : 0 < D y := by unfold D; positivity
  have h (r t : ℝ) : HasDerivAt (fun y => r + t/(y-1)) (-t/(y-1)^2) y := by
    refine (((hasDerivAt_const y t).div ((hasDerivAt_id' y).sub_const 1) hr.ne').const_add
      r).congr_deriv ?_
    simp
  let C' := -(p.U * (2 * A y * B y + (A y)^2 * 2)) / (y-1)^2
  let D' := p.k * p.S y / y
  have hd : HasDerivAt D D' y := p.S_deriv hy'
  have hc : HasDerivAt C C' y := by
    refine (((((h 1 1).pow 2).const_mul p.U).mul (h (p.q+1) 2)).sub_const
      (p.L*p.K)).congr_deriv ?_
    dsimp [C', A, B]
    ring
  have hC' : C' < 0 := by
    unfold C'
    rw [neg_div,neg_lt_zero]
    positivity
  have hD' : 0 < D' := by unfold D' k; positivity
  have hψ : HasDerivAt p.ψ₂ ((C' * D y - C y * D') / D y ^ 2) y := hc.div hd hD.ne'
  rw [hψ.deriv]
  exact ⟨div_pos hC hD, hψ.differentiableAt,
    div_neg_of_neg_of_pos (sub_neg.mpr ((mul_neg_of_neg_of_pos hC' hD).trans (mul_pos hC hD')))
      (sq_pos_of_pos hD)⟩

theorem ψ₁_decr (hq : -1 < p.q) (hq' : p.q < 1) (hk : 1 < p.K)
    (hu : 0 < p.U) (hl : p.L ≤ 0) : StrictAntiOn p.ψ₁ (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun t ht => (p.ψ₁_deriv ht).continuousAt.continuousWithinAt)
  intro t ht
  have h := interior_subset ht
  rw [(p.ψ₁_deriv h).deriv]
  exact mul_neg_of_neg_of_pos (p.vd_neg (zero_lt_one.trans h)) (p.ψ₂_test hq hq' hk hu hl h).1

theorem D_ψ (hp : p.regular) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) :
    -p.D y = (p.γ - p.L) * p.F y + p.ψ y + p.V * p.S y / (y - p.K) := by
  have hq := hp.2.1
  have hs : 1 + p.q ≠ 0 := by intro h; apply hp.2.2.2.1; linarith
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  rw [p.D_eq hp (zero_lt_one.trans hy).ne' hy.ne' hn]
  unfold F ψ v
  field_simp [(sub_pos.mpr hy).ne']
  ring

theorem slope_ψ (hp : p.regular) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) :
    p.slope y = (p.γ - p.L) + p.ψ₁ y / p.f₁ y - y^2 * p.V * p.b p.K y / p.A y := by
  have hq := hp.2.1
  have ha : p.A y ≠ 0 := mul_ne_zero (sub_pos.mpr hy).ne' (sub_ne_zero.mpr hn)
  unfold slope B ψ₁ f₁ b
  field_simp [(sub_pos.mpr hy).ne']
  unfold k A
  ring

theorem means_le (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1) (hu : 0 < p.U) (hl : p.L ≤ 0)
    {i e : ℝ} (hi : 1 < i) (he : i < e) (hf : p.F i ≤ p.F e) (hψ : p.ψ e ≤ p.ψ i) :
    p.f₁ i < -p.f₁ e ∧ -p.ψ₁ e < p.ψ₁ i ∧ 0 < p.ψ₁ i := by
  have h₁ (t : ℝ) (ht : t ∈ Icc i e) : 1 < t := hi.trans_le ht.1
  have h₂ (t : ℝ) (ht : t ∈ Icc i e) : 0 < t := zero_lt_one.trans (h₁ t ht)
  have hv (t : ℝ) (ht : t ∈ Icc i e) := p.v_deriv hp.2.1 (h₂ t ht)
  have hn (t : ℝ) (ht : t ∈ Icc i e) := p.vd_neg (h₂ t ht)
  have hd : p.v e < p.v i := by
    have h : StrictAntiOn p.v (Icc i e) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
      exact fun t ht => (hv t (interior_subset ht)).deriv.symm ▸ hn t (interior_subset ht)
    exact h ⟨le_rfl,he.le⟩ ⟨he.le,le_rfl⟩ he
  have hF := endpoint_mean (f := -p.F) (b := -p.f₁) (c := -p.f₂) he hv hn
    (fun t ht => by simpa using (p.F_deriv_v hp (h₂ t ht)).neg)
    (fun t ht => by simpa using (p.f₁_deriv (h₂ t ht)).neg)
    (fun t ht => by
      have h := p.f₂_deriv hq hQ hp.1 (h₂ t ht)
      exact ⟨h.1.neg,by rw [deriv.neg]; exact neg_neg_of_pos h.2⟩)
  have hG := endpoint_mean he hv hn (fun t ht => p.ψ_deriv hp (h₁ t ht))
    (fun t ht => p.ψ₁_deriv (h₁ t ht))
    (fun t ht => (p.ψ₂_test hq hQ hp.1 hu hl (h₁ t ht)).2)
  simp only [Pi.neg_apply] at hF
  have ha : 0 < -p.f₁ i + -p.f₁ e := pos_of_mul_pos_left (by linarith only [hf,hF]) (sub_nonneg.mpr hd.le)
  have hb : 0 < p.ψ₁ i + p.ψ₁ e := pos_of_mul_pos_left (by linarith only [hψ,hG]) (sub_nonneg.mpr hd.le)
  have hc := p.ψ₁_decr hq hQ hp.1 hu hl hi (hi.trans he) he
  exact ⟨by linarith, by linarith, by linarith⟩


theorem means (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1) (hu : 0 < p.U) (hl : p.L ≤ 0)
    {i e : ℝ} (hi : 1 < i) (he : i < e) (hf : p.F i ≤ p.F e) (hψ : p.ψ e < p.ψ i) :
    p.f₁ i < -p.f₁ e ∧ -p.ψ₁ e < p.ψ₁ i ∧ 0 < p.ψ₁ i :=
  p.means_le hp hq hQ hu hl hi he hf hψ.le

theorem high_test_general (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1) (hu : 0 < p.U)
    (hv : 0 < p.V) (hl : p.L ≤ 0) {i e : ℝ} (hi : i ∈ Ioo 1 p.K) (he : p.K < e)
    (hf : p.F i ≤ p.F e) (hd : p.D i ≤ p.D e)
    (hH : 0 < p.γ - p.L) (hB : ∀ t, 1 < t → t ≤ e → t ≠ p.K → 0 < p.b p.K t) :
    p.slope e < p.slope i ∧ ∀ t ∈ Ioc 1 i, 0 < p.slope t := by
  have he' := hp.1.trans he
  have hi' := zero_lt_one.trans hi.1
  have he'' := zero_lt_one.trans he'
  have hψ : p.ψ e < p.ψ i := by
    have h₁ := div_pos (mul_pos hv (p.S_pos he'')) (sub_pos.mpr he)
    have h₂ := div_neg_of_pos_of_neg (mul_pos hv (p.S_pos hi')) (sub_neg.mpr hi.2)
    have h₃ := mul_le_mul_of_nonneg_left hf hH.le
    linarith only [hd,h₁,h₂,h₃,p.D_ψ hp hi.1 hi.2.ne,p.D_ψ hp he' he.ne']
  obtain ⟨ha,hb,hc⟩ := p.means hp hq hQ hu hl hi.1 (hi.2.trans he) hf hψ
  have hfi (t : ℝ) (ht : t ∈ Ioo 1 p.K) : 0 < p.f₁ t :=
    div_pos (neg_pos.mpr (p.A_middle ht)) (zero_lt_one.trans ht.1)
  have hfe : 0 < -p.f₁ e := (hfi i hi).trans ha
  have hdiv : p.ψ₁ e / p.f₁ e < p.ψ₁ i / p.f₁ i := by
    rw [← neg_div_neg_eq (p.ψ₁ e)]
    exact (div_lt_div_of_pos_right hb hfe).trans_le
      (div_le_div_of_nonneg_left hc.le (hfi i hi) ha.le)
  have hh (t : ℝ) (ht : 1 < t) (hle : t ≤ e) (hn : t ≠ p.K) : 0 < t^2 * p.V * p.b p.K t := by
    have h := hB t ht hle hn
    positivity
  have h₁ := div_pos (hh e he' le_rfl he.ne') (p.A_high hp.1 he)
  have h₂ := div_neg_of_pos_of_neg (hh i hi.1 (hi.2.trans he).le hi.2.ne) (p.A_middle hi)
  constructor
  · rw [p.slope_ψ hp he' he.ne',p.slope_ψ hp hi.1 hi.2.ne]
    linarith only [hdiv,h₁,h₂]
  intro t ht
  have ht' : t ∈ Ioo 1 p.K := ⟨ht.1,ht.2.trans_lt hi.2⟩
  have h₃ := div_neg_of_pos_of_neg (hh t ht.1 (ht'.2.trans he).le ht'.2.ne) (p.A_middle ht')
  have hpos := hc.trans_le ((p.ψ₁_decr hq hQ hp.1 hu hl).antitoneOn ht.1 hi.1 ht.2)
  have h₄ := div_pos hpos (hfi t ht')
  rw [p.slope_ψ hp ht.1 ht'.2.ne]
  linarith only [hH,h₃,h₄]

theorem high_test (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1) (hu : 0 < p.U)
    (hv : 0 < p.V) (hl : p.L ≤ 0) {i e : ℝ} (hi : i ∈ Ioo 1 p.K) (he : p.K < e)
    (hf : p.F i ≤ p.F e) (hd : p.D i ≤ p.D e) :
    p.slope e < p.slope i ∧ ∀ t ∈ Ioc 1 i, 0 < p.slope t :=
  p.high_test_general hp (by linarith) hQ hu hv hl hi he hf hd
    (sub_pos.mpr (hl.trans_lt (p.γ_pos hq)))
    (fun _ h _ hn => p.b_pos hq hQ (zero_lt_one.trans h) (zero_lt_one.trans hp.1) hn)

/-- Proposition 6.8, including the case of arbitrary residues at
negative corrected coefficient, applies to every periodic graph. -/
theorem Graph.middle_attracts {p : DoubleParams} {m : ℝ} (g : Graph p m)
    (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1) (hm : m ∈ Ioo 1 p.K)
    (h : (0 ≤ p.U ∧ 0 ≤ p.V) ∨ p.L ≤ 0) : g.exponent < 0 := by
  rcases le_or_gt p.L 0 with hl | hl
  · have hu := g.middle_U_pos hp hq hQ hm hl
    have hv := g.middle_V_pos hp hq hQ hm hl
    apply g.exponent_neg hp.1 (fun _ h => h.attracts_pos hp hq hQ hm.1 hv.le)
    intro c hh
    apply hh.restricted hp hm.2
    intro z hz u huc hf hd
    obtain ⟨h₁,h₂⟩ := p.high_test hp hq hQ hu hv hl
      ⟨hh.floor.trans_lt huc.1,huc.2⟩ hz.1 hf hd
    exact ⟨h₁,fun t ht => h₂ t ⟨hh.floor.trans_lt ht.1,ht.2⟩⟩
  · obtain ⟨hu,hv⟩ := h.resolve_right hl.not_ge
    exact g.exponent_neg hp.1 (fun _ h => h.attracts_pos hp hq hQ hm.1 hv)
      (fun _ h => h.attracts_pos hp hq hQ hm.2 hu hl.le)

theorem straddle_unique (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    {a : Plane} (hm : a.2 ∈ Ioo 1 p.K) (h : (0 ≤ p.U ∧ 0 ≤ p.V) ∨ p.L ≤ 0) :
    (p.field.nest a).Subsingleton := by
  apply p.unique_of_sign hp (zero_lt_one.trans hm.1) (-1)
  intro g _
  rw [neg_one_mul,neg_pos]
  exact g.middle_attracts hp hq hQ hm h

/-- In the one-direction regime the affine slope exceeds a quarter. -/
theorem corrected_gt (hp : p.regular) (hl : p.L < -(1 / (4 * (1 + 2*p.q)^2))) :
    1 / 4 < p.γ - p.L := by
  have he : p.γ = 1/4 - 1/(4 * (1+2*p.q)^2) := by
    unfold γ
    generalize hP : 1 + 2 * p.q = t
    have hn : t ≠ 0 := hP ▸ hp.2.2.2.2
    field_simp
    rw [← hP]
    ring
  rw [he]
  linarith only [hl]

theorem Graph.b_large_pos {p : DoubleParams} {m : ℝ} (g : Graph p m) (hc : g.capped)
    (hq : p.q < 0) {t : ℝ} (ht : t ≤ g.h) (hn : t ≠ p.K) : 0 < p.b p.K t := by
  have hh := (mul_le_mul_of_nonneg_left ht (neg_nonneg.mpr hq.le)).trans_lt (hc hq)
  refine div_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  unfold k
  linarith only [hh]

/-- The attracting case of the small negative index lemma of §7.3. -/
theorem Graph.small_middle_attracts {p : DoubleParams} {m : ℝ} (g : Graph p m)
    (hc : g.capped) (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 0) (hm : m ∈ Ioo 1 p.K)
    (hu : 0 < p.U) (hl : p.L ≤ 0) (hH : 0 < p.γ - p.L) : g.exponent < 0 := by
  apply g.exponent_neg hp.1 (fun _ h => h.secondary hp hQ hl hm.1)
  intro c hh
  have hv := g.V_pos hp.1 hm.2 hh.stop.le
  apply hh.restricted hp hm.2
  intro z hz u huc hf hd
  obtain ⟨h₁,h₂⟩ := p.high_test_general hp hq (hQ.trans zero_lt_one) hu hv hl
    ⟨hh.floor.trans_lt huc.1,huc.2⟩ hz.1 hf hd hH
    (fun t _ ht hn => g.b_large_pos hc hQ (ht.trans hz.2.le) hn)
  exact ⟨h₁,fun t ht => h₂ t ⟨hh.floor.trans_lt ht.1,ht.2⟩⟩

theorem small_middle_unique (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 0)
    (hl : p.L < -(1 / (4 * (1 + 2*p.q)^2))) (hu : 0 < p.U)
    {a : Plane} (hm : a.2 ∈ Ioo 1 p.K) : (p.field.nest a).Subsingleton := by
  have hL : p.L ≤ 0 := hl.le.trans (neg_nonpos.mpr (by positivity))
  apply p.unique_of_sign hp (zero_lt_one.trans hm.1) (-1)
  intro g hc
  rw [neg_one_mul,neg_pos]
  exact g.small_middle_attracts hc hp hq hQ hm hu hL
    ((by norm_num : (0 : ℝ) < 1/4).trans (p.corrected_gt hp hl))

end FourCycles.DoubleParams
