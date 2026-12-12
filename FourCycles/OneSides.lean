module

public import FourCycles.IndefiniteSides

@[expose] public section

/-!
# Proposition 11.14. Opposite damping zeros with one real direction

We use both occupied nests throughout. Reflection and the matched force
identities leave only q < 0, with α < 0 < β on each side. These extra
residue signs simplify the dilation test of Lemma 7.3. The case q = -1
is included using the logarithmic height and a constant term in the force.
-/

namespace FourCycles
open Excursion Set
noncomputable section

namespace Params

theorem flipped_oneDirection (p : Params) (h : p.oneDirection) : p.flipped.oneDirection :=
  ⟨one_div_pos.mpr h.1, h.2⟩

end Params

namespace One
open Saddle

variable (p : Params)

theorem den (h : p.oneDirection) : p.k ≠ 0 ∧ p.q ≠ 0 ∧ 1 + 2 * p.q ≠ 0 := by
  rcases h.2.1 with hq | hq <;> unfold Params.k <;>
    exact ⟨by linarith, by linarith, by intro he; apply h.2.2.1; linarith⟩

theorem theta_sign (h : p.oneDirection) : p.k * p.θ < 0 := by
  have he := p.gamma_lt_quarter (den p h).2.2
  rw [theta_eq, mul_add, mul_div_cancel₀ _ (den p h).1]
  linarith only [he, h.2.2.2]

def V (y : ℝ) := if p.q = -1 then p.A else p.γ * F p y

theorem force (h : p.oneDirection) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    W p y = -V p y - p.θ * S p y + p.β * J p y + p.α * pole p y := by
  obtain ⟨hk, hq, hd⟩ := den p h
  by_cases hr : p.q = -1
  · have hs : S p y = y ^ 2 := by norm_num [S, Params.k, hr, Real.rpow_two]
    rw [V, ite_eq_left hr]
    unfold W J pole
    rw [p.R_expand hy.ne', p.interpolate_j h.1 hd, p.interpolate_e h.1 hd, theta_eq, hs]
    norm_num [Params.γ, Params.t, hr]
    field_simp
    ring
  · rw [V, ite_eq_right hr, ← neg_mul]
    exact force_regular p h.1 hk hq (by intro he; apply hr; linarith) hd hy hne

theorem V_deriv (h : p.oneDirection) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (V p) (-p.γ * heightD p y) y := by
  obtain ⟨hk, hq, _⟩ := den p h
  by_cases hr : p.q = -1
  · have he : V p = fun _ => p.A := by funext t; simp [V, hr]
    rw [he, show p.γ = 0 by simp [Params.γ, hr]]
    simpa only [neg_zero, zero_mul] using hasDerivAt_const y p.A
  · have he : V p = fun t => p.γ * F p t := by funext t; simp [V, hr]
    rw [he, neg_mul, ← mul_neg]
    exact (F_deriv_regular p hk hq (by intro he; apply hr; linarith) hy).const_mul p.γ

theorem W_deriv (h : p.oneDirection) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    HasDerivAt (W p) (slope p y * heightD p y) y := by
  have hd := (((V_deriv p h hy).neg.sub ((S_deriv p hy).const_mul p.θ)).add
    ((J_deriv p hy).const_mul p.β)).add ((pole_deriv p hy hne).const_mul p.α)
  have he : W p =ᶠ[nhds y]
      (fun x => -V p x - p.θ * S p x + p.β * J p x + p.α * pole p x) := by
    filter_upwards [eventually_gt_nhds hy, eventually_ne_nhds hne] with x hx hx'
    exact force p h hx hx'
  convert! hd.congr_of_eventuallyEq he using 1
  rw [Saddle.slope, add_mul, div_mul_cancel₀ _ (heightD_ne p hy hne)]
  unfold regularD
  ring

theorem V_eq {l n : ℝ} (he : height p l = height p n) : V p l = V p n := by
  unfold V
  split
  · rfl
  · rw [height_eq p ‹_›] at he
    congr 1
    linarith only [he]

theorem force_eq (h : p.oneDirection) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (he : height p l = height p n) (hw : W p l = W p n) :
    -p.θ * (S p n - S p l) + p.β * (J p n - J p l) + p.α * (pole p n - pole p l) = 0 := by
  rw [force p h hl hlA.ne, force p h (h.1.trans hAn) hAn.ne', V_eq p he] at hw
  linarith only [hw]

theorem J_pos {y : ℝ} (hy : 0 < y) : 0 < J p y := div_pos (S_pos p hy) (by linarith)
theorem pole_left {y : ℝ} (hy : 0 < y) (hA : y < p.A) : pole p y < 0 :=
  div_neg_of_pos_of_neg (S_pos p hy) (sub_neg.mpr hA)
theorem pole_right (hA : 0 < p.A) {y : ℝ} (hy : p.A < y) : J p y < pole p y :=
  div_lt_div_of_pos_left (S_pos p (hA.trans hy)) (sub_pos.mpr hy) (by linarith)

theorem Jd_pos (hq : p.q < 0) {y : ℝ} (hy : 0 < y) : 0 < Jd p y := by
  have := S_pos p hy
  have hk : 0 < p.k - p.q * y := by unfold Params.k; linarith [mul_neg_of_neg_of_pos hq hy]
  unfold Jd
  positivity

theorem J_mono (hq : p.q < 0) {l n : ℝ} (hl : 0 < l) (hln : l < n) : J p l < J p n := by
  apply rises hln (fun x hx => (J_deriv p (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
  intro x hx
  rw [(J_deriv p (hl.trans hx.1)).deriv]
  exact Jd_pos p hq (hl.trans hx.1)

theorem sum_neg (h : p.oneDirection) (hq : p.q < 0) (ha : 0 ≤ p.α) (hm : matched p) :
    p.α + p.β < 0 := by
  obtain ⟨l, n, hl, hlA, hAn, he, hw⟩ := hm.1
  have hk : 0 < p.k := by unfold Params.k; linarith
  have hθ := neg_of_mul_neg_right (theta_sign p h) hk.le
  have hln := hlA.trans hAn
  have hd := sub_pos.mpr (J_mono p hq hl hln)
  have hs : 0 < S p n - S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le hln hk)
  have hT : J p n - J p l < pole p n - pole p l := by
    linarith only [J_pos p hl, pole_left p hl hlA, pole_right p h.1 hAn]
  apply neg_of_mul_neg_left _ hd.le
  linarith only [force_eq p h hl hlA hAn he hw, mul_le_mul_of_nonneg_left hT.le ha,
    mul_pos (neg_pos.mpr hθ) hs]

theorem two_sources (h : p.oneDirection) (hq : p.q < 0) (hl : matched p) (hr : matched p.flipped) :
    (p.α < 0 ∧ 0 < p.β) ∧ (p.flipped.α < 0 ∧ 0 < p.flipped.β) := by
  have hf := p.flipped_oneDirection h
  obtain ⟨ha, hb⟩ := p.flipped_residues h.1
  have hw : p.α < 0 := by
    by_contra! hh
    have hsum := sum_neg p h hq hh hl
    have hβ : p.β < 0 := by linarith
    have hfp : 0 < p.flipped.α := by rw [ha]; exact div_pos (neg_pos.mpr hβ) h.1
    have hs := sum_neg p.flipped hf hq hfp.le hr
    rw [ha, hb, ← add_div, div_lt_iff₀ h.1] at hs
    linarith only [hs, hsum]
  have hfb : 0 < p.flipped.β := by rw [hb]; exact div_pos (neg_pos.mpr hw) h.1
  have hfa : p.flipped.α < 0 := by
    by_contra! hh
    linarith only [sum_neg p.flipped hf hq hh hr, hh, hfb]
  refine ⟨⟨hw, ?_⟩, hfa, hfb⟩
  rw [ha, div_lt_iff₀ h.1] at hfa
  linarith only [hfa]

private theorem K_identity (h : p.oneDirection) {y : ℝ} (hy : 0 < y) (hq' : 1 + p.q ≠ 0) :
    K p y = 1 / (p.q * (p.q - 1)) + 1 / (p.q * (1 + p.q) * y) +
      (y - p.A) * (1 / (p.q * y) + 1 / ((1 + p.q) * y ^ 2)) := by
  obtain ⟨hk, hq, _⟩ := den p h
  have hx : p.q - 1 ≠ 0 := by intro he; apply hk; unfold Params.k; linarith
  unfold K
  field_simp
  unfold Params.k
  ring

theorem F_pos_right (h : p.oneDirection) (hq : 1 < p.q) {y : ℝ} (hy : p.A < y) :
    0 < F p y := by
  have hy' := h.1.trans hy
  have hq' := sub_pos.mpr hq
  have hA := sub_pos.mpr hy
  apply mul_pos (S_pos p hy')
  rw [K_identity p h hy' (by linarith)]
  positivity

theorem F_pos_left (h : p.oneDirection) (hq : p.q < -1) {y : ℝ} (hy : 0 < y) (hy' : y < p.A) :
    0 < F p y := by
  have hq' : 1 + p.q < 0 := by linarith
  have hq₀ : p.q < 0 := by linarith
  apply mul_pos (S_pos p hy)
  rw [K_identity p h hy hq'.ne]
  have h₁ := mul_pos_of_neg_of_neg hq₀ (show p.q - 1 < 0 by linarith)
  have h₂ := mul_pos_of_neg_of_neg hq₀ hq'
  have h₃ := mul_neg_of_neg_of_pos hq₀ hy
  have h₄ := mul_neg_of_neg_of_pos hq' (sq_pos_of_pos hy)
  exact add_pos (by positivity) (mul_pos_of_neg_of_neg (sub_neg.mpr hy')
    (add_neg (one_div_neg.mpr h₃) (one_div_neg.mpr h₄)))

theorem force_j (h : p.oneDirection) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    W p y + V p y = (p.β - p.θ * (1 + y)) * J p y + p.α * pole p y := by
  rw [force p h hy hne]
  unfold J
  field_simp
  ring

/-- For q > 1 a matched pair on one side has both residues positive.
Reflection precludes a second occupied side. -/
theorem high_index (h : p.oneDirection) (hq : 1 < p.q) (z : Flights p) :
    0 < p.α ∧ 0 < p.β := by
  obtain ⟨x, hx, hw⟩ := z.common.equal_force
  have hi : x ∈ Ioc 0 z.i.h := ⟨hx.1, hx.2.le.trans (min_le_right _ _)⟩
  have he : x ∈ Ioc 0 z.e.h := ⟨hx.1, hx.2.le.trans (min_le_left _ _)⟩
  let l := z.l x
  let n := z.n x
  have hl : 0 < l := (z.left x hi).1
  have hlA : l < p.A := (z.left x hi).2.1
  have hAn : p.A < n := (z.right x he).1
  change W p n = W p l at hw
  have hh : height p l = height p n := ((z.left x hi).2.2).trans (z.right x he).2.symm
  have hln := hlA.trans hAn
  have hn := hl.trans hln
  have hk : p.k < 0 := sub_neg.mpr hq
  have ht : 0 < p.θ := pos_of_mul_neg_right (theta_sign p h) hk.le
  have hs : S p n < S p l := Real.rpow_lt_rpow_of_neg hl hln hk
  have hj : J p n < J p l := by
    unfold J
    exact (div_lt_div_of_pos_right hs (by linarith)).trans
      (div_lt_div_of_pos_left (S_pos p hl) (by linarith) (by linarith))
  have hpl := pole_left p hl hlA
  have hpr := (J_pos p hn).trans (pole_right p h.1 hAn)
  have ha : 0 < p.α := by
    by_contra! ha
    have hp : 0 < W p l := z.restoring_left ha x hi
    have hv : 0 < V p n := by
      rw [V, ite_eq_right (by linarith : p.q ≠ -1)]
      have := F_pos_right p h hq hAn
      have : p.t ≠ 0 := inv_ne_zero (den p h).2.2
      unfold Params.γ
      positivity
    have hl' := force_j p h hl hlA.ne
    have hn' := force_j p h hn hAn.ne'
    rw [V_eq p hh] at hl'
    have h₁ : 0 < p.β - p.θ * (1 + n) := by
      apply pos_of_mul_pos_left _ (J_pos p hn).le
      linarith only [hn', hw, hp, hv, mul_nonpos_of_nonpos_of_nonneg ha hpr.le]
    have h₂ := mul_lt_mul_of_pos_left hj h₁
    have h₃ := mul_pos (mul_pos ht (sub_pos.mpr hln)) (J_pos p hl)
    linarith only [hn', hl', h₂, h₃, hw, mul_nonpos_of_nonpos_of_nonneg ha hpr.le,
      mul_nonneg_of_nonpos_of_nonpos ha hpl.le]
  refine ⟨ha, ?_⟩
  apply pos_of_mul_neg_left _ (sub_nonpos.mpr hj.le)
  linarith only [force_eq p h hl hlA hAn hh hw.symm, mul_neg_of_pos_of_neg ht (sub_neg.mpr hs),
    mul_pos ha (sub_pos.mpr (hpl.trans hpr))]

private theorem V_pos (h : p.oneDirection) (hq : p.q < 0) {l n : ℝ}
    (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) (he : height p n ≤ height p l)
    (hbad : p.k * p.A + p.q * n < 0) : 0 < V p n := by
  have hA := h.1
  have hn := hA.trans hAn
  have ht : p.t ≠ 0 := inv_ne_zero (den p h).2.2
  rcases lt_trichotomy p.q (-1) with hq' | hq' | hq'
  · rw [V, ite_eq_right hq'.ne]
    rw [height_eq p hq'.ne] at he
    have hF : 0 < F p n := by linarith only [F_pos_left p h hq' hl hlA, he]
    exact mul_pos (mul_pos (mul_pos_of_neg_of_neg hq (by linarith)) (sq_pos_of_ne_zero ht)) hF
  · rw [V, ite_eq_left hq']
    exact hA
  · rw [V, ite_eq_right hq'.ne']
    have hk : 0 < p.k := by unfold Params.k; linarith
    have hq'' : 0 < 1 + p.q := by linarith
    have hγ : p.γ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq hq'') (sq_pos_of_ne_zero ht)
    have he' : K p n = -(p.k * p.A + p.q * n) / (p.k * p.q * n) + 1 / (p.q * n) -
        p.A / ((1 + p.q) * n ^ 2) := by
      unfold K
      field_simp [hq.ne]
      ring
    have hK : K p n < 0 := by
      rw [he']
      have h₁ := div_neg_of_pos_of_neg (neg_pos.mpr hbad)
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hq) hn)
      have h₂ := one_div_neg.mpr (mul_neg_of_neg_of_pos hq hn)
      have h₃ := div_pos hA (mul_pos hq'' (sq_pos_of_pos hn))
      linarith only [h₁, h₂, h₃]
    exact mul_pos_of_neg_of_neg hγ (mul_neg_of_pos_of_neg (S_pos p hn) hK)

private theorem low_regular (h : p.oneDirection) (hq : p.q < 0) (ha : p.α < 0) (hb : 0 < p.β)
    {y : ℝ} (hy : 0 < y) (hy' : 0 ≤ p.k * p.A + p.q * y) : 0 < regularD p y := by
  have hk : 0 < p.k := by unfold Params.k; linarith
  have hθ := neg_of_mul_neg_right (theta_sign p h) hk.le
  have hs := S_pos p hy
  have hp : poleD p y ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hy') (by positivity)
  exact add_pos_of_pos_of_nonneg
    (add_pos (mul_pos (neg_pos.mpr hθ) (show 0 < Sd p y by unfold Sd; positivity))
      (mul_pos hb (Jd_pos p hq hy))) (mul_nonneg_of_nonpos_of_nonpos ha.le hp)

theorem high_regular (h : p.oneDirection) (hq : p.q < 0) (ha : p.α < 0)
    {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) (hv : 0 < V p y) (hw : 0 < W p y) :
    0 < regularD p y := by
  have hk : 0 < p.k := by unfold Params.k; linarith
  have hθ := neg_of_mul_neg_right (theta_sign p h) hk.le
  have hs := S_pos p hy
  have hj := J_pos p hy
  have hA := h.1
  have hne' := sub_ne_zero.mpr hne
  have hid : regularD p y =
      Jd p y / J p y * (W p y + V p y) - p.θ * J p y -
        p.α * ((1 + p.A) * J p y / (y - p.A) ^ 2) := by
    rw [force p h hy hne]
    unfold regularD Jd J pole poleD Sd
    field_simp
    unfold Params.k
    ring
  rw [hid]
  have hc : 0 < (1 + p.A) * J p y / (y - p.A) ^ 2 := by positivity
  linarith only [mul_pos (div_pos (Jd_pos p hq hy) hj) (add_pos hw hv),
    mul_neg_of_neg_of_pos hθ hj, mul_neg_of_neg_of_pos ha hc]

/-- With two occupied sides it suffices to compare against the constant
γ. Heights need only be ordered, as required in the dilation test. -/
theorem slope_order (h : p.oneDirection) (hq : p.q < 0) (ha : p.α < 0) (hb : 0 < p.β)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (he : height p n ≤ height p l) (hw : 0 < W p n) :
    Saddle.slope p l < p.γ ∧ p.γ < Saddle.slope p n := by
  have hn := h.1.trans hAn
  have hl' : 0 < regularD p l := by
    apply low_regular p h hq ha hb hl
    unfold Params.k
    linarith only [mul_pos_of_neg_of_neg hq (sub_neg.mpr hlA), h.1]
  have hn' : 0 < regularD p n := by
    rcases le_or_gt 0 (p.k * p.A + p.q * n) with hh | hh
    · exact low_regular p h hq ha hb hn hh
    · exact high_regular p h hq ha hn hAn.ne' (V_pos p h hq hl hlA hAn he hh) hw
  have h₁ : heightD p l < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hlA) (by positivity)) (S_pos p hl)) (by positivity)
  have h₂ : 0 < heightD p n := by
    have := S_pos p hn
    have := sub_pos.mpr hAn
    unfold heightD
    positivity
  unfold Saddle.slope
  exact ⟨add_lt_of_neg_right _ (div_neg_of_pos_of_neg hl' h₁),
    lt_add_of_pos_right _ (div_pos hn' h₂)⟩

theorem duration_order (h : p.oneDirection) (hq : p.q < 0)
    (ha : p.α < 0) (hb : 0 < p.β) (z : Flights p) : z.e.duration < z.i.duration := by
  have hd₁ (t : ℝ) (ht : t ∈ Ioc 0 z.i.h) : HasDerivAt (W p ∘ z.l) (Saddle.slope p (z.l t)) t := by
    obtain ⟨hy, hA, _⟩ := z.left t ht
    have hd := (W_deriv p h hy hA.ne).comp t (z.l_deriv t ht)
    rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne), mul_one] at hd
  have hd₂ (t : ℝ) (ht : t ∈ Ioc 0 z.e.h) : HasDerivAt (W p ∘ z.n) (Saddle.slope p (z.n t)) t := by
    have hA := (z.right t ht).1
    have hy := h.1.trans hA
    have hd := (W_deriv p h hy hA.ne').comp t (z.n_deriv t ht)
    rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne'), mul_one] at hd
  have hs : Slopes z.i z.e := by
    refine ⟨z.restoring_left ha.le, fun t ht => (hd₁ t ht).differentiableAt,
      fun t ht => (hd₂ t ht).differentiableAt, ?_⟩
    intro s hs t ht hst hw
    rw [(hd₁ t ht).deriv, (hd₂ s hs).deriv]
    obtain ⟨hl, hlA, hht⟩ := z.left t ht
    obtain ⟨hAn, hhs⟩ := z.right s hs
    obtain ⟨h₁, h₂⟩ := slope_order p h hq ha hb hl hlA hAn (by rwa [hht, hhs]) hw
    exact h₁.trans h₂
  exact hs.duration_order z.common.symm

theorem unique (h : p.oneDirection) (hq : p.q < 0) (ha : p.α < 0) (hb : 0 < p.β)
    {m : Plane} (s : RegularNest p m) : (p.field.nest m).Subsingleton := by
  intro Γ hΓ Γ' hΓ'
  by_contra! hn
  obtain ⟨u⟩ := s.between Γ hΓ Γ' hΓ' hn
  have hc (x : ℝ) (hx : x ∈ Icc u.a u.b) (hz : (-u.D) x = 0) : 0 < deriv (-u.D) x := by
    obtain ⟨z, he⟩ := u.multiplier x hx (neg_eq_zero.mp hz)
    rw [(u.smooth x hx).hasDerivAt.neg.deriv, he, neg_pos, sub_neg, ← Real.exp_zero,
      Real.exp_lt_exp, sub_neg]
    exact duration_order p h hq ha hb z
  have hh := upcross u.ab (fun x hx => (u.smooth x hx).neg) hc (by simp [u.Da])
  simp [u.Db] at hh

end One

/-- The common saddle chart and the two regular nest descriptions.
Only the two cardinality equalities are needed from the original
change of coordinates. -/
structure OneSides (N₁ N₂ : Set Orbit) where
  p : Params
  upper : Plane
  lower : Plane
  hp : p.oneDirection
  h₁ : N₁.encard = (p.field.nest upper).encard
  h₂ : N₂.encard = (p.field.nest lower).encard
  up : Saddle.RegularNest p upper
  down : Saddle.RegularNest p.flipped (p.flipPoint lower)

/-- One-direction case of Proposition 11.14. -/
theorem OneSides.singleton {N₁ N₂ : Set Orbit} (s : OneSides N₁ N₂)
    (h₁ : N₁.Nonempty) (h₂ : N₂.Nonempty) : N₁.encard = 1 ∧ N₂.encard = 1 := by
  have he : N₂.encard = (s.p.flipped.field.nest (s.p.flipPoint s.lower)).encard :=
    s.h₂.trans ((s.p.flipConjugacy s.hp.1.ne').nest_count s.lower)
  have hm₁ := encard_pos.mp (s.h₁ ▸ encard_pos.mpr h₁)
  have hm₂ := encard_pos.mp (he ▸ encard_pos.mpr h₂)
  have hf := s.p.flipped_oneDirection s.hp
  have hq : s.p.q < 0 := by
    rcases s.hp.2.1 with h | h
    · exact h
    obtain ⟨Γ, hΓ⟩ := hm₁
    obtain ⟨Γ', hΓ'⟩ := hm₂
    obtain ⟨z⟩ := s.up.flight Γ hΓ
    obtain ⟨z'⟩ := s.down.flight Γ' hΓ'
    have hb := (One.high_index s.p s.hp h z).2
    have ha := (One.high_index s.p.flipped hf h z').1
    rw [(s.p.flipped_residues s.hp.1).1, div_pos_iff_of_pos_right s.hp.1, neg_pos] at ha
    exact (hb.not_ge ha.le).elim
  obtain ⟨⟨hα, hβ⟩, hα', hβ'⟩ := One.two_sources s.p s.hp hq
    (s.up.matched hm₁) (s.down.matched hm₂)
  have hs₁ := One.unique s.p s.hp hq hα hβ s.up
  have hs₂ := One.unique s.p.flipped hf hq hα' hβ' s.down
  rw [s.h₁, he]
  obtain ⟨a, ha⟩ := hm₁
  obtain ⟨b, hb⟩ := hm₂
  rw [hs₁.eq_singleton_of_mem ha, hs₂.eq_singleton_of_mem hb]
  simp

end
end FourCycles
