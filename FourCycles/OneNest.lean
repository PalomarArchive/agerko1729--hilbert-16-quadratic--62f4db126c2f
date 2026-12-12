module

public import FourCycles.OneSides
public import FourCycles.SaddleHeight

@[expose] public section

/-!
# Lemma 7.3. One occupied nest with opposite damping zeros

When q < -1 or q > 1, the primitive has a known sign up to
the height at which the forces are compared. In the interval
[-1,-1/2) a rational normalization of the force is strictly
increasing apart from the pole. Both arguments apply to one nest
without any assumption on the other side.
-/

namespace FourCycles
open Set Excursion
noncomputable section

namespace Saddle

/-- A common strict stability throughout a regular nest excludes a
second periodic orbit. -/
theorem RegularNest.of_duration {p : Params} {m : Plane} (s : RegularNest p m)
    (h : (∀ z : Flights p, z.i.duration < z.e.duration) ∨
      (∀ z : Flights p, z.e.duration < z.i.duration)) : (p.field.nest m).Subsingleton := by
  intro Γ hΓ Γ' hΓ'
  by_contra! hn
  obtain ⟨u⟩ := s.between Γ hΓ Γ' hΓ' hn
  rcases h with h | h
  · have hc (x : ℝ) (hx : x ∈ Icc u.a u.b) (hz : u.D x = 0) : 0 < deriv u.D x := by
      obtain ⟨z, he⟩ := u.multiplier x hx hz
      rw [he, sub_pos, ← Real.exp_zero, Real.exp_lt_exp, sub_pos]
      exact h z
    have hh := upcross u.ab u.smooth hc u.Da.ge
    rw [u.Db] at hh
    exact lt_irrefl _ hh
  · have hc (x : ℝ) (hx : x ∈ Icc u.a u.b) (hz : (-u.D) x = 0) : 0 < deriv (-u.D) x := by
      obtain ⟨z, he⟩ := u.multiplier x hx (neg_eq_zero.mp hz)
      rw [(u.smooth x hx).hasDerivAt.neg.deriv, he, neg_pos, sub_neg, ← Real.exp_zero,
        Real.exp_lt_exp, sub_neg]
      exact h z
    have hh := upcross u.ab (fun x hx => (u.smooth x hx).neg) hc (by simp [u.Da])
    simp [u.Db] at hh

end Saddle
namespace One
open Saddle

variable {p : Params}

theorem left_deriv (h : p.oneDirection) (z : Flights p) {t : ℝ} (ht : t ∈ Ioc 0 z.i.h) :
    HasDerivAt (W p ∘ z.l) (Saddle.slope p (z.l t)) t := by
  obtain ⟨hy, hA, _⟩ := z.left t ht
  have hd := (W_deriv p h hy hA.ne).comp t (z.l_deriv t ht)
  rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne), mul_one] at hd

theorem right_deriv (h : p.oneDirection) (z : Flights p) {t : ℝ} (ht : t ∈ Ioc 0 z.e.h) :
    HasDerivAt (W p ∘ z.n) (Saddle.slope p (z.n t)) t := by
  have hA := (z.right t ht).1
  have hy := h.1.trans hA
  have hd := (W_deriv p h hy hA.ne').comp t (z.n_deriv t ht)
  rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne'), mul_one] at hd

/-- A matched equal-height pair with strictly positive forces. -/
theorem positive_pair (z : Flights p) :
    ∃ l n, 0 < l ∧ l < p.A ∧ p.A < n ∧ height p l = height p n ∧
      W p l = W p n ∧ 0 < W p l := by
  obtain ⟨x, hx, he⟩ := z.common.equal_force
  have hi : x ∈ Ioc 0 z.i.h := ⟨hx.1, hx.2.le.trans (min_le_right _ _)⟩
  have hn : x ∈ Ioc 0 z.e.h := ⟨hx.1, hx.2.le.trans (min_le_left _ _)⟩
  change W p (z.n x) = W p (z.l x) at he
  refine ⟨z.l x, z.n x, (z.left _ hi).1, (z.left _ hi).2.1, (z.right _ hn).1,
    ((z.left _ hi).2.2).trans (z.right _ hn).2.symm, he.symm, ?_⟩
  rcases le_or_gt p.α 0 with h | h
  · exact z.restoring_left h _ hi
  · rw [← he]
    exact z.restoring h _ hn

theorem high_regular_neg (h : p.oneDirection) (hq : 1 < p.q) (ha : 0 < p.α)
    {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) (hv : 0 < V p y) (hw : 0 < W p y) :
    regularD p y < 0 := by
  have hk : p.k < 0 := sub_neg.mpr hq
  have hθ := pos_of_mul_neg_right (theta_sign p h) hk.le
  have hs := S_pos p hy
  have hj := J_pos p hy
  have hA := h.1
  have hne' := sub_ne_zero.mpr hne
  have hd : Jd p y < 0 := by
    apply div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs ?_) (by positivity)
    linarith only [hk, mul_pos (by linarith : 0 < p.q) hy]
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
  linarith only [mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hd hj) (add_pos hw hv),
    mul_pos hθ hj, mul_pos ha hc]

theorem high_duration (h : p.oneDirection) (hq : 1 < p.q) (z : Flights p) :
    z.i.duration < z.e.duration := by
  have ha := (high_index p h hq z).1
  have hv : 0 < p.γ := by
    have : p.t ≠ 0 := inv_ne_zero (den p h).2.2
    unfold Params.γ
    positivity
  have hne : p.q ≠ -1 := by linarith
  have hs : Slopes z.e z.i := by
    refine ⟨z.restoring ha, fun _ ht => (right_deriv h z ht).differentiableAt,
      fun _ ht => (left_deriv h z ht).differentiableAt, ?_⟩
    intro s hs t ht hst hw
    rw [(left_deriv h z hs).deriv, (right_deriv h z ht).deriv]
    obtain ⟨hl, hlA, hhs⟩ := z.left s hs
    obtain ⟨hAn, hht⟩ := z.right t ht
    have hn := h.1.trans hAn
    have hvn := F_pos_right p h hq hAn
    have hvl : 0 < F p (z.l s) := by
      rw [height_eq p hne] at hhs hht
      linarith only [hhs, hht, hvn, hst]
    have hs₁ := high_regular_neg h hq ha hl hlA.ne
      (by rw [V, ite_eq_right hne]; exact mul_pos hv hvl) hw
    have hs₂ := high_regular_neg h hq ha hn hAn.ne'
      (by rw [V, ite_eq_right hne]; exact mul_pos hv hvn) (z.restoring ha t ht)
    unfold Saddle.slope
    linarith only [div_pos_of_neg_of_neg hs₁ (heightD_left p hl hlA),
      div_neg_of_neg_of_pos hs₂ (heightD_right p hn hAn)]
  exact hs.duration_order z.common

private theorem gamma_low (h : p.oneDirection) (hq : p.q < -1) : 0 < p.γ := by
  have ht : p.t ≠ 0 := inv_ne_zero (den p h).2.2
  exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (sq_pos_of_ne_zero ht)

theorem low_source (h : p.oneDirection) (hq : p.q < -1) (z : Flights p) : p.α < 0 := by
  by_contra! ha
  obtain ⟨l, n, hl, hlA, hAn, he, hw, hw'⟩ := positive_pair z
  have hn := h.1.trans hAn
  have hk : 0 < p.k := by unfold Params.k; linarith
  have hθ := neg_of_mul_neg_right (theta_sign p h) hk.le
  have hJ := J_mono p (by linarith) hl (hlA.trans hAn)
  have hV : 0 < V p l := by
    rw [V, ite_eq_right hq.ne]
    exact mul_pos (gamma_low h hq) (F_pos_left p h hq hl hlA)
  have he₁ := force_j p h hl hlA.ne
  have he₂ := force_j p h hn hAn.ne'
  rw [← V_eq p he] at he₂
  have h₁ := mul_nonpos_of_nonneg_of_nonpos ha (pole_left p hl hlA).le
  have h₂ := mul_nonneg ha ((J_pos p hn).trans (pole_right p h.1 hAn)).le
  have h₃ : 0 < p.β - p.θ * (1 + l) := by
    apply pos_of_mul_pos_left _ (J_pos p hl).le
    linarith only [he₁, hV, hw', h₁]
  linarith only [he₁, he₂, hw, h₁, h₂, mul_lt_mul_of_pos_left hJ h₃,
    mul_pos (mul_pos (neg_pos.mpr hθ) (sub_pos.mpr (hlA.trans hAn))) (J_pos p hn)]

theorem low_duration (h : p.oneDirection) (hq : p.q < -1) (z : Flights p) :
    z.e.duration < z.i.duration := by
  have ha := low_source h hq z
  have hg := gamma_low h hq
  have hs : Slopes z.i z.e := by
    refine ⟨z.restoring_left ha.le, fun _ ht => (left_deriv h z ht).differentiableAt,
      fun _ ht => (right_deriv h z ht).differentiableAt, ?_⟩
    intro s hs t ht hst hw
    rw [(left_deriv h z ht).deriv, (right_deriv h z hs).deriv]
    obtain ⟨hl, hlA, hht⟩ := z.left t ht
    obtain ⟨hAn, hhs⟩ := z.right s hs
    have hn := h.1.trans hAn
    have hvl := F_pos_left p h hq hl hlA
    have hvn : 0 < F p (z.n s) := by
      rw [height_eq p hq.ne] at hhs hht
      linarith only [hhs, hht, hvl, hst]
    have hs₁ := high_regular p h (by linarith) ha hl hlA.ne
      (by rw [V, ite_eq_right hq.ne]; exact mul_pos hg hvl) (z.restoring_left ha.le t ht)
    have hs₂ := high_regular p h (by linarith) ha hn hAn.ne'
      (by rw [V, ite_eq_right hq.ne]; exact mul_pos hg hvn) hw
    unfold Saddle.slope
    linarith only [div_neg_of_pos_of_neg hs₁ (heightD_left p hl hlA),
      div_pos hs₂ (heightD_right p hn hAn)]
  exact hs.duration_order z.common.symm

/-! ## A monotone rational normalization, including q = -1 -/

def c₁ (p : Params) := ((1 + 2 * p.q) * p.A - 1 - p.q) * p.t ^ 2
def c₂ (p : Params) := p.q * p.A * p.t ^ 2
def regular (p : Params) (y : ℝ) :=
  -p.C * (y + p.A) - p.e + c₁ p / y + c₂ p / y ^ 2
def normalized (p : Params) (y : ℝ) := regular p y + (1 + p.A) * p.α / (y - p.A)

theorem normalize (h : p.oneDirection) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    W p y = J p y * normalized p y := by
  have hA := h.1
  have hq := (den p h).2.2
  unfold W J normalized regular c₁ c₂ Params.α
  rw [p.R_expand hy.ne', p.R_at_A hA.ne' hq]
  unfold Params.t
  field_simp [hq, mul_comm p.q 2]
  ring

private theorem c_neg (h : p.oneDirection) (hq : p.q < 0) : p.C < 0 ∧ c₂ p < 0 := by
  have hk : 0 ≤ 4 * p.k := by unfold Params.k; linarith
  have ht : p.t ≠ 0 := inv_ne_zero (den p h).2.2
  exact ⟨neg_of_mul_neg_right (by linarith only [h.2.2.2]) hk,
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq h.1) (sq_pos_of_ne_zero ht)⟩

def rationalD (p : Params) (y : ℝ) := -p.C - c₁ p / y ^ 2 - 2 * c₂ p / y ^ 3

theorem regular_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt (regular p) (rationalD p y) y := by
  have h₁ := (((hasDerivAt_id y).add_const p.A).const_mul (-p.C)).sub_const p.e
  have h₂ := (hasDerivAt_const y (c₁ p)).div (hasDerivAt_id y) hy.ne'
  have h₃ := (hasDerivAt_const y (c₂ p)).div ((hasDerivAt_id y).pow 2) (pow_ne_zero _ hy.ne')
  convert! (h₁.add h₂).add h₃ using 1
  simp only [rationalD, id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem derivative_positive (h : p.oneDirection) (hq : p.q < 0) (hc : c₁ p ≤ 0)
    {y : ℝ} (hy : 0 < y) : 0 < rationalD p y := by
  obtain ⟨hC, hc'⟩ := c_neg h hq
  unfold rationalD
  linarith only [hC, div_nonpos_of_nonpos_of_nonneg hc (sq_nonneg y),
    div_neg_of_neg_of_pos (show 2 * c₂ p < 0 by linarith) (pow_pos hy 3)]

theorem monotone_source (h : p.oneDirection) (hq : p.q < 0)
    (hd : ∀ y, 0 < y → 0 < rationalD p y) (z : Flights p) : p.α < 0 := by
  by_contra! ha
  obtain ⟨l, n, hl, hlA, hAn, _, hw, hw'⟩ := positive_pair z
  have hln := hlA.trans hAn
  have hn := hl.trans hln
  have hh : regular p l < regular p n := by
    apply rises hln (fun x hx => (regular_deriv (p := p) (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
    intro x hx
    rw [(regular_deriv (hl.trans hx.1)).deriv]
    exact hd _ (hl.trans hx.1)
  have he : normalized p l < normalized p n := by
    have hA : 0 ≤ (1 + p.A) * p.α := mul_nonneg (by linarith [h.1]) ha
    unfold normalized
    linarith only [hh, div_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr hlA.le),
      div_nonneg hA (sub_nonneg.mpr hAn.le)]
  rw [normalize h hl hlA.ne] at hw hw'
  rw [normalize h hn hAn.ne'] at hw
  have hpos := pos_of_mul_pos_right hw' (J_pos p hl).le
  exact hw.not_lt ((mul_lt_mul_of_pos_right (J_mono p hq hl hln) hpos).trans
    (mul_lt_mul_of_pos_left he (J_pos p hn)))

theorem monotone_velocity (h : p.oneDirection) (hq : p.q < 0) (ha : p.α < 0)
    {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) (hw : 0 < W p y) (hd : 0 < rationalD p y) :
    0 < Saddle.slope p y * heightD p y := by
  let b := (1 + p.A) * p.α
  have hb : b < 0 := mul_neg_of_pos_of_neg (by linarith [h.1]) ha
  have he : W p =ᶠ[nhds y] (J p * normalized p) := by
    filter_upwards [eventually_gt_nhds hy, eventually_ne_nhds hne] with x hx hx'
    exact normalize h hx hx'
  have hne' := sub_ne_zero.mpr hne
  have hN : HasDerivAt (normalized p) (rationalD p y - b / (y - p.A) ^ 2) y := by
    convert! (regular_deriv (p := p) hy).add
      ((hasDerivAt_const y b).div ((hasDerivAt_id y).sub_const p.A) hne') using 1
    simp only [id_eq]
    ring
  have hder := (W_deriv p h hy hne).unique (((J_deriv p hy).mul hN).congr_of_eventuallyEq he)
  rw [hder]
  rw [normalize h hy hne] at hw
  exact add_pos (mul_pos (Jd_pos p hq hy) (pos_of_mul_pos_right hw (J_pos p hy).le))
    (mul_pos (J_pos p hy) (by linarith [div_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hne')]))

theorem monotone_duration (h : p.oneDirection) (hq : p.q < 0)
    (hd : ∀ y, 0 < y → 0 < rationalD p y) (z : Flights p) :
    z.e.duration < z.i.duration := by
  have ha := monotone_source h hq hd z
  have hs : Slopes z.i z.e := by
    refine ⟨z.restoring_left ha.le, fun _ ht => (left_deriv h z ht).differentiableAt,
      fun _ ht => (right_deriv h z ht).differentiableAt, ?_⟩
    intro s hs t ht _ hw
    rw [(left_deriv h z ht).deriv, (right_deriv h z hs).deriv]
    obtain ⟨hl, hlA, _⟩ := z.left t ht
    have hAn := (z.right s hs).1
    have hn := h.1.trans hAn
    have h₁ := monotone_velocity h hq ha hl hlA.ne (z.restoring_left ha.le t ht) (hd _ hl)
    have h₂ := monotone_velocity h hq ha hn hAn.ne' hw (hd _ hn)
    exact (neg_of_mul_pos_left h₁ (heightD_left p hl hlA).le).trans
      (pos_of_mul_pos_left h₂ (heightD_right p hn hAn).le)
  exact hs.duration_order z.common.symm

theorem nest_unique (p : Params) (hp : p.oneDirection) (hq : p.q < -(1 / 2) ∨ 1 < p.q)
    {m : Plane} (hr : Saddle.RegularNest p m) : (p.field.nest m).Subsingleton := by
  apply hr.of_duration
  rcases hq with hq | hq
  · right
    rcases lt_or_ge p.q (-1) with h | h
    · exact low_duration hp h
    have hq' : p.q < 0 := by linarith
    have hc : c₁ p ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg p.t)
      linarith only [h, mul_neg_of_neg_of_pos (show 1 + 2 * p.q < 0 by linarith) hp.1]
    exact monotone_duration hp hq' (fun _ hy => derivative_positive hp hq' hc hy)
  · exact .inl (high_duration hp hq)

end One
end
end FourCycles
